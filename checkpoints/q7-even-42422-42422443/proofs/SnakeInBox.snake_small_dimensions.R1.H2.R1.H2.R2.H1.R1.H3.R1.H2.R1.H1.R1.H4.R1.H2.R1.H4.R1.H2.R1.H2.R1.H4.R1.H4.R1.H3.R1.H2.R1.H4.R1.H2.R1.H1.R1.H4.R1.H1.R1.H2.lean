import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s26648 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878301992559493136) (lf 57349) (lf 57349)) (node (lf 352291) (lf 1134992876326617116) (lf 352291) (lf 352291)) (node (lf 58829979623499) (lf 909832139095752740) (lf 58829979623499) (lf 58829979623499)) (node (lf 13872528070710125199416) (lf 828752495148040212) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 7379382255801213173892) (lf 16107462768) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 131954281660560) (lf 13825212494) (lf 131954281660560) (lf 131954281660560)) (node (lf 16711868569) (lf 122608834625604) (lf 16711868569) (lf 16711868569)) (node (lf 8657969217) (lf 801730897652367396) (lf 8657969217) (lf 8657969217))) (node (node (lf 9731940489) (lf 117660831187030) (lf 9731940489) (lf 9731940489)) (node (lf 1515577) (lf 9298059838636526469184) (lf 1515577) (lf 1515577)) (node (lf 15571132580) (lf 1044909887320129544) (lf 15571132580) (lf 15571132580)) (node (lf 3359023) (lf 828760191998033970) (lf 3359023) (lf 3359023))) (node (node (lf 10537361547) (lf 138548666662936) (lf 10537361547) (lf 10537361547)) (node (lf 516155) (lf 74773166702600) (lf 516155) (lf 516155)) (node (lf 7449731119) (lf 891789696731086860) (lf 7449731119) (lf 7449731119)) (node (lf 3440993) (lf 1044946171204288580) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1204363) (lf 107212584878104) (lf 1204363) (lf 1204363)) (node (lf 10847144907794593103878) (lf 109963242962996) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 42336231399437) (lf 122606687240230) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980598971) (lf 1044928579017981972) (lf 16980598971) (lf 16980598971))) (node (node (lf 11476787339) (lf 1135014320159031342) (lf 11476787339) (lf 11476787339)) (node (lf 8929061900174174208146) (lf 810743595539005486) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1126021967331803290) (lf 1044957722384859206) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3318163) (lf 1044925280483311652) (lf 3318163) (lf 3318163))) (node (node (lf 15944596496389) (lf 6641530507245635469328) (lf 15944596496389) (lf 15944596496389)) (node (lf 106115288719513) (lf 1117002666804346952) (lf 106115288719513) (lf 106115288719513)) (node (lf 9076870068535266164902) (lf 765686707470549000) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506491) (lf 891810588257730610) (lf 3506491) (lf 3506491))) (node (node (lf 10478020867438799962124) (lf 83569326784536) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1597507) (lf 76972189777932) (lf 1597507) (lf 1597507)) (node (lf 1657386792662171752) (lf 747674507984289804) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3244397) (lf 127551134335080) (lf 3244397) (lf 3244397)))) (node (node (node (lf 9463472261) (lf 878307490923020316) (lf 9463472261) (lf 9463472261)) (node (lf 1053944578863022218) (lf 131953610063926) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 13893197967) (lf 122607492431922) (lf 13893197967) (lf 13893197967)) (node (lf 14020102025498824900668) (lf 111055640952852) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 702640716170477700) (lf 878307492936286266) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 31339638464533) (lf 9298023803242437673012) (lf 31339638464533) (lf 31339638464533)) (node (lf 1585337444088922144) (lf 7248535634) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3293461) (lf 828753598149492774) (lf 3293461) (lf 3293461))) (node (node (lf 10268893319) (lf 7084360451406527102992) (lf 10268893319) (lf 10268893319)) (node (lf 94905178124558541550665754) (lf 138546787385420) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1117020816129425608) (lf 7453313342881852227592) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3162439) (lf 1044936275599589432) (lf 3162439) (lf 3162439))) (node (node (lf 1319055) (lf 109961632350236) (lf 1319055) (lf 1319055)) (node (lf 56630687948871) (lf 105014366601236) (lf 56630687948871) (lf 56630687948871)) (node (lf 68727597867123) (lf 801717706734059532) (lf 68727597867123) (lf 68727597867123)) (lf 3375481))) (node (node (node (lf 11208417415) (lf 12483584058) (lf 11208417415) (lf 11208417415)) (node (lf 61026049777679) (lf 12885688384) (lf 61026049777679) (lf 61026049777679)) (node (lf 63228026183699) (lf 12818350140) (lf 63228026183699) (lf 63228026183699)) (node (lf 2056415) (lf 111058459639828) (lf 2056415) (lf 2056415))) (node (node (lf 13892722831) (lf 927851487487967304) (lf 13892722831) (lf 13892722831)) (node (lf 93696104730989123407855638) (lf 7600923351756606799930) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1990891) (lf 630578718649188360) (lf 1990891) (lf 1990891)) (node (lf 3490079) (lf 828755794488393770) (lf 3490079) (lf 3490079))) (node (node (lf 10268893321) (lf 8855139800492854706200) (lf 10268893321) (lf 10268893321)) (node (lf 33539064504349) (lf 747672311309844488) (lf 33539064504349) (lf 33539064504349)) (node (lf 68726792478797) (lf 891787500258377736) (lf 68726792478797) (lf 68726792478797)) (node (lf 3457359) (lf 1044943972181000252) (lf 3457359) (lf 3457359))) (node (node (lf 6509830173) (lf 837755299040804892) (lf 6509830173) (lf 6509830173)) (node (lf 40136939708425) (lf 6376013844) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712130791) (lf 909804095509397516) (lf 16712130791) (lf 16712130791)) (lf 3441023)))) (node (node (node (node (lf 155655) (lf 963877532305375248) (lf 155655) (lf 155655)) (node (lf 1400995) (lf 100067235512366) (lf 1400995) (lf 1400995)) (node (lf 58829979607051) (lf 1044940127917113380) (lf 58829979607051) (lf 58829979607051)) (node (lf 17249018041) (lf 90167201529876) (lf 17249018041) (lf 17249018041))) (node (node (lf 900803498022609028) (lf 16643981379) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 32439284424723) (lf 131955757547606) (lf 32439284424723) (lf 32439284424723)) (node (lf 16711753881) (lf 14965948484) (lf 16711753881) (lf 16711753881)) (node (lf 17249050817) (lf 801730901410463780) (lf 17249050817) (lf 17249050817))) (node (node (lf 1187977) (lf 1135026965952036954) (lf 1187977) (lf 1187977)) (node (lf 35737953558553) (lf 1135012667535753280) (lf 35737953558553) (lf 35737953558553)) (node (lf 7047274567) (lf 6567779555349635563528) (lf 7047274567) (lf 7047274567)) (node (lf 3277107) (lf 891810587452342322) (lf 3277107) (lf 3277107))) (node (node (lf 14698111115) (lf 810731500911099928) (lf 14698111115) (lf 14698111115)) (node (lf 1564859) (lf 105012488142856) (lf 1564859) (lf 1564859)) (node (lf 16175194319) (lf 76973598736396) (lf 16175194319) (lf 16175194319)) (node (lf 3539297) (lf 127550597431364) (lf 3539297) (lf 3539297)))) (node (node (node (lf 7158066364012550996100) (lf 981891931351760920) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 819750800901554310) (lf 119858847760436) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1495237412451287052) (lf 122606687518758) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16846250171) (lf 97860561813524) (lf 16846250171) (lf 16846250171))) (node (node (lf 13624500363) (lf 107214463926324) (lf 13624500363) (lf 13624500363)) (node (lf 31339638579237) (lf 963865983540887598) (lf 31339638579237) (lf 31339638579237)) (node (lf 2072733) (lf 108859436556358) (lf 2072733) (lf 2072733)) (node (lf 3211529) (lf 891802893421166628) (lf 3211529) (lf 3211529))) (node (node (lf 10182836931263069331474) (lf 98965710602256) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 136901614280857) (lf 981894676372734024) (lf 136901614280857) (lf 136901614280857)) (node (lf 66527500738633) (lf 8560054936911655288840) (lf 66527500738633) (lf 66527500738633)) (node (lf 3408193) (lf 97863783301170) (lf 3408193) (lf 3408193))) (node (node (lf 10805813389) (lf 8855364980474223640600) (lf 10805813389) (lf 10805813389)) (node (lf 680003) (lf 122604942295052) (lf 680003) (lf 680003)) (node (lf 1974511) (lf 6567806579146423091212) (lf 1974511) (lf 1974511)) (lf 3441009))) (node (node (node (lf 1105927) (lf 963877533110681628) (lf 1105927) (lf 1105927)) (node (lf 7315218469) (lf 109963645616186) (lf 7315218469) (lf 7315218469)) (node (lf 16174932169) (lf 105015306715186) (lf 16174932169) (lf 16174932169)) (node (lf 1056863) (lf 108856349327380) (lf 1056863) (lf 1056863))) (node (node (lf 85771370446980) (lf 107214866743354) (lf 85771370446980) (lf 85771370446980)) (node (lf 64325524299813) (lf 9298059832039456702516) (lf 64325524299813) (lf 64325524299813)) (node (lf 942181) (lf 127550597431391) (lf 942181) (lf 942181)) (node (lf 3424537) (lf 91266713354278) (lf 3424537) (lf 3424537))) (node (node (lf 14429642899) (lf 864770299735310352) (lf 14429642899) (lf 14429642899)) (node (lf 138001260109979) (lf 1135039055815114848) (lf 138001260109979) (lf 138001260109979)) (node (lf 7449976939) (lf 828737106011947016) (lf 7449976939) (lf 7449976939)) (node (lf 3293511) (lf 891813889074315320) (lf 3293511) (lf 3293511))) (node (node (lf 1269903) (lf 131951865233436) (lf 1269903) (lf 1269903)) (node (lf 98531217785703672605851654) (lf 122607492284436) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 112434676557187077582389300) (lf 7305739392490930634764) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3506553))) (node (node (node (lf 1122313) (lf 13423108168) (lf 1122313) (lf 1122313)) (node (lf 16040452267) (lf 13422395464) (lf 16040452267) (lf 16040452267)) (node (lf 1761367) (lf 122608834625596) (lf 1761367) (lf 1761367)) (node (lf 2023615) (lf 127551134302228) (lf 2023615) (lf 2023615))) (node (node (lf 13892706439) (lf 1135017070347386952) (lf 13892706439) (lf 13892706439)) (node (lf 101717107957911) (lf 900822185156345914) (lf 101717107957911) (lf 101717107957911)) (node (lf 1876069) (lf 8559919828922833928200) (lf 1876069) (lf 1876069)) (node (lf 3260709) (lf 1044928579018129450) (lf 3260709) (lf 3260709))) (node (node (lf 12416458905) (lf 98966247473176) (lf 12416458905) (lf 12416458905)) (node (lf 68723570860061) (lf 74771019038728) (lf 68723570860061) (lf 68723570860061)) (node (lf 8389533805) (lf 74774039117832) (lf 8389533805) (lf 8389533805)) (node (lf 3277139) (lf 111057922768956) (lf 3277139) (lf 3277139))) (node (node (lf 4362346513) (lf 7379562406379015110684) (lf 4362346513) (lf 4362346513)) (node (lf 1477220814650114056) (lf 7248535572) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16577781975) (lf 76973599129612) (lf 16577781975) (lf 16577781975)) (lf 107212584542232)))) (node (node (node (node (lf 1106053) (lf 13087473688) (lf 1106053) (lf 1106053)) (node (lf 125906229436549) (lf 113261375242286) (lf 125906229436549) (lf 125906229436549)) (node (lf 99740291233316286277107722) (lf 122606553301028) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8389615675) (lf 91263491948564) (lf 8389615675) (lf 8389615675))) (node (node (lf 5033271307) (lf 878300895061114926) (lf 5033271307) (lf 5033271307)) (node (lf 92487031319405306755432466) (lf 136354072559706) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12765696389844703002698) (lf 7248535620) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1157563659344281792) (lf 828752498637864996) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 3422724115) (lf 83572547584016) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023605) (lf 1135012667535917120) (lf 66524816023605) (lf 66524816023605)) (node (lf 16577798375) (lf 7305649318299359805448) (lf 16577798375) (lf 16577798375)) (node (lf 3424567) (lf 97863783120946) (lf 3424567) (lf 3424567))) (node (node (lf 15944730714125) (lf 8855274908481676066840) (lf 15944730714125) (lf 15944730714125)) (node (lf 11806492703664705601592) (lf 74774576095240) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040911055) (lf 738667308729532428) (lf 16040911055) (lf 16040911055)) (node (lf 3260771) (lf 1044943972986585158) (lf 3260771) (lf 3260771)))) (node (node (node (lf 2483101701) (lf 1135014318682636312) (lf 2483101701) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 138550545711156) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 43435743043599) (lf 891817740988891178) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727732084845) (lf 97863783038996) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 42333143932939) (lf 1080971125033140276) (lf 42333143932939) (lf 42333143932939)) (node (lf 33538661834773) (lf 7379535397975390371892) (lf 33538661834773) (lf 33538661834773)) (node (lf 778331) (lf 1044946171204460618) (lf 778331) (lf 778331)) (node (lf 3375377) (lf 1044925281288912932) (lf 3375377) (lf 3375377))) (node (node (lf 1237015) (lf 109960827043856) (lf 1237015) (lf 1237015)) (node (lf 9150449853405433594008) (lf 1135017065582428232) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 13282196226605860044872) (lf 801715505026449416) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3522881) (lf 101159633649720) (lf 3522881) (lf 3522881))) (node (node (lf 221207) (lf 1116976278525444120) (lf 221207) (lf 221207)) (node (lf 11953940561512800755778) (lf 122604942409740) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7852679251) (lf 7305676342096147333132) (lf 7852679251) (lf 7852679251)) (lf 3539313))) (node (node (node (lf 4764852231) (lf 11678277678) (lf 4764852231) (lf 4764852231)) (node (lf 4093943821) (lf 131953878499386) (lf 4093943821) (lf 4093943821)) (node (lf 16107815112) (lf 122607895085112) (lf 16107815112) (lf 16107815112)) (node (lf 115457138689183988937637950) (lf 7248314388) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1140973575) (lf 927847087293972544) (lf 1140973575) (lf 1140973575)) (node (lf 101167217918116) (lf 981883681256456244) (lf 101167217918116) (lf 101167217918116)) (node (lf 1892581) (lf 12818743404) (lf 1892581) (lf 1892581)) (node (lf 3391773) (lf 91266713419814) (lf 3391773) (lf 3391773))) (node (node (lf 7896026202252887867526) (lf 1116971880478933008) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1126004372998078618) (lf 127558314950719) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7181262891) (lf 74772294107144) (lf 7181262891) (lf 7181262891)) (node (lf 3244363) (lf 1044936276405190712) (lf 3244363) (lf 3244363))) (node (node (lf 1564823) (lf 7084360458003596869660) (lf 1564823) (lf 1564823)) (node (lf 118211393151111) (lf 6375833620) (lf 118211393151111) (lf 118211393151111)) (node (lf 13724936103172250566708) (lf 828739305035202572) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3375485))) (node (node (node (lf 13745036271621) (lf 13825761358) (lf 13745036271621) (lf 13745036271621)) (node (lf 8781505959233624260750) (lf 136352864600136) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038389123694614) (lf 14965948476) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8658067577) (lf 747687705345048612) (lf 8658067577) (lf 8658067577))) (node (node (lf 10035172900632860393480) (lf 13087014988) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 135802102669463) (lf 1135009369000869946) (lf 135802102669463) (lf 135802102669463)) (node (lf 7047258149) (lf 747672307484491784) (lf 7047258149) (lf 7047258149)) (node (lf 3211559) (lf 1044928579018194986) (lf 3211559) (lf 3211559))) (node (node (lf 3959660571) (lf 109961363914776) (lf 3959660571) (lf 3959660571)) (node (lf 4362575901) (lf 105012487815176) (lf 4362575901) (lf 4362575901)) (node (lf 110016824881924623630630988) (lf 74774576201736) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3473751) (lf 127550597431356) (lf 3473751) (lf 3473751))) (node (node (lf 10805813393) (lf 864776896805077020) (lf 10805813393) (lf 10805813393)) (node (lf 13490512009) (lf 860280998322323492) (lf 13490512009) (lf 13490512009)) (node (lf 2039929) (lf 909804097791148044) (lf 2039929) (lf 2039929)) (lf 13086851107)))) (node (node (node (node (lf 1597573) (lf 878304192119652376) (lf 1597573) (lf 1597573)) (node (lf 1026919682161262724) (lf 138550143057966) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1053955576127045770) (lf 105014501015590) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8255135803) (lf 801734195516096532) (lf 8255135803) (lf 8255135803))) (node (node (lf 9597722763) (lf 107214061273134) (lf 9597722763) (lf 9597722763)) (node (lf 133603213615283) (lf 136355548954736) (lf 133603213615283) (lf 133603213615283)) (node (lf 16846119115) (lf 14966227012) (lf 16846119115) (lf 16846119115)) (node (lf 3219847) (lf 90167201726500) (lf 3219847) (lf 3219847))) (node (node (lf 82814444134824463330082835) (lf 8855121781696298680336) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11511308769138242387992) (lf 963880277192048712) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 16040911015) (lf 6789149491433807593480) (lf 16040911015) (lf 16040911015)) (node (lf 3326265) (lf 97862038356018) (lf 3326265) (lf 3326265))) (node (node (lf 33537050976269) (lf 900803493458673688) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953526433) (lf 738667311078342668) (lf 12953526433) (lf 12953526433)) (node (lf 1974385) (lf 8560027917512914272268) (lf 1974385) (lf 1974385)) (node (lf 3211625) (lf 1044946171472969802) (lf 3211625) (lf 3211625)))) (node (node (node (lf 4630618117) (lf 878297595318222876) (lf 4630618117) (lf 4630618117)) (node (lf 129205167055019) (lf 12214435894) (lf 129205167055019) (lf 129205167055019)) (node (lf 12322920488879339945998) (lf 93466273767466) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 68727329366077) (lf 101162317971476) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5167521805) (lf 963877534855512118) (lf 5167521805) (lf 5167521805)) (node (lf 64324987412501) (lf 864790089602433076) (lf 64324987412501) (lf 64324987412501)) (node (lf 1827031) (lf 111058459811914) (lf 1827031) (lf 1827031)) (node (lf 3522835) (lf 801731997163995174) (lf 3522835) (lf 3522835))) (node (node (lf 3691175955) (lf 9664462864) (lf 3691175955) (lf 3691175955)) (node (lf 1531963) (lf 117654187327564) (lf 1531963) (lf 1531963)) (node (lf 136905372803301) (lf 801715508247674888) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227973) (lf 101162318004280) (lf 3227973) (lf 3227973))) (node (node (lf 516119) (lf 98966515908636) (lf 516119) (lf 516119)) (node (lf 1630279) (lf 76973062479884) (lf 1630279) (lf 1630279)) (node (lf 7718199347) (lf 801717703512834060) (lf 7718199347) (lf 7718199347)) (lf 3277173))) (node (node (node (lf 11208302727) (lf 12080144436) (lf 11208302727) (lf 11208302727)) (node (lf 1351139265865924644) (lf 12885524544) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 131955221397648) (lf 105015709368376) (lf 131955221397648) (lf 131955221397648)) (node (lf 2105567) (lf 108858899480596) (lf 2105567) (lf 2105567))) (node (node (lf 5301723143) (lf 107215269396544) (lf 5301723143) (lf 5301723143)) (node (lf 12349513892) (lf 900819986133090358) (lf 12349513892) (lf 12349513892)) (node (lf 1876131) (lf 6051162634893771505672) (lf 1876131) (lf 1876131)) (node (lf 3522845) (lf 8560090984400371990570) (lf 3522845) (lf 3522845))) (node (node (lf 31337759285257) (lf 7084252369413516525592) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362575931) (lf 122604673466376) (lf 4362575931) (lf 4362575931)) (node (lf 16846250155) (lf 909801896486141960) (lf 16846250155) (lf 16846250155)) (node (lf 3391821) (lf 5503483964) (lf 3391821) (lf 3391821))) (node (node (lf 1318945) (lf 7084387479601361141788) (lf 1318945) (lf 1318945)) (node (lf 8486466154191170060422) (lf 108858027065364) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8121147479) (lf 1044912086343712780) (lf 8121147479) (lf 8121147479)) (lf 3539325))) (node (node (node (lf 79791760533807327459983364) (lf 14631329882) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16174817425) (lf 786508) (lf 16174817425) (lf 16174817425)) (node (lf 1108007568553853078) (lf 14966161468) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8658034801) (lf 7305676355290286866468) (lf 8658034801) (lf 8658034801))) (node (node (lf 1224996691971768328) (lf 963883583041880142) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 9076653869361651925158) (lf 8043681241621995257920) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7852564549) (lf 74770817384456) (lf 7852564549) (lf 7852564549)) (node (lf 3162411) (lf 891806192492920874) (lf 3162411) (lf 3162411))) (node (node (lf 3959644171) (lf 119856968712216) (lf 3959644171) (lf 3959644171)) (node (lf 8389107765) (lf 909832137216704520) (lf 8389107765) (lf 8389107765)) (node (lf 7584211023) (lf 801717702841499660) (lf 7584211023) (lf 7584211023)) (node (lf 3490139) (lf 108857154650180) (lf 3490139) (lf 3490139))) (node (node (lf 12953329809) (lf 9150485866255372320796) (lf 12953329809) (lf 12953329809)) (node (lf 15638012041) (lf 105014366863396) (lf 15638012041) (lf 15638012041)) (node (lf 13872528070710259515496) (lf 1044912087149379596) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 878287698908119056))))) (node (node (node (node (node (lf 90117) (lf 878304191582781456) (lf 90117) (lf 90117)) (node (lf 417827) (lf 9150666010240467468316) (lf 417827) (lf 417827)) (node (lf 50032947060747) (lf 909817291058266148) (lf 50032947060747) (lf 50032947060747)) (node (lf 16712130793) (lf 90163980304404) (lf 16712130793) (lf 16712130793))) (node (node (lf 900799099506311300) (lf 16107724912) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16107700368) (lf 131955220676686) (lf 16107700368) (lf 16107700368)) (node (lf 2040009) (lf 111055641018431) (lf 2040009) (lf 2040009)) (node (lf 8657838145) (lf 801730898189238308) (lf 8657838145) (lf 8657838145))) (node (node (lf 9731940489) (lf 1080981571400237142) (lf 9731940489) (lf 9731940489)) (node (lf 35737953558581) (lf 963875879145537600) (lf 35737953558581) (lf 35737953558581)) (node (lf 1892455) (lf 74774038609928) (lf 1892455) (lf 1892455)) (node (lf 3506479) (lf 828760192534904882) (lf 3506479) (lf 3506479))) (node (node (lf 12550643867) (lf 7379481339386699038744) (lf 12550643867) (lf 12550643867)) (node (lf 516151) (lf 122604673974280) (lf 516151) (lf 516151)) (node (lf 110620845065368920025317422) (lf 909804095509004300) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3473761) (lf 111057922768964) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1335435) (lf 927848735823216664) (lf 1335435) (lf 1335435)) (node (lf 10847144912192639614982) (lf 12080218164) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 59928551710733) (lf 1044957720237375526) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846315739) (lf 93465736462356) (lf 16846315739) (lf 16846315739))) (node (node (lf 13624270987) (lf 878301994975412276) (lf 13624270987) (lf 13624270987)) (node (lf 8929061901273685835922) (lf 8855274920576303972398) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2072795) (lf 108864469827654) (lf 2072795) (lf 2072795)) (node (lf 3326211) (lf 90167201792036) (lf 3326211) (lf 3326211))) (node (node (lf 29139004497941) (lf 7084252365015470014480) (lf 29139004497941) (lf 29139004497941)) (node (lf 136902151184567) (lf 1135017065582264392) (lf 136902151184567) (lf 136902151184567)) (node (lf 1908841) (lf 765686708007419912) (lf 1908841) (lf 1908841)) (node (lf 3522875) (lf 8560181060790966075442) (lf 3522875) (lf 3522875))) (node (node (lf 10478020865789331144716) (lf 1116976278525280280) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 565315) (lf 122604942229516) (lf 565315) (lf 565315)) (node (lf 1657395039200723052) (lf 747674508521160716) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3211631))) (node (node (node (lf 11074084997) (lf 900827138327379996) (lf 11074084997) (lf 11074084997)) (node (lf 8633913991695749628042) (lf 136351656640566) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040714439) (lf 1004411580500721714) (lf 16040714439) (lf 16040714439)) (node (lf 17181942010) (lf 127550328635412) (lf 17181942010) (lf 17181942010))) (node (node (lf 702640716170477700) (lf 102265520750650) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 64325255864357) (lf 900818886621462580) (lf 64325255864357) (lf 64325255864357)) (node (lf 1585337444088922144) (lf 14966161490) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3326229) (lf 91264028999718) (lf 3326229) (lf 3326229))) (node (node (lf 12282175639) (lf 810727102864588816) (lf 12282175639) (lf 12282175639)) (node (lf 94905178124558541550600218) (lf 1117024657037197388) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1117024664621465800) (lf 828737103730245640) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3211591) (lf 101162318069816) (lf 3211591) (lf 3211591))) (node (node (lf 1564833) (lf 10469605404) (lf 1564833) (lf 1564833)) (node (lf 47834057990151) (lf 122606552645652) (lf 47834057990151) (lf 47834057990151)) (node (lf 66528306159669) (lf 801717707270930444) (lf 66528306159669) (lf 66528306159669)) (lf 3408249))) (node (node (node (lf 13355901063) (lf 13087752250) (lf 13355901063) (lf 13355901063)) (node (lf 11142328850567594852366) (lf 131954281152576) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12470512453668972421186) (lf 6375899196) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2056383) (lf 127550328815636) (lf 2056383) (lf 2056383))) (node (node (lf 11745222795) (lf 981894683016511560) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407757334) (lf 864793389479493690) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1925315) (lf 630578719186059272) (lf 1925315) (lf 1925315)) (node (lf 3522847) (lf 8560118005998136262698) (lf 3522847) (lf 3522847))) (node (node (lf 12416393367) (lf 9150287705672744402968) (lf 12416393367) (lf 12416393367)) (node (lf 68723570860085) (lf 1004393985495842824) (lf 68723570860085) (lf 68723570860085)) (node (lf 8389501035) (lf 891787500795248648) (lf 8389501035) (lf 8389501035)) (node (lf 3490127) (lf 108858899480636) (lf 3490127) (lf 3490127))) (node (node (lf 2214797329) (lf 8855274910680699322396) (lf 2214797329) (lf 2214797329)) (node (lf 57729259986953) (lf 14965948436) (lf 57729259986953) (lf 57729259986953)) (node (lf 16712130775) (lf 76971317428236) (lf 16712130775) (lf 16712130775)) (lf 3506559)))) (node (node (node (node (lf 155659) (lf 1135014318145765392) (lf 155659) (lf 155659)) (node (lf 1466531) (lf 102266258800686) (lf 1466531) (lf 1466531)) (node (lf 99740291233317385855918146) (lf 105014367191076) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16712016057) (lf 90167738400788) (lf 16712016057) (lf 16712016057))) (node (node (lf 1138699) (lf 16644595832) (lf 1138699) (lf 1138699)) (node (lf 63225610002451) (lf 138552827412566) (lf 63225610002451) (lf 63225610002451)) (node (lf 136353804779672) (lf 127556167467076) (lf 136353804779672) (lf 136353804779672)) (node (lf 17249018097) (lf 828752495416639524) (lf 17249018097) (lf 17249018097))) (node (node (lf 1319057) (lf 136352529055840) (lf 1319057) (lf 1319057)) (node (lf 66524816023607) (lf 8855419045659984740416) (lf 66524816023607) (lf 66524816023607)) (node (lf 7047274535) (lf 6789140484234552836104) (lf 7047274535) (lf 7047274535)) (node (lf 3309875) (lf 909824986230259762) (lf 3309875) (lf 3309875))) (node (node (lf 14698373275) (lf 810731502253277208) (lf 14698373275) (lf 14698373275)) (node (lf 1564855) (lf 74774039224328) (lf 1564855) (lf 1564855)) (node (lf 16175194287) (lf 6125057699778824273932) (lf 16175194287) (lf 16175194287)) (node (lf 3162467) (lf 127551134302276) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1089541) (lf 107212585041944) (lf 1089541) (lf 1089541)) (node (lf 1035927981531652258) (lf 12080382004) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1495254455082893324) (lf 860285396771553322) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 16846119099) (lf 97861098684436) (lf 16846119099) (lf 16846119099))) (node (node (lf 1155085) (lf 927848737702264884) (lf 1155085) (lf 1155085)) (node (lf 31339638579221) (lf 1080959575597350958) (lf 31339638579221) (lf 31339638579221)) (node (lf 16913219740) (lf 122608835002438) (lf 16913219740) (lf 16913219740)) (node (lf 3293449) (lf 891802893958037540) (lf 3293449) (lf 3293449))) (node (node (lf 10182836929063844724740) (lf 100065222246416) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 136902151184537) (lf 9150566955237920948296) (lf 136902151184537) (lf 136902151184537)) (node (lf 66528037642313) (lf 765686710691774472) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440961) (lf 1044932977333436466) (lf 3440961) (lf 3440961))) (node (node (lf 87971467575436) (lf 8043744270026546003992) (lf 87971467575436) (lf 87971467575436)) (node (lf 1630403) (lf 891789698409218060) (lf 1630403) (lf 1630403)) (node (lf 1974505) (lf 6789167508031340363788) (lf 1974505) (lf 1974505)) (lf 3457393))) (node (node (node (lf 1006706695) (lf 981891931620196380) (lf 1006706695) (lf 1006706695)) (node (lf 4093992973) (lf 12482871354) (lf 4093992973) (lf 4093992973)) (node (lf 13893181585) (lf 122607492825138) (lf 13893181585) (lf 13893181585)) (node (lf 1007735) (lf 111055641018388) (lf 1007735) (lf 1007735))) (node (node (lf 85771571798148) (lf 1135014320964337722) (lf 85771571798148) (lf 85771571798148)) (node (lf 64325524299797) (lf 927840484519936052) (lf 64325524299797) (lf 64325524299797)) (node (lf 876647) (lf 127558314983528) (lf 876647) (lf 876647)) (node (lf 3473689) (lf 91267250225190) (lf 3473689) (lf 3473689))) (node (node (lf 12282159239) (lf 900799095412162576) (lf 12282159239) (lf 12282159239)) (node (lf 138001260044443) (lf 9298276037806919712880) (lf 138001260044443) (lf 138001260044443)) (node (lf 7315742795) (lf 74771354583048) (lf 7315742795) (lf 7315742795)) (node (lf 3342663) (lf 909828287046959160) (lf 3342663) (lf 3342663))) (node (node (lf 1564827) (lf 136349911810076) (lf 1564827) (lf 1564827)) (node (lf 98531217821732469624815622) (lf 122607894986772) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13724936103172250681396) (lf 7453313345080875483148) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3539321))) (node (node (node (lf 13745036271623) (lf 13423370312) (lf 13745036271623) (lf 13745036271623)) (node (lf 11745419407) (lf 113263120072776) (lf 11745419407) (lf 11745419407)) (node (lf 47834326425623) (lf 111057050353724) (lf 47834326425623) (lf 47834326425623)) (node (lf 1958111) (lf 7785512980) (lf 1958111) (lf 1958111))) (node (node (lf 13892968591) (lf 113262784528460) (lf 13892968591) (lf 13892968591)) (node (lf 135802102669491) (lf 900822186498523194) (lf 135802102669491) (lf 135802102669491)) (node (lf 7315726437) (lf 630578721870413832) (lf 7315726437) (lf 7315726437)) (node (lf 3309861) (lf 93465736609834) (lf 3309861) (lf 3309861))) (node (node (lf 12416393353) (lf 100065759117336) (lf 12416393353) (lf 12416393353)) (node (lf 4362575925) (lf 105012487749640) (lf 4362575925) (lf 4362575925)) (node (lf 7584194637) (lf 74774575988744) (lf 7584194637) (lf 7584194637)) (node (lf 3342675) (lf 111058459639868) (lf 3342675) (lf 3342675))) (node (node (lf 6509830161) (lf 864776895462899740) (lf 6509830161) (lf 6509830161)) (node (lf 1646791) (lf 14966161428) (lf 1646791) (lf 1646791)) (node (lf 16577781943) (lf 8560181039900245147660) (lf 16577781943) (lf 16577781943)) (lf 107212852977692)))) (node (node (node (node (lf 1138821) (lf 878297595049787416) (lf 1138821) (lf 1138821)) (node (lf 98967120789636) (lf 11677728814) (lf 98967120789636) (lf 98967120789636)) (node (lf 99740291233317385788735498) (lf 860280998456541222) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8255332443) (lf 91264028819476) (lf 8255332443) (lf 8255332443))) (node (node (lf 2885804043) (lf 878301994572759086) (lf 2885804043) (lf 2885804043)) (node (lf 102816619602099) (lf 16107044960) (lf 102816619602099) (lf 102816619602099)) (node (lf 12765570287405265141786) (lf 14966161476) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3162371) (lf 828752499174735908) (lf 3162371) (lf 3162371))) (node (node (lf 5570207763) (lf 7084234350616960499728) (lf 5570207763) (lf 5570207763)) (node (lf 66524279119897) (lf 9150666030031676768320) (lf 66524279119897) (lf 66524279119897)) (node (lf 15638257863) (lf 8560027915313891016712) (lf 15638257863) (lf 15638257863)) (node (lf 3506487) (lf 97864319991858) (lf 3506487) (lf 3506487))) (node (node (lf 33537051025429) (lf 864774696439644184) (lf 33537051025429) (lf 33537051025429)) (node (lf 96718788228421268288241696) (lf 122604674252808) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911023) (lf 738667309266403340) (lf 16040911023) (lf 16040911023)) (node (lf 3309923) (lf 108859436662854) (lf 3309923) (lf 3309923)))) (node (node (node (lf 4630585349) (lf 10469269532) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 102266795671606) (lf 1400875) (lf 1400875)) (node (lf 61028197556239) (lf 1044940128319766570) (lf 61028197556239) (lf 61028197556239)) (node (lf 68727732084797) (lf 97864319909908) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1140957189) (lf 900827140072210486) (lf 1140957189) (lf 1140957189)) (node (lf 64325524299827) (lf 837768491838160948) (lf 64325524299827) (lf 64325524299827)) (node (lf 778327) (lf 1044957722653294666) (lf 778327) (lf 778327)) (node (lf 3457297) (lf 90167738990628) (lf 3457297) (lf 3457297))) (node (node (lf 1677910035) (lf 9664299024) (lf 1677910035) (lf 1677910035)) (node (lf 1116994424628740248) (lf 9298239987019668127816) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 13282196226605860028488) (lf 801715505965973512) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3547567) (lf 891813885987225656) (lf 3547567) (lf 3547567))) (node (node (lf 221199) (lf 9150666008041444212760) (lf 221199) (lf 221199)) (node (lf 97926681079912863791333380) (lf 1044940126306500620) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852679219) (lf 8560054939110678544396) (lf 7852679219) (lf 7852679219)) (lf 3424627))) (node (node (node (lf 4765048839) (lf 13087653934) (lf 4765048839) (lf 4765048839)) (node (lf 7315365925) (lf 136351925076026) (lf 7315365925) (lf 7315365925)) (node (lf 13826064528) (lf 1004411580903374904) (lf 13826064528) (lf 13826064528)) (node (lf 2105595) (lf 7785185300) (lf 2105595) (lf 2105595))) (node (node (lf 3154255887) (lf 927848738507571264) (lf 3154255887) (lf 3154255887)) (node (lf 101167217918116) (lf 1080962874132398132) (lf 101167217918116) (lf 101167217918116)) (node (lf 1925349) (lf 7785513055) (lf 1925349) (lf 1925349)) (node (lf 3440925) (lf 891803992932794406) (lf 3440925) (lf 3440925))) (node (node (lf 1253401) (lf 9298275985030361579536) (lf 1253401) (lf 1253401)) (node (lf 1126004372998013082) (lf 630578720997998600) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16040943819) (lf 1044909887320457224) (lf 16040943819) (lf 16040943819)) (node (lf 3260747) (lf 101162855268408) (lf 3260747) (lf 3260747))) (node (node (lf 1826967) (lf 7379508363183486566428) (lf 1826967) (lf 1826967)) (node (lf 8486466157489772093634) (lf 14965768212) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 2023543) (lf 76970377838604) (lf 2023543) (lf 2023543)) (lf 3391869))) (node (node (node (lf 40133315338245) (lf 13826023502) (lf 40133315338245) (lf 40133315338245)) (node (lf 12953444497) (lf 138551887888456) (lf 12953444497) (lf 12953444497)) (node (lf 16577650887) (lf 127558314950716) (lf 16577650887) (lf 16577650887)) (node (lf 8658067569) (lf 6789167521225479897124) (lf 8658067569) (lf 8658067569))) (node (node (lf 1224988445433233416) (lf 136352529055820) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 100617327796375) (lf 8855364999165921312826) (lf 100617327796375) (lf 100617327796375)) (node (lf 7852630117) (lf 765686706262409224) (lf 7852630117) (lf 7852630117)) (node (lf 3260711) (lf 93465736675370) (lf 3260711) (lf 3260711))) (node (node (lf 6107144219) (lf 10201169944) (lf 6107144219) (lf 6107144219)) (node (lf 8389140541) (lf 122604673859592) (lf 8389140541) (lf 8389140541)) (node (lf 1957999) (lf 738667307118788620) (lf 1957999) (lf 1957999)) (node (lf 3490135) (lf 127551134302268) (lf 3490135) (lf 3490135))) (node (node (lf 12953329821) (lf 8855301932278463594524) (lf 12953329821) (lf 12953329821)) (node (lf 1908937) (lf 860285396368900132) (lf 1908937) (lf 1908937)) (node (lf 66528440393833) (lf 909804098328018956) (lf 66528440393833) (lf 66528440393833)) (lf 117660831105059)))) (node (node (node (node (lf 1138823) (lf 878307490654584856) (lf 1138823) (lf 1138823)) (node (lf 1026919682161262724) (lf 100067638165556) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1053962173196812426) (lf 122606687060006) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16980599027) (lf 828755793682972692) (lf 16980599027) (lf 16980599027))) (node (node (lf 10403029131) (lf 963877534318641198) (lf 10403029131) (lf 10403029131)) (node (lf 6863008549520194945170) (lf 138554572243056) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14698504347) (lf 909835989198389318) (lf 14698504347) (lf 14698504347)) (node (lf 3260675) (lf 90167738597412) (lf 3260675) (lf 3260675))) (node (node (lf 12013723795) (lf 9150269686876188377104) (lf 12013723795) (lf 12013723795)) (node (lf 106115288719541) (lf 981894675969966152) (lf 106115288719541) (lf 106115288719541)) (node (lf 16577781959) (lf 747672308961034248) (lf 16577781959) (lf 16577781959)) (node (lf 3359035) (lf 1044932977064706098) (lf 3359035) (lf 3359035))) (node (node (lf 85835946946058649289785356) (lf 9150485864056349065240) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 17248559289) (lf 1004392886252634124) (lf 17248559289) (lf 17248559289)) (node (lf 62129856946281) (lf 738667311950757900) (lf 62129856946281) (lf 62129856946281)) (node (lf 3260777) (lf 1044946172009840714) (lf 3260777) (lf 3260777)))) (node (node (node (lf 2483200005) (lf 878300893853155356) (lf 2483200005) (lf 2483200005)) (node (lf 837765199679471754) (lf 113261912113206) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12322920488879339913230) (lf 122606955954218) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 14020102025499227619436) (lf 101162854842388) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 5167489029) (lf 981891933365026870) (lf 5167489029) (lf 5167489029)) (node (lf 33538930286629) (lf 7600923348458071916596) (lf 33538930286629) (lf 33538930286629)) (node (lf 1827023) (lf 122609103437898) (lf 1827023) (lf 1827023)) (node (lf 3178773) (lf 801731997700866086) (lf 3178773) (lf 3178773))) (node (node (lf 5838659591) (lf 131951059927056) (lf 5838659591) (lf 5838659591)) (node (lf 33539064487979) (lf 119853210615884) (lf 33539064487979) (lf 33539064487979)) (node (lf 136904835899593) (lf 828737102253850632) (lf 136904835899593) (lf 136904835899593)) (node (lf 3260741) (lf 101162854875192) (lf 3260741) (lf 3260741))) (node (node (lf 86441664369572614215221262) (lf 100066027552796) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 47834058006599) (lf 105012756643852) (lf 47834058006599) (lf 47834058006599)) (node (lf 111830139851395719213236274) (lf 801717704049704972) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3309941))) (node (node (node (lf 13355786375) (lf 13087703092) (lf 13355786375) (lf 13355786375)) (node (lf 1351139264657915916) (lf 113262583201856) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 16107765904) (lf 105015709433912) (lf 16107765904) (lf 16107765904)) (node (lf 2105535) (lf 108859436351508) (lf 2105535) (lf 2105535))) (node (node (lf 5301985295) (lf 1080971125838446656) (lf 5301985295) (lf 5301985295)) (node (lf 1499191) (lf 100062001201206) (lf 1499191) (lf 1499191)) (node (lf 1925351) (lf 6272523563778688778248) (lf 1925351) (lf 1925351)) (node (lf 3359007) (lf 801734199408476202) (lf 3359007) (lf 3359007))) (node (node (lf 10330428900450345598996) (lf 7379400274593406222360) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35738222026781) (lf 860277697908342792) (lf 35738222026781) (lf 35738222026781)) (node (lf 15772246187) (lf 74772294172680) (lf 15772246187) (lf 15772246187)) (node (lf 3359055) (lf 127550328700988) (lf 3359055) (lf 3359055))) (node (node (lf 2214830105) (lf 7379535384781250838556) (lf 2214830105) (lf 2214830105)) (node (lf 8486466157489704943750) (lf 122608834625556) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8121147447) (lf 76973062193164) (lf 8121147447) (lf 8121147447)) (lf 3359103))) (node (node (node (lf 9740205138888510980100) (lf 1335392) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12886327440) (lf 16107044940) (lf 12886327440) (lf 12886327440)) (node (lf 1761481) (lf 7785406524) (lf 1761481) (lf 1761481)) (node (lf 8658034785) (lf 8560054952304818077732) (lf 8658034785) (lf 8658034785))) (node (node (lf 9731956877) (lf 113262784675918) (lf 9731956877) (lf 9731956877)) (node (lf 9076653869361651925142) (lf 900825485033406528) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7852564517) (lf 74771354255368) (lf 7852564517) (lf 7852564517)) (node (lf 3244331) (lf 1044928579286925354) (lf 3244331) (lf 3244331))) (node (node (lf 6107127819) (lf 10201333784) (lf 6107127819) (lf 6107127819)) (node (lf 68723570810909) (lf 909801897895477256) (lf 68723570810909) (lf 68723570810909)) (node (lf 7584210991) (lf 828739301008375820) (lf 7584210991) (lf 7584210991)) (node (lf 3318163) (lf 108858899480644) (lf 3318163) (lf 3318163))) (node (node (lf 864779649611399312) (lf 9298059818845317169180) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 1663051) (lf 122606552907812) (lf 1663051) (lf 1663051)) (node (lf 13872528070710259515448) (lf 76973599457292) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 10939924496))))) (node (node (node (node (node (lf 155653) (lf 878307490117713936) (lf 155653) (lf 155653)) (node (lf 1351843) (lf 9298275991627431346204) (lf 1351843) (lf 1351843)) (node (lf 50033081278475) (lf 1004413778584485924) (lf 50033081278475) (lf 50033081278475)) (node (lf 16712130745) (lf 891802890870751252) (lf 16712130745) (lf 16712130745))) (node (node (lf 900803497552822404) (lf 16643981347) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1466419) (lf 138552290541646) (lf 1466419) (lf 1466419)) (node (lf 1646745) (lf 122609103093828) (lf 1646745) (lf 1646745)) (node (lf 17249050873) (lf 7305712384087305895972) (lf 17249050873) (lf 17249050873))) (node (node (lf 10805715085) (lf 1135024766928781398) (lf 10805715085) (lf 10805715085)) (node (lf 31339772813337) (lf 1080969471202000960) (lf 31339772813337) (lf 31339772813337)) (node (lf 7449944167) (lf 74774575480840) (lf 7449944167) (lf 7449944167)) (node (lf 3162419) (lf 828760195756130354) (lf 3162419) (lf 3162419))) (node (node (lf 14698127515) (lf 8855220865286147522584) (lf 14698127515) (lf 14698127515)) (node (lf 516143) (lf 1044909887320743944) (lf 516143) (lf 516143)) (node (lf 16175194347) (lf 1044912086343385100) (lf 16175194347) (lf 16175194347)) (node (lf 3490145) (lf 111058459639876) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1597579) (lf 963859940656201752) (lf 1597579) (lf 1597579)) (node (lf 100617059360903) (lf 113261777895476) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928551661581) (lf 105014501408806) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846315707) (lf 93466273333268) (lf 16846315707) (lf 16846315707))) (node (node (lf 11476885643) (lf 878304193998700596) (lf 11476885643) (lf 11476885643)) (node (lf 1482805) (lf 900815589428756526) (lf 1482805) (lf 1482805)) (node (lf 1794205) (lf 108858899685446) (lf 1794205) (lf 1794205)) (node (lf 3350935) (lf 90167738662948) (lf 3350935) (lf 3350935))) (node (node (lf 83417800140907063963435012) (lf 702640713149677584) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 106115288703129) (lf 927851480844189768) (lf 106115288703129) (lf 106115288703129)) (node (lf 66528037642343) (lf 7305676339897124077576) (lf 66528037642343) (lf 66528037642343)) (node (lf 3350935) (lf 891810590539431986) (lf 3350935) (lf 3350935))) (node (node (lf 10478020867438799912972) (lf 1134990677303197720) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 581699) (lf 105012756250636) (lf 581699) (lf 581699)) (node (lf 1657395039200723048) (lf 747674511205515276) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3285391))) (node (node (node (lf 11074117765) (lf 107212853313564) (lf 11074117765) (lf 11074117765)) (node (lf 4093992997) (lf 138550679928886) (lf 4093992997) (lf 4093992997)) (node (lf 13893165199) (lf 122607492546610) (lf 13893165199) (lf 13893165199)) (node (lf 1056887) (lf 7248248852) (lf 1056887) (lf 1056887))) (node (node (lf 79174300680324) (lf 107214866579514) (lf 79174300680324) (lf 79174300680324)) (node (lf 64325255864341) (lf 8043681235024925491252) (lf 64325255864341) (lf 64325255864341)) (node (lf 1585337444088922144) (lf 14966227026) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3375385) (lf 909818389160493094) (lf 3375385) (lf 3375385))) (node (node (lf 14429659287) (lf 7084387473004291375120) (lf 14429659287) (lf 14429659287)) (node (lf 102816351084699) (lf 963883576398102606) (lf 102816351084699) (lf 102816351084699)) (node (lf 1117024664621449416) (lf 8560117987306438590472) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3227975) (lf 101162854940728) (lf 3227975) (lf 3227975))) (node (node (lf 1826977) (lf 113260167282716) (lf 1826977) (lf 1826977)) (node (lf 98531217821735768226848834) (lf 122606686879764) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 68727597867109) (lf 828739301277106188) (lf 68727597867109) (lf 68727597867109)) (lf 3424633))) (node (node (node (lf 13356032135) (lf 12886237248) (lf 13356032135) (lf 13356032135)) (node (lf 11745452199) (lf 136352327729216) (lf 11745452199) (lf 11745452199)) (node (lf 12470512451469747699730) (lf 14965833788) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2023663) (lf 7785299988) (lf 2023663) (lf 2023663))) (node (node (lf 13892706443) (lf 109957605818403) (lf 13892706443) (lf 13892706443)) (node (lf 93696104730988573316399126) (lf 8855301948771138011194) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1990851) (lf 7305541231908302716936) (lf 1990851) (lf 1990851)) (node (lf 3178789) (lf 828755797172748330) (lf 3178789) (lf 3178789))) (node (node (lf 101715631349897) (lf 9297861658262689251352) (lf 101715631349897) (lf 101715631349897)) (node (lf 4094124061) (lf 860280996443275272) (lf 4094124061) (lf 4094124061)) (node (lf 7315742797) (lf 8560199052099731406856) (lf 7315742797) (lf 7315742797)) (node (lf 3162451) (lf 108859436351548) (lf 3162451) (lf 3162451))) (node (node (lf 4362346521) (lf 9150422815860589019164) (lf 4362346521) (lf 4362346521)) (node (lf 57729259970569) (lf 127558314950676) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712130743) (lf 1044912086343778316) (lf 16712130743) (lf 16712130743)) (lf 3539327)))) (node (node (node (node (lf 286739) (lf 878287699444989976) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 109962840309806) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 105014367256612) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1153058410315186360) (lf 765703198936973332) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1006739467) (lf 16912769148) (lf 1006739467) (lf 1006739467)) (node (lf 63225878437907) (lf 14630518874) (lf 63225878437907) (lf 63225878437907)) (node (lf 1794139) (lf 127558314950724) (lf 1794139) (lf 1794139)) (node (lf 17249018049) (lf 828752495953510436) (lf 17249018049) (lf 17249018049))) (node (node (lf 1543675923) (lf 1135043458626453624) (lf 1543675923) (lf 1543675923)) (node (lf 66524279136281) (lf 1080969471202164800) (lf 66524279136281) (lf 66524279136281)) (node (lf 7449927719) (lf 738665109706276872) (lf 7449927719) (lf 7449927719)) (node (lf 3326259) (lf 97862038290482) (lf 3326259) (lf 3326259))) (node (node (lf 8043618171440365453450) (lf 8855247886883911794712) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564847) (lf 122604674187272) (lf 1564847) (lf 1564847)) (node (lf 16040943823) (lf 6272631652368769122316) (lf 16040943823) (lf 16040943823)) (node (lf 3195235) (lf 7785513028) (lf 3195235) (lf 3195235)))) (node (node (node (lf 872488965) (lf 1080971123154092056) (lf 872488965) (lf 872488965)) (node (lf 1035923583015338118) (lf 131953475846196) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1495254455082844172) (lf 93464864194602) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 9298289549712696230074) (lf 891810587452260372) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 15944059559947) (lf 981891933230809140) (lf 15944059559947) (lf 15944059559947)) (node (lf 64325255864371) (lf 9298239972726016966702) (lf 64325255864371) (lf 64325255864371)) (node (lf 1826911) (lf 111057050419274) (lf 1826911) (lf 1826911)) (node (lf 3326217) (lf 909817291930681380) (lf 3326217) (lf 3326217))) (node (node (lf 10182836931262867980292) (lf 102264245534736) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 864792845495992472) (lf 1080973869248675912) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 13282160193960349040712) (lf 765686711228645384) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3473729) (lf 1044932977870307378) (lf 3473729) (lf 3473729))) (node (node (lf 270363) (lf 8855419023669752184856) (lf 270363) (lf 270363)) (node (lf 1663171) (lf 909804096918732812) (lf 1663171) (lf 1663171)) (node (lf 2105585) (lf 765688906493804556) (lf 2105585) (lf 2105585)) (lf 3482023))) (node (node (node (lf 2617319431) (lf 107212853477404) (lf 2617319431) (lf 2617319431)) (node (lf 7315365931) (lf 119859250413626) (lf 7315365931) (lf 7315365931)) (node (lf 16174932113) (lf 105015708975160) (lf 16174932113) (lf 16174932113)) (node (lf 1007727) (lf 5503483924) (lf 1007727) (lf 1007727))) (node (node (lf 1171471) (lf 105564055633984) (lf 1171471) (lf 1171471)) (node (lf 64324987297813) (lf 981883680853688372) (lf 64324987297813) (lf 64324987297813)) (node (lf 942183) (lf 127551134302303) (lf 942183) (lf 942183)) (node (lf 3490073) (lf 891803990382641190) (lf 3490073) (lf 3490073))) (node (node (lf 14429642887) (lf 9150485859658302554128) (lf 14429642887) (lf 14429642887)) (node (lf 855786745484361882) (lf 122606687084582) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7315742763) (lf 891787497708158984) (lf 7315742763) (lf 7315742763)) (node (lf 3424585) (lf 1044936275599704120) (lf 3424585) (lf 3424585))) (node (node (lf 1826971) (lf 138548935098396) (lf 1826971) (lf 1826971)) (node (lf 98531217821735768159698950) (lf 4228349972) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13724918087124272316468) (lf 8560117989505461846028) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3187075))) (node (node (node (lf 40133315338247) (lf 1335372) (lf 40133315338247) (lf 40133315338247)) (node (lf 16040452263) (lf 13422559304) (lf 16040452263) (lf 16040452263)) (node (lf 12618104422856248672278) (lf 122609103093820) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1958079) (lf 6272640672762163413028) (lf 1958079) (lf 1958079))) (node (node (lf 7600842263877932630150) (lf 117660831105100) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 101717107859607) (lf 9298059835337991585850) (lf 101717107859607) (lf 101717107859607)) (node (lf 7852597349) (lf 630578722407284744) (lf 7852597349) (lf 7852597349)) (node (lf 3326245) (lf 93466273480746) (lf 3326245) (lf 3326245))) (node (node (lf 828750302635278472) (lf 102264782405656) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 35738221977629) (lf 74773166522376) (lf 35738221977629) (lf 35738221977629)) (node (lf 7315693645) (lf 1044909887589253128) (lf 7315693645) (lf 7315693645)) (node (lf 3359063) (lf 127550328815676) (lf 3359063) (lf 3359063))) (node (node (lf 6510092321) (lf 7600923335263932383260) (lf 6510092321) (lf 6510092321)) (node (lf 13490512009) (lf 14966226964) (lf 13490512009) (lf 13490512009)) (node (lf 16577650871) (lf 891789699281633292) (lf 16577650871) (lf 16577650871)) (lf 107214463729699)))) (node (node (node (node (lf 1204357) (lf 878300893584719896) (lf 1204357) (lf 1204357)) (node (lf 125356406513826) (lf 131953073193006) (lf 125356406513826) (lf 125356406513826)) (node (lf 1053962173398212802) (lf 1004400584578973734) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8255332411) (lf 91266713174036) (lf 8255332411) (lf 8255332411))) (node (node (lf 5033287691) (lf 878304193596047406) (lf 5033287691) (lf 5033287691)) (node (lf 100617462112403) (lf 16643981408) (lf 100617462112403) (lf 100617462112403)) (node (lf 12765696389844703002650) (lf 12818743364) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3187075) (lf 90164517371940) (lf 3187075) (lf 3187075))) (node (node (lf 3422773267) (lf 684626313297985552) (lf 3422773267) (lf 3422773267)) (node (lf 66524816023577) (lf 9298239982621621616704) (lf 66524816023577) (lf 66524816023577)) (node (lf 15638257831) (lf 738665112927502344) (lf 15638257831) (lf 15638257831)) (node (lf 3522871) (lf 891810587452407858) (lf 3522871) (lf 3522871))) (node (node (lf 18143888187405) (lf 864774697781821464) (lf 18143888187405) (lf 18143888187405)) (node (lf 11806492703664705601568) (lf 76972189450252) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040714415) (lf 7305649320498383061004) (lf 16040714415) (lf 16040714415)) (node (lf 3342691) (lf 1044946171204354122) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1409392645) (lf 10940022812) (lf 1409392645) (lf 1409392645)) (node (lf 3959808043) (lf 105565330604086) (lf 3959808043) (lf 3959808043)) (node (lf 12322920488879339946054) (lf 1044957720505810986) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 70926889558125) (lf 101159096746004) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1946296333) (lf 107214598144054) (lf 1946296333) (lf 1946296333)) (node (lf 29140480991253) (lf 837768493180338228) (lf 29140480991253) (lf 29140480991253)) (node (lf 778319) (lf 111057922941002) (lf 778319) (lf 778319)) (node (lf 3490065) (lf 765703200144965670) (lf 3490065) (lf 3490065))) (node (node (lf 3691192343) (lf 113259361976336) (lf 3691192343) (lf 3691192343)) (node (lf 1116998273120780440) (lf 963883575726948428) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 136905372803303) (lf 8560090965708674318344) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178821) (lf 909828284765143096) (lf 3178821) (lf 3178821))) (node (node (lf 516123) (lf 9298239960631389061144) (lf 516123) (lf 516123)) (node (lf 11953940559313576148996) (lf 1044912086343999500) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7986896979) (lf 765688909715030028) (lf 7986896979) (lf 7986896979)) (lf 3178869))) (node (node (node (lf 9597689991) (lf 12080021539) (lf 9597689991) (lf 9597689991)) (node (lf 7315169293) (lf 138550948364346) (lf 7315169293) (lf 7315169293)) (node (lf 131955221397648) (lf 122607895199800) (lf 131955221397648) (lf 131955221397648)) (node (lf 2105591) (lf 108857154650132) (lf 2105591) (lf 2105591))) (node (node (lf 5301739535) (lf 981890282822516800) (lf 5301739535) (lf 5301739535)) (node (lf 12349513906) (lf 1135006070466150452) (lf 12349513906) (lf 12349513906)) (node (lf 1990885) (lf 14966227052) (lf 1990885) (lf 1990885)) (node (lf 3473693) (lf 801734196187250730) (lf 3473693) (lf 3473693))) (node (node (lf 13745439023113) (lf 85772107743256) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227823600260169882) (lf 1004379691844468744) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040943787) (lf 74774038937608) (lf 16040943787) (lf 16040943787)) (node (lf 3293515) (lf 108856349327420) (lf 3293515) (lf 3293515))) (node (node (lf 1564815) (lf 810733701276532764) (lf 1564815) (lf 1564815)) (node (lf 7896134315035445444742) (lf 6375899156) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8121147507) (lf 891789696731414540) (lf 8121147507) (lf 8121147507)) (lf 3416479))) (node (node (node (lf 40133852274697) (lf 14362894422) (lf 40133852274697) (lf 40133852274697)) (node (lf 16174817455) (lf 13825065036) (lf 16174817455) (lf 16174817455)) (node (lf 14430036119) (lf 7248273468) (lf 14430036119) (lf 14430036119)) (node (lf 8658067553) (lf 765702100633337892) (lf 8658067553) (lf 8658067553))) (node (node (lf 1224996691971784716) (lf 138546787221539) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 135801968418983) (lf 8855419042361449857082) (lf 135801968418983) (lf 135801968418983)) (node (lf 7315693637) (lf 801715503818244104) (lf 7315693637) (lf 7315693637)) (node (lf 3309863) (lf 8560181056392919564330) (lf 3309863) (lf 3309863))) (node (node (lf 3959644179) (lf 113259898847256) (lf 3959644179) (lf 3959644179)) (node (lf 68723839311901) (lf 891817738707189768) (lf 68723839311901) (lf 68723839311901)) (node (lf 7584211051) (lf 747674506507747340) (lf 7584211051) (lf 7584211051)) (node (lf 3359067) (lf 7785513020) (lf 3359067) (lf 3359067))) (node (node (lf 10805780625) (lf 9150449837458353291292) (lf 10805780625) (lf 10805780625)) (node (lf 1646729) (lf 1004403882979688484) (lf 1646729) (lf 1646729)) (node (lf 70926621122665) (lf 76973062373388) (lf 70926621122665) (lf 70926621122665)) (lf 119859854393379)))) (node (node (node (node (lf 1204359) (lf 900827138058944536) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 102266661453876) (lf 1368103) (lf 1368103)) (node (lf 8634058124478159274122) (lf 122606687125542) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980599019) (lf 93462515236884) (lf 16980599019) (lf 16980599019))) (node (node (lf 11476770955) (lf 981891932828155950) (lf 11476770955) (lf 11476770955)) (node (lf 8929061901273753084066) (lf 138555109113976) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16846119067) (lf 108858027163718) (lf 16846119067) (lf 16846119067)) (node (lf 3285391) (lf 891802890871013412) (lf 3285391) (lf 3285391))) (node (node (lf 12013756563) (lf 9297843639466133225488) (lf 12013756563) (lf 12013756563)) (node (lf 101717107974297) (lf 109957605851208) (lf 101717107974297) (lf 101717107974297)) (node (lf 16577781927) (lf 6567806576947399835656) (lf 16577781927) (lf 16577781927)) (node (lf 3391803) (lf 97863783186482) (lf 3391803) (lf 3391803))) (node (node (lf 10477894764999764770828) (lf 927825091357147160) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 17248559265) (lf 860278797688422412) (lf 17248559265) (lf 17248559265)) (node (lf 70926084186217) (lf 6272640659568023879692) (lf 70926084186217) (lf 70926084186217)) (node (lf 3309929) (lf 111058459918410) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4630683653) (lf 878301993364799516) (lf 4630683653) (lf 4630683653)) (node (lf 1053944579064422562) (lf 117659958689846) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 13893198023) (lf 105015306321970) (lf 13893198023) (lf 13893198023)) (node (lf 14020102025499227619388) (lf 4563894292) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 5167620109) (lf 107214598307894) (lf 5167620109) (lf 5167620109)) (node (lf 33538930286613) (lf 864790090944610356) (lf 33538930286613) (lf 33538930286613)) (node (lf 193522637217886) (lf 127550328922194) (lf 193522637217886) (lf 193522637217886)) (node (lf 3195157) (lf 828753594928267302) (lf 3195157) (lf 3195157))) (node (node (lf 5838921751) (lf 136349106503696) (lf 5838921751) (lf 5838921751)) (node (lf 32439015923739) (lf 131948912312396) (lf 32439015923739) (lf 32439015923739)) (node (lf 1117024664621465828) (lf 828737102790721544) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3293509) (lf 891813885987291192) (lf 3293509) (lf 3293509))) (node (node (lf 1319067) (lf 102265050841116) (lf 1319067) (lf 1319067)) (node (lf 56630687899719) (lf 76973599350796) (lf 56630687899719) (lf 56630687899719)) (node (lf 16577880243) (lf 801717704989229068) (lf 16577880243) (lf 16577880243)) (lf 3342709))) (node (node (node (lf 11208351879) (lf 12215148598) (lf 11208351879) (lf 11208351879)) (node (lf 1351139265865924620) (lf 117660629778496) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 63228026216531) (lf 122607895478328) (lf 63228026216531) (lf 63228026216531)) (node (lf 2056439) (lf 1044946171204288532) (lf 2056439) (lf 2056439))) (node (node (lf 9731956871) (lf 1116999922857476160) (lf 9731956871) (lf 9731956871)) (node (lf 30239992635415) (lf 7379562422871689527354) (lf 30239992635415) (lf 30239992635415)) (node (lf 1990887) (lf 6567671468958578475016) (lf 1990887) (lf 1990887)) (node (lf 3440927) (lf 801734199945347114) (lf 3440927) (lf 3440927))) (node (node (lf 10330428900450345598984) (lf 702645109854011416) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 68723839311931) (lf 738665112055087112) (lf 68723839311931) (lf 68723839311931)) (node (lf 1126030764498567338) (lf 74774039003144) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3408207) (lf 7248314428) (lf 3408207) (lf 3408207))) (node (node (lf 2214830097) (lf 837755297698627612) (lf 2214830097) (lf 2214830097)) (node (lf 1646665) (lf 111057050353684) (lf 1646665) (lf 1646665)) (node (lf 7986798647) (lf 76973599064076) (lf 7986798647) (lf 7986798647)) (lf 3383707))) (node (node (node (lf 9740205143286557491204) (lf 786499) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16107700398) (lf 16643981388) (lf 16107700398) (lf 16107700398)) (node (lf 2040023) (lf 14966227004) (lf 2040023) (lf 2040023)) (node (lf 8658034753) (lf 765702103854563364) (lf 8658034753) (lf 8658034753))) (node (node (lf 9731956873) (lf 1135020368882270286) (lf 9731956873) (lf 9731956873)) (node (lf 9076653869361651826838) (lf 8855337980866691924032) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6778560549) (lf 891787497707831304) (lf 6778560549) (lf 6778560549)) (node (lf 3326251) (lf 1044928579823796266) (lf 3326251) (lf 3326251))) (node (node (lf 6107389979) (lf 131951596797976) (lf 6107389979) (lf 6107389979)) (node (lf 8389107741) (lf 1004413776705437704) (lf 8389107741) (lf 8389107741)) (node (lf 7449960527) (lf 76969840640012) (lf 7449960527) (lf 7449960527)) (node (lf 3375457) (lf 108859436351556) (lf 3375457) (lf 3375457))) (node (node (lf 303139) (lf 85768350040092) (lf 303139) (lf 303139)) (node (lf 50033081294923) (lf 891817740586237988) (lf 50033081294923) (lf 50033081294923)) (node (lf 13872496543863466164280) (lf 765702099425329172) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 13087408144))))) (node (node (node (node (node (lf 286725) (lf 107212048007184) (lf 286725) (lf 286725)) (node (lf 1368227) (lf 98967723868206) (lf 1368227) (lf 1368227)) (node (lf 58829174300683) (lf 122606553022500) (lf 58829174300683) (lf 58829174300683)) (node (lf 17249018089) (lf 1044925280483049492) (lf 17249018089) (lf 17249018089))) (node (node (lf 900803498022609030) (lf 16644333688) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 32439284441139) (lf 14362083414) (lf 32439284441139) (lf 32439284441139)) (node (lf 2039961) (lf 6376013892) (lf 2039961) (lf 2039961)) (node (lf 17249050865) (lf 8560090981101837107236) (lf 17249050865) (lf 17249050865))) (node (node (lf 1187981) (lf 119859854442586) (lf 1187981) (lf 1187981)) (node (lf 66524279136309) (lf 1116998268757835840) (lf 66524279136309) (lf 66524279136309)) (node (lf 7986815079) (lf 6272631650169745866760) (lf 7986815079) (lf 7986815079)) (node (lf 3227955) (lf 97861098766386) (lf 3227955) (lf 3227955))) (node (node (lf 12550627467) (lf 7084360455804573614104) (lf 12550627467) (lf 12550627467)) (node (lf 1581247) (lf 1044957718224109576) (lf 1581247) (lf 1581247)) (node (lf 16175194343) (lf 76973061865484) (lf 16175194343) (lf 16175194343)) (node (lf 3514795) (lf 7248429124) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 963877532842246168) (lf 1597587) (lf 1597587)) (node (lf 127005875364007) (lf 117659824472116) (lf 127005875364007) (lf 127005875364007)) (node (lf 1495254455082893380) (lf 91267250511910) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 16846250203) (lf 828760191729549332) (lf 16846250203) (lf 16846250203))) (node (node (lf 13624369291) (lf 878307492533633076) (lf 13624369291) (lf 13624369291)) (node (lf 33538930286643) (lf 9150485876150976970798) (lf 33538930286643) (lf 33538930286643)) (node (lf 16980336797) (lf 108864469893190) (lf 16980336797) (lf 16980336797)) (node (lf 3178761) (lf 8560181053094384680996) (lf 3178761) (lf 3178761))) (node (node (lf 10182728842672787832836) (lf 9150287701274697891856) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 136902151184565) (lf 963880277863219272) (lf 136902151184565) (lf 136902151184565)) (node (lf 66527500755017) (lf 7453250292487068925960) (lf 66527500755017) (lf 66527500755017)) (node (lf 3375425) (lf 909824986767245362) (lf 3375425) (lf 3375425))) (node (node (lf 10537361549) (lf 7896134288639582126104) (lf 10537361549) (lf 10537361549)) (node (lf 614467) (lf 76972189843468) (lf 614467) (lf 614467)) (node (lf 1657395039200706664) (lf 747674511742386188) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3375473))) (node (node (node (lf 90169349832837) (lf 927848736091652124) (lf 90169349832837) (lf 90169349832837)) (node (lf 2885984269) (lf 105565599039546) (lf 2885984269) (lf 2885984269)) (node (lf 8781650092016033906830) (lf 1044940128856637490) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1056879) (lf 7785119764) (lf 1056879) (lf 1056879))) (node (node (lf 85771571798154) (lf 981891933633462330) (lf 85771571798154) (lf 85771571798154)) (node (lf 33538661720085) (lf 900818887963639860) (lf 33538661720085) (lf 33538661720085)) (node (lf 843877) (lf 127556167499880) (lf 843877) (lf 843877)) (node (lf 3408153) (lf 1044926379994873894) (lf 3408153) (lf 3408153))) (node (node (lf 12282159251) (lf 864770298393133072) (lf 12282159251) (lf 12282159251)) (node (lf 138001260109995) (lf 9298239990318203011150) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925227) (lf 828737105475076104) (lf 1925227) (lf 1925227)) (node (lf 3260743) (lf 8560181064089500958776) (lf 3260743) (lf 3260743))) (node (node (lf 1269911) (lf 10469769244) (lf 1269911) (lf 1269911)) (node (lf 98530627489893313900199942) (lf 105014769303572) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 68727597867061) (lf 828739301813977100) (lf 68727597867061) (lf 68727597867061)) (lf 3449251))) (node (node (node (lf 7305658333200028598407) (lf 13087801408) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745452175) (lf 138551351017536) (lf 11745452175) (lf 11745452175)) (node (lf 12470512453668770955282) (lf 108858027065404) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2023647) (lf 127550597431316) (lf 2023647) (lf 2023647))) (node (node (lf 11745222791) (lf 1117002666804314147) (lf 11745222791) (lf 11745222791)) (node (lf 101717107957927) (lf 9150449853951027707962) (lf 101717107957927) (lf 101717107957927)) (node (lf 8929278100447367282850) (lf 7453115184498247565320) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195173) (lf 93463052255274) (lf 3195173) (lf 3195173))) (node (node (lf 10805780617) (lf 95667712540696) (lf 10805780617) (lf 10805780617)) (node (lf 8389107771) (lf 1004403881100640264) (lf 8389107771) (lf 8389107771)) (node (lf 68727060930637) (lf 909801898767892488) (lf 68727060930637) (lf 68727060930637)) (node (lf 3195219) (lf 1044946171204288572) (lf 3195219) (lf 3195219))) (node (node (lf 6509830169) (lf 9297996768450533867548) (lf 6509830169) (lf 6509830169)) (node (lf 1477237857281687620) (lf 12818677780) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 16577880247) (lf 76973062258700) (lf 16577880247) (lf 16577880247)) (lf 107212047671312)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10939990040) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773348927598900822020) (lf 11677564974) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 99740291179273090748661770) (lf 90167738884132) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8389615707) (lf 801731996492808212) (lf 8389615707) (lf 8389615707))) (node (node (lf 2885787659) (lf 16913031292) (lf 2885787659) (lf 2885787659)) (node (lf 92487031301390908245950482) (lf 131956025983066) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 50033349713947) (lf 12818677828) (lf 50033349713947) (lf 50033349713947)) (node (lf 17248952513) (lf 7305739405685070168100) (lf 17248952513) (lf 17248952513))) (node (node (lf 1812111379) (lf 5756068777307456864272) (lf 1812111379) (lf 1812111379)) (node (lf 35737953542169) (lf 1116998268757999680) (lf 35737953542169) (lf 35737953542169)) (node (lf 6912794663) (lf 738665110243147784) (lf 6912794663) (lf 6912794663)) (node (lf 3359031) (lf 1044932977064640562) (lf 3359031) (lf 3359031))) (node (node (lf 1286173) (lf 837753098675372056) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 105012488208392) (lf 1581121) (lf 1581121)) (node (lf 16040943791) (lf 6789140486433576091660) (lf 16040943791) (lf 16040943791)) (node (lf 3228003) (lf 1044943972449714246) (lf 3228003) (lf 3228003)))) (node (node (node (lf 1409359877) (lf 1116999920173121560) (lf 1409359877) (lf 1409359877)) (node (lf 1035927981061849222) (lf 136351522422836) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1695823) (lf 122606955495466) (lf 1695823) (lf 1695823)) (node (lf 2072701) (lf 1044932977064558612) (lf 2072701) (lf 2072701))) (node (node (lf 42332338626571) (lf 107214464090164) (lf 42332338626571) (lf 42332338626571)) (node (lf 33538661834789) (lf 7084387492795500675124) (lf 33538661834789) (lf 33538661834789)) (node (lf 794719) (lf 122609103159370) (lf 794719) (lf 794719)) (node (lf 3326221) (lf 1044925280752042020) (lf 3326221) (lf 3326221))) (node (node (lf 10182836931263069331460) (lf 105562780467216) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1116998273120780468) (lf 1117002666804510792) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 13282196222757368004680) (lf 801715504489578504) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3506497) (lf 97864320385074) (lf 3506497) (lf 3506497))) (node (node (lf 270351) (lf 1080947480969609240) (lf 270351) (lf 270351)) (node (lf 42336097181701) (lf 76972189958156) (lf 42336097181701) (lf 42336097181701)) (node (lf 1990771) (lf 765688907030675468) (lf 1990771) (lf 1990771)) (lf 3506545))) (node (node (node (lf 4764803079) (lf 1135014318951071772) (lf 4764803079) (lf 4764803079)) (node (lf 7315218445) (lf 12483035194) (lf 7315218445) (lf 7315218445)) (node (lf 16174882961) (lf 122607895019576) (lf 16174882961) (lf 16174882961)) (node (lf 974959) (lf 127550328700948) (lf 974959) (lf 974959))) (node (node (lf 1140973579) (lf 107215269232704) (lf 1140973579) (lf 1140973579)) (node (lf 101716973740197) (lf 98962489573428) (lf 101716973740197) (lf 101716973740197)) (node (lf 106994141370981130044981282) (lf 127558315049064) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375389) (lf 909818389160558630) (lf 3375389) (lf 3375389))) (node (node (lf 14429905047) (lf 79171280273424) (lf 14429905047) (lf 14429905047)) (node (lf 1126004372998078634) (lf 122608834625599) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7449960523) (lf 909801896486076424) (lf 7449960523) (lf 7449960523)) (node (lf 3162443) (lf 1044936275868319800) (lf 3162443) (lf 3162443))) (node (node (lf 1237135) (lf 6862999529118679597084) (lf 1237135) (lf 1237135)) (node (lf 127008023109831) (lf 12818284564) (lf 127008023109831) (lf 127008023109831)) (node (lf 13724936101522781798452) (lf 828739304498331660) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3219847))) (node (node (node (lf 40133852209159) (lf 1597516) (lf 40133852209159) (lf 40133852209159)) (node (lf 131403384938639) (lf 131954818023496) (lf 131403384938639) (lf 131403384938639)) (node (lf 12618104422856248573974) (lf 6376013884) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9445859000902036996286) (lf 747687702123823140) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1187857) (lf 119859854393420) (lf 1187857) (lf 1187857)) (node (lf 135802102669479) (lf 981886979388571706) (lf 135802102669479) (lf 135802102669479)) (node (lf 7047258181) (lf 738665108095533064) (lf 7047258181) (lf 7047258181)) (node (lf 3162407) (lf 891806189405896746) (lf 3162407) (lf 3162407))) (node (node (lf 1269787) (lf 105563317338136) (lf 1269787) (lf 1269787)) (node (lf 68723839311925) (lf 122604673794056) (lf 68723839311925) (lf 68723839311925)) (node (lf 8389501005) (lf 1044909888126124040) (lf 8389501005) (lf 8389501005)) (node (lf 3424599) (lf 7248429116) (lf 3424599) (lf 3424599))) (node (node (lf 10805813401) (lf 8043645193033766928412) (lf 10805813401) (lf 10805813401)) (node (lf 15638012103) (lf 1004393987374891044) (lf 15638012103) (lf 15638012103)) (node (lf 9150697582724241866934) (lf 8560199054298754662412) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 107214597963811)))) (node (node (node (node (lf 1335429) (lf 878301993096364056) (lf 1335429) (lf 1335429)) (node (lf 125355399856260) (lf 136351119769646) (lf 125355399856260) (lf 125355399856260)) (node (lf 981897982089117834) (lf 1004403883113906214) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8255266907) (lf 91267250044948) (lf 8255266907) (lf 8255266907))) (node (node (lf 5033517067) (lf 878307492130979886) (lf 5033517067) (lf 5033517067)) (node (lf 133602945179827) (lf 16912449632) (lf 133602945179827) (lf 133602945179827)) (node (lf 12765696389844702937114) (lf 7785406532) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3195139) (lf 1044925280483246116) (lf 3195139) (lf 3195139))) (node (node (lf 5570453523) (lf 684626314640162832) (lf 5570453523) (lf 5570453523)) (node (lf 11511056563710617616408) (lf 9298276011418640646208) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 16040911047) (lf 738665113464373256) (lf 16040911047) (lf 16040911047)) (node (lf 3211577) (lf 909824986230325298) (lf 3211577) (lf 3211577))) (node (node (lf 33537319477269) (lf 8855301930079440338968) (lf 33537319477269) (lf 33537319477269)) (node (lf 11806492703664705568800) (lf 122604941901836) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8855513644349823500462) (lf 7453223273088327909388) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3178857) (lf 111057922834506) (lf 3178857) (lf 3178857)))) (node (node (node (lf 2483134469) (lf 13087506460) (lf 2483134469) (lf 2483134469)) (node (lf 90068884532267569981440010) (lf 109963377180726) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12322848423038629232654) (lf 105014769909802) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 70926889558077) (lf 1044936275599491092) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 42333143965709) (lf 927848737836482614) (lf 42333143965709) (lf 42333143965709)) (node (lf 64324987412517) (lf 7379562419573154644020) (lf 64324987412517) (lf 64324987412517)) (node (lf 1827035) (lf 111063493148746) (lf 1827035) (lf 1827035)) (node (lf 3522833) (lf 765703203366191142) (lf 3522833) (lf 3522833))) (node (node (lf 5838675991) (lf 119856431841296) (lf 5838675991) (lf 5838675991)) (node (lf 1116998273120764056) (lf 1080977167783411788) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 136904835915977) (lf 801715507710803976) (lf 136904835915977) (lf 136904835915977)) (node (lf 3195205) (lf 1044936275599523896) (lf 3195205) (lf 3195205))) (node (node (lf 188431) (lf 95667980976156) (lf 188431) (lf 188431)) (node (lf 11953940561512599404548) (lf 1044957718492545036) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 8255332435) (lf 765688910251900940) (lf 8255332435) (lf 8255332435)) (lf 3195253))) (node (node (node (lf 10134560903) (lf 12080930868) (lf 10134560903) (lf 10134560903)) (node (lf 7315365901) (lf 109964048269376) (lf 7315365901) (lf 7315365901)) (node (lf 16107815056) (lf 1044957721445335096) (lf 16107815056) (lf 16107815056)) (node (lf 2105583) (lf 1044943972181000212) (lf 2105583) (lf 2105583))) (node (node (lf 5301723147) (lf 981891934036115520) (lf 5301723147) (lf 5301723147)) (node (lf 12148162724) (lf 837769591349788726) (lf 12148162724) (lf 12148162724)) (node (lf 1876163) (lf 630578715964833800) (lf 1876163) (lf 1876163)) (node (lf 3490077) (lf 801734196724121642) (lf 3490077) (lf 3490077))) (node (node (lf 18143619751945) (lf 6641530511643681980440) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738222026805) (lf 74773166194696) (lf 35738222026805) (lf 35738222026805)) (node (lf 16846250187) (lf 74774575808520) (lf 16846250187) (lf 16846250187)) (node (lf 3342667) (lf 111055641018428) (lf 3342667) (lf 3342667))) (node (node (lf 8191210140627507527822) (lf 9297969746852769595420) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486430125394151096454) (lf 14965833748) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8121147495) (lf 909804095509331980) (lf 8121147495) (lf 8121147495)) (lf 3506557))) (node (node (node (lf 9739988966106397196292) (lf 14631067738) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16174669969) (lf 14362001484) (lf 16174669969) (lf 16174669969)) (node (lf 135804116066455) (lf 7248535612) (lf 135804116066455) (lf 135804116066455)) (node (lf 8658067521) (lf 765702101170208804) (lf 8658067521) (lf 8658067521))) (node (node (lf 1224996691971784712) (lf 138551552344140) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 7010591510958326464662) (lf 900825483691229248) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7315693605) (lf 828737101985120264) (lf 7315693605) (lf 7315693605)) (node (lf 3326247) (lf 891806191956049962) (lf 3326247) (lf 3326247))) (node (node (lf 6107127827) (lf 117657945423896) (lf 6107127827) (lf 6107127827)) (node (lf 4094074909) (lf 1004411577682149384) (lf 4094074909) (lf 4094074909)) (node (lf 7584211047) (lf 765688905285664780) (lf 7584211047) (lf 7584211047)) (node (lf 3391835) (lf 909835981346619460) (lf 3391835) (lf 3391835))) (node (node (lf 12953329817) (lf 9298023790048298139676) (lf 12953329817) (lf 12953329817)) (node (lf 15638012041) (lf 122606552842276) (lf 15638012041) (lf 15638012041)) (node (lf 66528306077753) (lf 1044912086612508684) (lf 66528306077753) (lf 66528306077753)) (lf 878285499884830736)))) (node (node (node (node (lf 1597575) (lf 89620398833688) (lf 1597575) (lf 1597575)) (node (lf 56628540137479) (lf 105565196386356) (lf 56628540137479) (lf 56628540137479)) (node (lf 59928551710789) (lf 1004411579695415334) (lf 59928551710789) (lf 59928551710789)) (node (lf 16980599003) (lf 93463052107796) (lf 16980599003) (lf 16980599003))) (node (node (lf 13624254603) (lf 107214061436974) (lf 13624254603) (lf 13624254603)) (node (lf 8929043885775664726162) (lf 7379508373079091216430) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 138003407790235) (lf 122608834723910) (lf 138003407790235) (lf 138003407790235)) (node (lf 3293443) (lf 909817289648930852) (lf 3293443) (lf 3293443))) (node (node (lf 15944596496403) (lf 85771570872336) (lf 15944596496403) (lf 15944596496403)) (node (lf 136901614297269) (lf 1080973869248512072) (lf 136901614297269) (lf 136901614297269)) (node (lf 15503777959) (lf 6789167505832317108232) (lf 15503777959) (lf 15503777959)) (node (lf 3440955) (lf 97864320057394) (lf 3440955) (lf 3440955))) (node (node (lf 10478020867438799962132) (lf 963853888912982040) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1153027620231119008) (lf 747674510333100044) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13577380161132323242088) (lf 6789149493632830849036) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3342697) (lf 127550597431378) (lf 3342697) (lf 3342697)))) (node (node (node (lf 4630814725) (lf 878304192388087836) (lf 4630814725) (lf 4630814725)) (node (lf 1053937981793255562) (lf 12214599734) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16040714443) (lf 122607492366386) (lf 16040714443) (lf 16040714443)) (node (lf 14020102025499227553852) (lf 108856349261844) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 81000833945388945089052676) (lf 1135014320695902262) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 64325524332597) (lf 8855301945472603127860) (lf 64325524332597) (lf 64325524332597)) (node (lf 193520556818464) (lf 127558314950738) (lf 193520556818464) (lf 193520556818464)) (node (lf 3277077) (lf 828753595465138214) (lf 3277077) (lf 3277077))) (node (node (lf 10268893331) (lf 138548129792016) (lf 10268893331) (lf 10268893331)) (node (lf 67623924949035) (lf 136347495694412) (lf 67623924949035) (lf 67623924949035)) (node (lf 1080992019110461640) (lf 7305739390291907379208) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3342661) (lf 909828284765208632) (lf 3342661) (lf 3342661))) (node (node (lf 1319063) (lf 105563585773596) (lf 1319063) (lf 1319063)) (node (lf 47833655336967) (lf 122604942688268) (lf 47833655336967) (lf 47833655336967)) (node (lf 16846315699) (lf 8560090967907697573900) (lf 16846315699) (lf 16846315699)) (lf 3252619))) (node (node (node (lf 13355835527) (lf 13087719478) (lf 13355835527) (lf 13355835527)) (node (lf 1433647) (lf 119859653066816) (lf 1433647) (lf 1433647)) (node (lf 50033618214931) (lf 4563918908) (lf 50033618214931) (lf 50033618214931)) (node (lf 2056431) (lf 111057922768916) (lf 2056431) (lf 2056431))) (node (node (lf 11745239183) (lf 1135014321366990912) (lf 11745239183) (lf 11745239183)) (node (lf 93696104730989123407855654) (lf 864793388137316410) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1892547) (lf 6789032397843495747592) (lf 1892547) (lf 1892547)) (node (lf 3473695) (lf 828755793951522858) (lf 3473695) (lf 3473695))) (node (node (lf 101715094462601) (lf 702645111196188696) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094124085) (lf 1004392885984198664) (lf 4094124085) (lf 4094124085)) (node (lf 7584194667) (lf 74774575874056) (lf 7584194667) (lf 7584194667)) (node (lf 3440975) (lf 7785185340) (lf 3440975) (lf 3440975))) (node (node (lf 4362346525) (lf 7600896313666168111132) (lf 4362346525) (lf 4362346525)) (node (lf 57729259987013) (lf 122609103093780) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986667575) (lf 891789696731480076) (lf 7986667575) (lf 7986667575)) (lf 3408255))) (node (node (node (lf 684626317392527492) (lf 1597536) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 16107552912) (lf 16912449612) (lf 16107552912) (lf 16107552912)) (node (lf 1761433) (lf 108864469516356) (lf 1761433) (lf 1761433)) (node (lf 8657969249) (lf 6789203550022498926628) (lf 8657969249) (lf 8657969249))) (node (node (lf 1187983) (lf 981902379597906006) (lf 1187983) (lf 1187983)) (node (lf 9076653868811560468630) (lf 9150485886046581620800) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15638241445) (lf 909801896485748744) (lf 15638241445) (lf 15638241445)) (node (lf 3391789) (lf 93466273873962) (lf 3391789) (lf 3391789))) (node (node (lf 10537361555) (lf 136349643374616) (lf 10537361555) (lf 10537361555)) (node (lf 532543) (lf 105012487929864) (lf 532543) (lf 532543)) (node (lf 7449960495) (lf 76970377510924) (lf 7449960495) (lf 7449960495)) (node (lf 3408225) (lf 111056177938500) (lf 3408225) (lf 3408225))) (node (node (lf 319523) (lf 1116978477548699676) (lf 319523) (lf 319523)) (node (lf 58829174317131) (lf 1004411579561197604) (lf 58829174317131) (lf 58829174317131)) (node (lf 13872528070710259417144) (lf 801730896981164052) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 878300893047848976))))))
set_option maxRecDepth 524288 in
private def p26648 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11c6259847088df12cc2374437896a10da21ac4b5086910ee25a843a881b0e9c2064411874e1042205c3a70815119e1d48466897b12bc25e44bf895e12fa260c1ed098141b61c4906ca0a30e1c82850538712414a825c3252095084e1028212a13307ac81950978d06402a811c3ad204540961d690249fd30e8c7f45009870240227ecc2051fb1405e1d6901684e30e341384215840a0852223c4bb088d08ee104823a847f082411f423d841208f220ec3ad0839105e1d68416882b0eb420a42f987160be217ec38b05f90bfe1c582fe86ab0e241aa434f87120d3a1a6c389069908be103822e8457081c1154231840e08c2120c20904810a6e105829a853f082c14f4229840e08a21ecc3ab07b111e625c847885ef0e2c17b42fb87160bea151c20b05450a76105829c8543082c15042438412090a1ebc3ab07ad0f4e1d583d287ab0eac1ea4419875a106220dc3ad08350e7e1c3839e894312dc2504fa7875a3e9a1edc3ab07b5411e10490469fdf0e2c7f7509582220a3c818812ca1271e04364c7c70d9108b628f822ca12300f41da508f825a423681e83b4a117044c82d47738e261e1c3b947118f8e1c42844c18303550866114822b0022134410c50878b9a42161da90838e7a1eea840c11120b541fe36087baa0fb147428a860c84df19bc13781d687b7019428f83da81cf082c310861b0545038e07380e300510ed61d183b4a0f7006426b8216a0f3137c00f9018898312bc34184c0a0ef295c4b88309146d41d62688216a0e707843c4819f0db31ccc36c507183da4182837c1f502d941b6310834e898b12bc262506b8a2a15022c2c5870b0a139a834c38b02860bda833c7810f8b1f1c3e25065a0ca25bc185896aa0cb0c541868a348a7b145429e4df3883e10946f950638e0a1cd282dc3a3007a04ac81e83b495cf416c4bf49e595ce27d41ac89e4a0c312bc34184c120223eb21a8c38906a1417e0de81c702d94176021805900fd1bf639286fca0b729941848a42a0b307140e9816ca0af147428c866e851f080c147505583de05b2573c36506e22b9a829c62106a1401e3439006a0a31a241cf504f8f3a1aae3bd86aaa09b081c28a822aa0970e1c0fb839e86a70e241a95049871218841a950478ab602a412050458ce2171c31e504389de14ba2c7c5930b1e139a820c3e509de0ed281fc039076f13d41db473d8ef61cf2360c77b0d81084e0228212a07b1cfc361c7250d8540ee26d84dd0c593ebe28f8faea07315ec1c280d304c50e5633a837f03da0dcc1ca50378af615a42d150358cee0e4a819c4af0cfe130a818c7050d7540be1d584bb09720f6a3a0c5b30222173c3a082908e0b1f34382502d8ad215ac5a04ea59d4a13ec27b8f8c9d4b3a8c2798ea485c30e0c170502b80660ecc03c90298d521cda805c37f2015409e01983b2845b081c032826d0459409604f8416a04706140c08416a0431c9c380c7dd0e01407e25784c3033a40763bf901b8faa1b42065c61d0c36139a063c0c70026032a80cc2070459405e04f84189f5f081c7d75015836603d2809c173092d404639787858f0e1e12807c4ff201b011410b500b83da0e5a804c61902fa0d02314c3890c52401e2c2866ea00b12dc1c4862b0cdd400e15c811102594006278820e9fff01ec7fec6e70d531f3c3544ffb82060fdc0414ff9820e03127fbc73507693fd6310866e87630e8c1d84ff180823fc27f9c3a3076d1e863df87a09fe3040406244d989b2134c11f4feb8c72173a37ccfeb0df11a7634e87b90b9d3fbe2f6814f05f53fb608480828e9f1d3c7f5c7cd0e693fa627c803d076d3f9e089812c9fcb07840dd84c10db61f743be4fe3875216c408984669fc31ba435fc7a50d7d3f7e09b85d902ba17fc7eec6cd0f0e1f221fcc3f9010d3f6e1c181350bb60b8c2ff870f0fba1f027ecc4ff0429022604e80c0810f022400880869faf180c303866e8d430eb42ad80a908311a6627686a90d561a6435087b70f3a1734266852e9f970274132823e8def1bdc019802f1ca11d0638287cd0f691bbe7e586ee8def03bc37b87409fab12ec2ca84469cf73a5c1268e7a8def00cc017802b018a027437b8e1e9fa7050c18e816c8def093471e46a58d4a1bda7e8c6f50e931dec3a44fcf849a3bc27e6c7cd0e9d1d06019802d005e35fa34ac6950e81000600380010a1608827e5c7cd0f2d3f260a281d68e331a9438c47698d3a1da27e3c50907911e6634c87988e131a7438447438d321d0a7e2c4ff042d1bc63e786f09f8713fc7c44fc18b5614fa7dfc20504251d563508754842f081410b4fbd8f9a1bba37dc7bf0df5086e102821a9f77142c2974fb981f23ede3c186b38f5a1aca0a4c149029a00a27dac14b028e00a20a0c141027e00a27d9c0d301ed3ec62b780b908553ebe032822e8fa31c6c3ee87d09f5b0dfc1ca4fa99f520c441818a429f5329941838a349f4f06040c2841a9e973e9c7a584251e7d3e9e21184211e850aa61d682a91ed239fe2128f568553108c2108f5c854f0a9c7d38fa91d360aa478942a79cfe0afc15382bb1d113eae32d865303060d427d4c2ad05863a027d3cfa71cff3ea415982c91cfd3ea674982af1e093e9e7458f01056e3cea7d2c30f062220ba01bcfa5006e00b40188d72806f3e94677803719ad3e960178035007633627d1c1ed0725) (q (ReplayFast.packedGroup 6 0x45ce0f3917182b61b243c084c4a16742cc1cb516f8d0645b288bc1eb222d45b60f584c4a2d7177c09e82e2a1db0df411a90eca2d304dc2ec846ca2cf0a1416b516589fa0ed236cc3690db1458e7da8029052a0bea8b0c1e102e6428a2a2c1e10a89453e186914ea2bf0c3409a85db05c545768168b490ade2cf28adc52b152544fe3e0817106d2184489f51598a562a72320c5690c81455e0a78478a2ab183c813515383ce05728a8c5d90bf5453e09a9148a29b05fc0d550c78c22431a8a5c3f70a85452633d909383ce424a57ac6110c1e2bd28a3c32502d945160f2836f0cee0c3c1c951438712060c0eb510983060d4a856c07522111ca60f6823506b218640be90ad06861c743945127a24e0eca810d02104c545060f690aca27f1c6c1a1512f8306414a2a2c1710c320d0c89781a08a87150c26885449ff7077435a86d71ff544f606a81dd22772b9c89ccfb701e9444e33f81eb22251b6e36d80f4a26f07ac86d80f6a26b0134111513380ea0572898c1b10685438e0f08ae68e2b1d843c146518e2a1942813c675204d1d7e871875ea25f1b5c39046d982e2184436c81a0a13b15a484e512d809a142c800512b8f321b8a0bac175068144a618290dea24f14bc892c7990e6d400e801807ea2474054262512186e2446288fc51b07b144767df82150026136288dcfb721e11dde3bb877ea2333eb40d086d70e5d445e06a80f4a22b43741da51138af2035435b51118eda1df4262510f89fe1502875c17121d544362d187af0f0a12f2885c17f030200a2875c36921d5442609a815ca20f075c17982708db71acc36d475d8eee1d72882c1832091440e1f58446a1f71d3c1da50398af6034c3be87830e021acc3d2903921f603d2872c67706e64392880c3fd21ff160421c45bd8b7a19ba87ec58104c543ee12785a2a1f314bc3cc86e6a1ef3e9c22350f586fa376a879c17106b60682878c0d301e943be3328270a1db05c4875c61106853f2625c8fc8a1d319dc7d6863f21cf1e8c39450e583d202e43ec50e38ede11ba870c07501ed419683285a2a1bf07ac03a9093898a424c0ae50dd8dda1cfa86dcfb70989436638086b0a1af073c0b650d58c320ff424b50d381b610ea868c1df20c1433e31584a0a157078405a909921561e0c0d986b301e943361dd90cb8bbe04f423747d99f5a42cc07a46d98c7e1b643ec46d583421b5407a50c982860bf2863c6750ade409a862c5152031430e0b58086a18315e421c50bf8a3e0f6285cc60f092d42ae0f090aaa13b19cc85c90988b4f18443ee857b046a1e9c380871b213a098a2d0c5a70c8e168285ec1e1098942ee0ef90b6a1731dfc3c187a30f4a42d285bc6811f5942d631f864d0b4542ce35a872ea1631cbc857c785098942b63418faca157426480e81a0a1531a4c35d812aa14f05c40d050a5813e0322851c1a1203a13123d8c7310f61428634987348d9b1b34397509f82c2075a84ec1b30685426e8018082a0cb1314820c7850f5d40fe0848086a06f1b0c36f46d58d661b5281ac7690e7540ae3078494a04f131480fc63f202b1e8c3bf50138e7a1b72803c78d0ef93ee60f580b91f721312801c05500ae075a800c69f0db93fee80a81a09fef3ee484c4fe583761e4235bc0f50b461adc3d84fdb803601fa7e5c4f9210d3f1e30787b89f67035407b4fa380863efa573c67509891c8e39187888fcb13e47fb426f871a09ba3f1c4af1fc91d0610187408fc3078480f47df874640aa3eec673206d1f6e1868fda8fab109481f47d3806641023e7c61d200d1f368328ae68f8f0dfc81a43b787460eda3dfc3a3204d1ee625890128f670e947e347ad83fa40023d5c03d20051e1e0208ffa8ef708247e5439786fe0e5a131c38504c508de100823688270e9c209477983d23eca1e2c3a507890f2e1d283ca85c70e0c171422383fe088a110c1ff0441103e1d3840e85cb0e0c17242df87060b7a107c1fd041d0a4610182908e670dfc7d1439386fe0e4a1c8c37f07210ece1d183b288cb0ea423243c7874a0f1a1e4c3a507910f361d283cc88c70ea423144938962124a24bc4b1092d10e625a8438892312c424846d18e661b4208cc73302311cc639987308e471ccc39147158e661c5235bc7330d6d06ee3c381ba8daf1e1c36b47638f0e1d8a392c7870ef11ad63c386b48d9b1e1c366400f8e4a003a376c7250dd91abe39286ae8d5b1c94356470d8e4a1c3234fc77b0d3d1e963d687aa8ec31eb43b045bb8f8e16ea3b7c7c70edd1d363e3874c8f471f543e947778faa1dda3acc7d50eb11c763ea871c8dff1f5437f478d8fba1e32351c7dd0d451dd63ee87748edb1f743b6475b8fba1d6a38dc7dd0e351c3e3ee870e8f2b1e943dc47518f7e1d422c1c7cf0b051c5e3e787168dc31f3437046938f9a1a4a3b2c7cd0ec919463f286508f271f7c32847918fc619423c7c7e10ca11e363ed86508b771ecc2dd45838f46160a267c791099d1e2e3c784ce8dc71e3426746e18f16133a36fc795099d1b763c984ce83771b840dd46db8dbe06ea368c6e303751ae636e81ba8d471b6c0dd41198d720462007c6a3001d1a7e34f800e8d371a6c00746978d2e003a349c693001d130e0f084af09861dfc3ea86d102e2067c3e986110c7a1df43ee871b05720d061c0834086870e041a1449589621252236c4b308d9) (ReplayFast.packedGroup 6 0x1cec3dd83b507ba31cc24582cb171141fe665907f2016323283fc6610cb2190c4d2500ba3a6107c6594c3581ae03643494bb7a0fe173a4cfc99f18ae32345f2803d197e333c2d88113058a46942324b35896e12ec81286a1176e30d41278cca9607036c87e4aa98976114a1f8c3f1239d26ae01e8be4933f26ac4cf91d5060212e425d8b351672332c083827904ee2edc5818aa9049e1a0c805902181b6160481051d5a3aa32cc6658423020e2eda8ead1d31919267e4cf84bb090a114a8e9c4b7097640945db8425199526ae4cf84bb090a11424d3d0410b49267e25d84b9134e12dc4d5899f23a60ff45db8ccb1966093c3508c34a3a712ec25c89a7096e26ac812899f07fa32ca873d0e70c791e6e3ca879aa3a30b3410751cf80b60f528e6c62b03160d4a85fc065217d472e83385fa9feb1a1c7fa5031a0620a428e4d1250a59471e19c8240a38b182c2a04d09848e34aa677cd09056e0ae46774d0999ea0b3468451c389c209028e0c23f237f136c80c51bd8ab6106a0b4c16902c6075a8d3c0910a96469a8ddc50907c6013c1e451b985962ff40cc87bb0d823f9a8dbc2e7045d46ae31086428de3142c89a46978de21a5a8d3c423081d46963b5919b8d8604aa8cbc4250765455e2f69156a31b134c268843d07ae006c20c518585221eac1b485cea303329c2fd51198f1a1f042ff511587e2020283ac1df2231413608380c69fd71f143694fdd822e16e42334cd1a3561e42653c7310f95328e148870d0dbd326e33e83968d4b1a9439f4c8b802a00847fc4c7f831e032261bc6930d7530c624684aa985705641f2905a981b005401080c49817006c0624c0980824692600c0150042030a03bc04d02b201da5fec5b11fd52fe62fb85cc97e701ec827852c97e314242964b9d841e43741d94231973a41341184bc189c2090a5d9d02907692e262f885cc96b700cc1da902900f508c65ce8b5b04612dfe3a486dc96f31cd41da4b758d3a1d1a5b8c0330e7e1cdc356879900fa0c348214b5b87160e34114801107160e3483a822a95af004410b423184622b5c27884ef17f12b5e64584fd181108c61188b9c8d6f04dc8a8865b9fba056a2aec5990a590cc632d86690c190a2e8c28a1a850300fc56b820e84630cc414082a504620a2c5f982b917810a2e152823107160e3415b8bb28503469c1c68387051631fc6458bf90a1246045b8804f07c600c410786eb0dce1aac140428b8662469c61585b316fe0a2c5fe8ca30aba0f9461b91b719361bac20f873d0f7d15768d38ca30aba2dd45bc854d181a30c2145cb7f0516302c35b8b8895af1b9c3cc918c85172dfc1ef85090b66080c1d1838907160e34653918116b6013c01982290456006c26d824317e2153414586dd18021d2456b8418998f15843704c2b992a30aa65bc03f18b532561c4838b071a32541144ca7807e0f7c62dd115041d0cc61c4838b071a0cc46158c5b192b007415184dd0455316e1c5838d04513126027815900f930ae1c5838d17e62ece62482291766136c1c4838d0036090c1248c2a97670e2c1c6822a84630e241c5838d053a0a6c26e801d04610cc61988b7f9812331c8cd825517652b5e21783c886630cc456b8b7f23022dc25bfcb7f171346045c44b7f8aba2de46068b7f0a9a316a5bfcb750b722dfa5bcd18116f12dfe8c08b7e96eb15741d18c9504061b8c3a191a707160e34114822b2302012400d84db16ea2de420c83df085e1eca2aec3fb0ab932568d3838b071a140c284823100b22dd22aec663071219b41c5838d192a136c2ae8231003608ea64ac389071a092411e8c5ba3022d9256bc33123022d6a145c54d0746080c1c4838b083e025c1d987350dc21a4c146828b15ad0cc68d38330986f469c606824918611ade61b83e30d6e1efa61bc0310a120f8c027838d070e1cfc39b86ad05031e6403d82810a591ade018850907c6013c1d287d30e6a1cfc39b86950d5a1e643d9807d00f614b429781e301aa02e433c856b0af21ada606c389071a2eee2ad80a904850cc61c4838d192a329c6068cd1007e0f940278509049230dc19887bf084a107c5dd8cb7013e465a198c38b070e1cfc39b86ad0dda1e6403e87ad0a5e054c15283130be20cc462d51b780620adc3d651b5a25614ba8d9c54d0dc146c62a8840ea15f136c20c4713a15e1c4a8d7c4dd054546b608985b108c943e627890f90f5946ae25a80db037546a63a18696a34f0e2c1c6851f00ca08c2826c38b071a41328d2c0812347006c06151a18b561142612c43d0d410f1628483c49833016c1ec4c13812e15442084b9d973a46546098c25049a30628cac389071a46528cfc23d047646762698013042d2e765ce8c1904ae30928cdc38d070e041c13d5199825641fc2e651978ab6090a8cac09d0475464e1f185092323013c1e5518f80763f860958fe1041d46361ef85092085459601f9164a31716e408b8464a313083c2e687950dd1461e2d985cc850303bc2cc82808ee71dcc237518592d20c2450f5183890e0cb28c0c38b071a0164114517f8af6168a8bec3810c221e323ecc1e90fb1274e4e98ac906d22ac22dec5bf0b7918fe308863e8bf317642fc50ff81b643fa8bdc769099d1dc6891863a8ec303543b8876d0ec21df421d864722d945e601884fb05863ff603e8ffd041d45de09b91758cf6))) (q (q (ReplayFast.packedGroup 6 0x7dc8a34f2d81b64402792c17d21a9086610282189c5b0dc485d47d587461f523e9c3a30fa51cce34187329977010c7e24c238d12412a2fac5f5184532ce2778cb29903176c1704c6980c60f5262dc05f03ad31260f880dd03ad311628582209887310c15b82b51cb5310e71682cd1e4930ae6158f2d059a38ba615c2b7056a39a2610c1cd0396307e2de82a0904f12ec07081d6904b209441384e686af0d5c1ad89d4983b034c89c9098983707843419120982f029c24d841a982b02741204bf983e60e7a5f7c17317512f7e0f0819e975307840d04b7783be43ca5b1c67b22a10ffe1d286950dc20ffc8dd4b4d9976107461d4b418b660a3a59ac67b03ce44448b44aa987be42424cfc76508c9116625d810708b11dce089811118891a666328251175118ce33d91608beb148c47383db183a0f7c29185f509de0ed439d87950e7e1b0c6108c290c660b2c60d46338b6212dc7f38ca10b9d17d601e88e6895b00bc62443db87b613b44cf43db89720f6c2e6878f16c60f9429188e7005e267c2fa84ad02a618cc84385f107d6122a319c523166a239a256c5cd0f1e2d8c1f2852311ce18cc55443db8b9a1e3c5b183e50a46239c319899f0d3216c43b984ad07b62aa659a905a87b7307c3c78b6307ca148c1ed8aa911ce00bc0a98159182e0b3c17383330be2421c59ac2cb23a91dce1d187d30e6a1d9438283e5057230ac82d81550ee52aa625c84bb17dd0f6e29183db11cd173625c84bb16690f6e319878f16c600c42788aa9041e1bac39e83db0b991dce2dc828f08ca45ac2ef877287b712ec25c83db0f1e2d8c34c83a90fa632022e6c78f16c600c4278820f0dd21e54375873d09723f840a98b4107ba122c2f8899f0bea17325a0c3b518392aa616391d493570b9c197478f87ea0424554463382261a622fac5b10d31151e02182168a0f1c1410186e10522151c8e343f18082040404142df8a46239c284850b133e0fc416f82a50a060b3415c8bdf095a141c0088fbe8a0f40bc8db8c1e895b12e425d8b7687e314242858c17133e0b7c29182c511cd0b7e5a085090a16267c60a803d0a12142c1f88503097212ec5fc8bdf05be0f741f283d316c6307c0b5804313550b7e60a803d17f22f7c284850b07e2141c28284c7099a140c25c84bb210e17d416f8c1f07d60f4a16fc03d076a1cec3ca85cf210e0c045a684b9095a12ec1ed86330f1e1c445a78c4305be0b3c1738a1a969f00f41da87350e0a0444147915f20b518ce25d84b907b618cc6344b4d897212ec5a783db16992fe62638bf8982b148c4734bf998b6131c266852723112e2639c87a10ae12dde62183db18291a6625c84bb18420f6c64f43f18a46239c2858509182e267c2fb86590cce148c30683f116c612e4017815920b2122c5bb83dd00121a6403e43f18a16142460b84c7099a196425c86670a46475c1f8899f0c1a17dc24583dd210e2d021f8c50907e2327c5c491d70226142c60b815302561b043dd899f098e13345fc51d78a46239c01e8b4096ef131c6158b4096c712e425d8b7707b62d8a8eacc69097212ec1ed8c1a982f12e425d8c5307b6305a7fec01b019131ce7de86a697d7173c01f908497bf12e425d8c72978b027411f474b8d5a1d2a5cbc04d1ff923d604e8ff891cf2fac0018bd7178a12ec47384b717da40945ef841f0a960e9c5cb800309da2e24330865923aa2f4c321863911e9475636e873d07612e5e2d88be291cf239c5cb4ff783d63fda8d9c20109d646ca366c15b0d9a0e4a83fc1070111402e08b85b91945333e8929042999716c42e64bc5978a0f7c5ed4cbf822e0a42659c3e50f7d32860c7907e991b142c026822096e30f945b84c738a1614245f7cbef07b62ffa62bc1ed0d062f961cb90110981118634984610dc12f1625c84bb07ba0f941ea805b16b12e2625c84bb0a1614245e283db17b52e1e1fa903e87e312e425d83f096a3035489b4b41897212ec2858509166b30741ed8c8093570164042499f897212ec61483db1955239e5f5825717a5123e25b84bb204910ce2d88bb71fcd000e64680032016332a001c003191910460838452881f1da434d40039356333c27c8ff30e761e5465f85b117ca000c24785cc8007000c6678cbf0b6213e47f987350eca2f9408984650822176420782c50b8e048c21981e70f9319ec2a7c4c520ce17fa219cb41095227f2207c4b90006054c2f885b109f23fcc39a87650226119424585d9026e1cec3ca873f0d863f345a884ad1fce173c0ed860f0ce2103c2ff815907ea2e1a207c1730f921f0439281bb0f1a1ee404a84330a9e103a472c0510d25104665f8ccf09f23fcc39a87650b62119c0898be4801704dc0f3867522e1000e5f284110016000c8ea873f0d8604ac667848f859631ca218c4d3048110468ea873f0d8632345f2803d133e2cd46598ccb0a96107c39a8fcd082232fc22f8127091e103c1d38b8916a2333c242848718ae2e1c8eb8ca108d60eec0278431001e2394473867b0fc5475e25c84bb07b60f54611804903fe003a8eacccb191a2cd4659841f13560eda8e9c04d0d25473e34e873aa33710847f94c57971205ac65f8c5702260b1409550fda3361cfa20ec4b7097602a42ad841ca0ff18bc2554b89896e41fc31784ab031e12e45f28c8d197e333c01e84f9022616c409386bf0d82) (ReplayFast.packedGroup 6 0x49b40f281df12bd1c8e871872321d519b633d8d6e8cd719ec8338b628aab19b433585550486485405081d6868332040d88340a50707ac94151ef8ec647ba941c0b721454a066eb8dd3083e376a111c053044549fe2b3863e8fa31f448754f359e623ce420f8f348f3f1b0c3cf527d83da13122a7c67b0bb2153a7a2cd4907c23d1293dc5db06160e4a912c053244949e6020808087a307ac3e4406787a2019a0cdc1db0246066a93bc08f0a9a400293ac36313b532fe2d98cbea4e70f7c5f8527182e22ea290ac0a5242949be2108e50961b19ec33e8b0c872719f41c940dd81ba019a936c1ed03c2079c4ac52158aaa090a7d2d215157d3c1628b83d29e030ac478248dd9e7638d415c8f00914f199423c481b90363e9451783151029206e45388dd0626206a935c99503b627c2934c4f523d1499e2a98418a4cb026c04c81d6a4c7004400980eca46b17641dd923508dd49862aa823ea4bf02940eb413d827a1f8a7fec0111ff91f463e8863ea4bb006c1eb5007895e401c85e51e38b8e19ec8f147e382e61f8a92dc55504793ac602280888e27079c8ed87810f8a19ec09a87131d62453a92cc801061a1fda38ac3bb098a1c5486952278622489a2cbc4dd09c2165a32dc1350bb6196a92bc30f145d052e17d82f90296406286ac34f21aa0d42892c187047d0f061e09000a02b19d409190148d73449435c5181862a45142e39180a017080c805525583060a4c1a85253840e082c17c524b8cbe195c321501583b613143c0877f0d92406c80a815aa3c7492c262429985320d427b4cf6923c63d728fac019004a0322366c30f0d99452609e91f48d9b0794091836d0d993ac675891ea9d4f069c0644645861647aa300cea707c23a821e1c1e723b61e043b786c90bb204dc237914902b60f0c017807a8bfb180432285fca4a317642ff524f8cea12f25bbc0bd16ed493607681d6a4971e043bf87c50f4617ec325904497df07845f74ba9975212fa8b0c0bd22c12fbe25f877f017a406c5f75249814208fa3aecf250eba3cb221dc0db027a10ea8f7c3fb21fd1f1e1b983150f8d448e891863e8bbf0c548f7443b8776177c21d5247a2ae122a918c0bd06ee48c232dc65b0bf5476e33d84c4a2e3008400e80ec98870a4c7f7475f829e0bfa0d2c75f18860f8c0d2501da03a429a320c3770b8e19028b5c6570cca41ce193860c9d63476c8b84e87a0e61312702c3230c19345e0f381e3127130ae33d8a988ebf30ac702875f1d612ea680e8ba88e97013c8c9874b00f506960d28d168b3f14ac2cf475f85720b3474346518706177c328916a88771d7c21d437586ea1cca922c1352125490e1499052a4830a4c82981c705fd48fe09a8c80a14f07841b290a6a47b0dac399523b877648e62ec846e8f871e8c3e1523783ce1c4a703c67f097938166158e069887310c70251e78a56479a91ac1b708751c4e389915ea4670ddc4f94e9d87ca0f8c74e52318246068a917c3e51a4148b601f8ff2a457176c18685fea3cf19fc8f384c4a4531a0c8494dcb9e96373c6e3841f1b9535966b68d65084633a2913c36d0e65489628783cca447107c1db5221859a3f9a90fc14f05f9487601f820e9f1f35b47c483e11f1d486e0f584c51f6e03c290ccf991bee10847c44cef8c1614020d6c60b0a8506961068cef1a0a0ad469c41a3834606b40d250158362067a320d0e3202a1902892c7111901130e33a84c28763410c89283b0a42f11e42455215932e0c4c589521380c208ba755c97d14c60c245204e859e9e351c1f28f429c0b3aac70282b91d093ab67518d9b08423ab2908c97102462702907c569161148362b4856b16450d560c58354a417019480c51fb80c247ea8e5c5690ad629fa377c50b191a1bbc2964d1799de345a1c9c393194e17fa6b7c5c7239613126b1cd631ade0f7c6af520980c611d41ec520783ce481a894c1352251481e2ed81350cf613143c086c90e221f1490351db805e476a903cc8102b60ae42fd51ff8a56176c8ff52058ce2171c2fd52038bb604d47f251a38cf6079c2624e8f8022468a746ce8d1d1e342a900c41f0f7d47fe0f3854ea3fb183c3c651fb85da08ba8fcc04f16b53a3e1f08e8e8b3f19e42cf51f7986a1ed28f7c1e523dd47d61dd846e8337056c0d8819aa3e712a406351f187c60f947bd47338982404439951ef8d0642c439950078c32401a8f6c04d16b547ae2ed85fea3d300cc8f45013a0263fa28f4c07b205340a43df5067a0ce13122cfc5db0b3e17fc3e287a8a3cf1e0c3d2859ea3cb1cf46594e9f9bae107c6e94d979b2e3a7c2118d929b2f109420f8d96a3c710846ed51e1813a031261bcc3702593e767c68f9d084237ea8efc3532212061c06451dd80660f948edc04d191a31cc03d51d983e206aa8ebca7b0ade2a6a80bc43f202d47565338367148d472601e85b31f95471e09b9092a373097c64651b78e0a0a428cdca9b06e6298a8a3c5b302220a42890d1c907651a963528c8ca223299c1be89bea20304445a050f3803608fa86ac0a5047d42ee26a84d105ce46dc00e82a28fcb0e8c3f2500b8752402a856c03d23352ff61658bfca10f13cc8dc428189de0a02320c6730c81412e0f190ac8b4f0d9c2d344c386c6130a3a0c2b90e81308608e8c20983b07ac60e502f8072466a554c4ef15513fd61c48ff49fc3)) (q (ReplayFast.packedGroup 6 0x468478d5333884a3c6c2118f17087a4682998c49925c14bd62d58542a15f004400990af07ad331e27985b1198e4a32719c5ab08b50ad615b82c9059a38a2157c2af056a0b1c78942af9c8e0abc719459f861a167a5a0c17106d2068210fc70503fe16cc08886e10d26087c5a04c7f98fe1eaa8dfc5bd0545466605e90748ef716c40899198835f09ac80c40f984ca46fc3bd40f381e606bc07c472d8cf21cac39687c50f4a4bd42ff532f870604d4368532d838e0d423bbc3fd092f13143bb8496827b19ec09e42998c4a0a6293fc67324fd4cae02684ef07ca2d6a879c22b0452136c879532986f24272993d04121314c967ba824f1dd90a1e1b18286a4bf08ec050925ea26344c417149a38cfe40e484c498994460c4c53e4821919e2334014481f9042207c014428f851e495c4d1428f86220c544c44117822e0a3a967c665259e0bf26dacd9b048a36d2991c2571b1d2bc61b9835915e14c8627a84ef09f23e8298fc56b0ade2d2a974c20925d10bee2f282fa9b270a5417b4c8fa21606aa630cd931de63a8c1238de68d2f1a5c1104ba5871a0e1c13d810718c22e9412b8c8ea15307fc026815921514c76285852c922f07940f48916a633050c1c5866f2632432298dc143071617b490f866f26330bfc18e93178692308298ac58108754c4e100808f0d254abe0ff92ae88230f742085311821209fa987d02f21064a32986c5b108cd0d064be89c9024628b2143c307050e176c30883410f8248121a0c70f0e360d0236dc0d30db54c2e1c685930cdd428e0f090a2a613144c1e94ef180823bc2983c18b0c560d42867c1cf08f1189e0c590ce8c47188c31384e688c713e4231530584ca482a981c045018146f604f80c48fcb0f1434a87e4968b12d425984af1689103625a84b10819170e2e186e0a06b097c13f4463876a40d42d884b10966118a778c09f00513bbe25884b30b620edc81a8462881712d4258854b08150f1625a84b307891036048840c96e3403c5de428f8b720a3a35cc50b009a1cd45b88fbd22690436087810d02221ae274ec04300b2020a689c38b0bca19ba2f1c0a9237901960328d128047178c3064017802e008c0624d0f9dde3bc41f18d228c03343c74e8600a60324a403a89689a27147c1eb4d0f9a26343c1ef8d10a5ff136c2698540a5fb16f414e52fb8a2a08ba97cc1dd06fa02d40d04fad83d20dcc7d652f783d20d647d652398d1a0c9c5fc50b383d242cc07b479f8f3e04b2899c137247114ee0f191328a6f14dc29d50738d1241ca29dc53b01950fb61f692e2a5eb193c2d252f3862a425a978c4f90f5616cc5db52ef87a63c14976c51b0cdd3d26268821a9e8b3d147a452eb8a5628b2974c20704e143be87782fe80bf017c1ea52e7a16603d2972c14302d9329e653839095934b9455b837315914b961b5837916014b8e02d8082a1cf0dbc33b90e722894b862ab8414a5130c945fc4be58cf24a2229cc67d03da2f9229ac5390a6a032a8c7cb0321fe1d8c3815021a0424502097c4fd0226463a094c12f000a04a296fc1b308714b7608981111e314b6e5338369148d4b6633f8675162901de017807697fb13cc5fe5087806a421a954c4fd25512c3633c8b0ca47f0c3491f50d38b02434a3d6c0310f59487e2f6921ea417147c90550178aa6405a230c3a908c10ffe28483fe9947080c6515107871a441a96bc5950b1209f24d3c9a720654a4612a8e729cef39d49484d939b2609541278e769b2736bc1248d929ceb363473a529d9d5e4a746fb4d8d84ae09341298d8c9ceb39d46c882491b5939d612a8e74a5ab02941a2811d03194b4e0af81d6a5a31a0c53252cf80b24a9a5cec4fd007e2e72736cd8b049639b2966c9c306ca292a842c4f9007a42142e84a4d82e605c4526510d8cfe443228cc51904554b2e52b8a71061628da964ca5714e20c544b852c7852641b24f1c9e314c54b1652b8c5714d94b0e1288db4a58325cc52c830914714afe53e8a59061628e295ece911b9e091c77252bb94c64a7e62b8a929ceb093c12b8e74a4d749ac94f52b994b2315c53c526b849e09546835125a24a49aa95bc37113914ad65308371138d42de52b837113811ec63d890b6a567337c1f28dc69f2307b40f089be99d307840f3895499cb33941ef8ce89adf0f941f08f908f631ec46b751b1812e46c26cec251048a3672958c1f920a14abe0299000a0b7044c27c905aa55b25cc53e831514b14aae16c82e705ad4aa627a84ef1d5d13de27884f709fa3e22953c51920314a960198fca9a6716c42d98d32a54716cc2e7528d8b62173a5d4c1e117510d6e1ad928ca543295c3998a6ca53f336c1248cd8a53b091c77d4d0999d6342468a4fff809a083e0188fff041d3b4e027804d1da54a6e01e8fcaa53313d482d529589ea3a92935d29513e1276e4ed89e906ca2b724afc95f24d5269e33f89a6a4e3078493852978efa1c04581529586ca2b8a4edc37106b2276a946c17120e9196e186865aa4db19fc94650658cfe079c832526ba4da49aa949cdd904aa3a5a948cddb1dd6091c74c528f86ca2b7a4f1c37106b2278a064c01700460322946c56b20c94a2e11a8b02a51340cc29589a6a50f05cc5ef52858d020e5a703ce07208341042d04deb87c237aa90ac67f20c944961b8835913c1419e836912520a535be34085a292bf) (ReplayFast.packedGroup 6 0x22fc14982d506364d2a979c8970cf6079c1868e8324564d440ad802f09da10ca5efc17d02ee19ec1d083ab075a455c23d88bf11d20c3491f8e83245614a429393510b66328c1f183e508023dda450c3ad114205cc0b889090c4e232a450c83103ce243433d84c50f121cc43c087c50e221b243be82a507562f7c08f880b08d2455c23d88bf11d20c3491f8e83245614a49a885b307c60f942e78f79133e1ed2405c831112e24340f384af0916202c45092f30569202e1c286a301a6036c4054bdf83ce19ec262877f20361e04364889702b62f7c180830d117e0b5414983651195225e1d58137026a225a9a8c67b075617ec5b185db112d4d3e1d5889322ae226a9a6c3ab10ea455c42f52a9875617642ed92a899a31604668534ba5e6201247ec2b51025202e405844b11f94d261d583ad11f7114422d88f781c2111a464c6271191227e2bc857b11f6428c44f48d981aa034c46c4845908a12a447b534780a636f29a2c0b718393f1e1fe8fc6833f077c0b9819e8c7b183c33b863ca6870dfc1c29341856a224283ac0b520e94cfe13b8082a6770734337521d89fa487299cc5e505f140be7e68735205d4cce0c1834c91cb007c00c8fec812b0254472431787060dfc18b532d801e1d5c209502981aa40a445590a31121233e4678882a40319d43f1502981a6036c3ff844b115523ae43a83bb10e5237e21791b085ef0a4c17c82f70cba4cb246dc4f52401236644c90a311d5234e814807c919f21bc2b3888e8447143c11148c18cba190a44bc8bf22ae2412420c88f10a61f74441482187060e144494805a666237c99c82b5112e201446988d9118221040f08027003e009400c84bf0efa1d6c7968820900b2364460884103c2201415a8897089a236c46788d78af649b2460c8d9100a0ad444b88c111a6113446d88cf0af615ac88648c1a666237c15a88d72676230246bc2b5112e4ccc46f84a711ae009c00f802500321d74410533b804a138c11f9104a673128c46b50cfa19e111a402c01f0032009c01288212666237c15a8897100a034c46c81eb097e1e0c35984a9108202dc07a533783d603d2999d3330ade233a999d339119e4cec999924f11b14cce99b88db2666210415a88970efa1d6c79688d3213e4cf60e481c103554cee055933b020e201299dc8d90cea0ad444b80d3227307ac89c84c4a6734ccc42084a511ad4cde46c82b5112e4cd62bd910ca6674cd499b9333089a236a99bc8d903c219d446782b5112e0eb446984c50efa1dfc3ad901b0f463cb487f88d70c4e23045a0842321994cd646c81e10cea233c0c7862f075a201426284ab0efe189c80d8df111814cce46c81e10cea233c0c7862f075a159c819877f0f4643344608dd78c4e12aa433c31311150ad66eb827310cd0abe15a82aea6230bbc117530f83d6485297bc3ab026a04dc480c8bd22ae2402926c1f320a1375e9268dd6a55320f48ab8848a27b02d489e524da14646ae13a84569baf375c46c4df1816e2d026ebcdd711ae37c433a84a311bd37c640290a311a607ac6f89151098937c640280b9119d375e85188d3119e0ff4402802500320eb4062907b0172365c6f882531bad45be0f584bf22a31e0c3599116a1b3095c88b50cd86d218fa851c59521451d861dd87612199428e1d583ad01d6111a84fc3ab075a1624223508d846a4232808c68322de404497b508da22e43645814fd581d63f52813c4f9261d052e2f282f920fa052a7e8c17103c219ec85e87810efa1dfc3e2871b203640240cf82ab0572454278fc5672429306660c8a789d5b07bc8a14d979b2e3ab274cce451d320b347ba4dff9bfe0b241574dff9e3e382c1598dfe9e3f0ac41658e888fa30da43e84f1586ea270260cc9c306ea29fa28dc51b0bda3062781c17106ca02f48514e8783c23a1a76bc1e1204d3aee342860c9d470c3c1828a349d0704d418691529a6349949264cb78626287a27bc4f725523a8c2758ea08f732a641898a2c8c2f1a248d54613807a0eca249c5b3052110d6277850b22410f06497830b1255036627e8cb681af0ff40b987b9017a124c32686130c2e10a40ce842b08be10e421a84f5007a035c06c83c0999f07ac8ed47698286484a3afd08d02511d262f6875e8e8f0f946678cb28dc707dc972405380a6109469884251e32109478f842500a63a0c2d884251d763c6c3a3804f0a120ea401684eb0846109478b848d0bc63b5c100808f0a9a1b8c36e87430d3e117c8c94747884a3aec78d850908463c5c98885b1075213ac3a387490ed2119c00685650db93aee1f980529a630fd46984e8387d63c52620c43d18d1014e21284231e2e014c7818ebb1d062e94620855b0d42309460b842f08823c5403b825f1fa234c4084909f010d3f468dd8fd11919427e0b3909ea6234c448dd4f038846109478b8f03049e01dc76b5311885e1a847414f03884a0994741c24f1dad014e2128f1b00a63aec28a85ab0a7e13fc12a8e828d4f155c24c841a815310f40324053884a108c78b805308824cdc07f845480a7109478d84231e2e4cd421f80531dae178c24c85ab174a31047eb854280ef02a42ad823e80a7109478d85ab084a3c6c715803526663c5499a808f08463c5c21f821d046609c496e8053074a07fc34986a7262234c40d6845b1e0603bc03b5337884a16ac78d5335884a)))) (q (q (q (ReplayFast.packedGroup 6 0x60c88481f3069a194c330829f17f20ba48a181ab004a006407d80c4801b001c0068379004a138c1b982b5047e2014272802706ce0df4452883b030644241a68653053e0c845fc400d801a201400384e509ae006410d8027090a0a9c2a081a506420a7c42d84d70032086c1d58176834b2014272802707561b8c14f81a48a83121447242a789ae137c2a041a590b605de0d2886a801b19dc00384e509ae006410d8027075a05dc31384a5054215fc153830107221cbc36b907111e20034426457f915e434441d4177800e41c448588af120e05dc18885c70c7a1f0c902457d8cea42c41ca4491846a1c8a003c007111d11e62c08714880b07842a7400790fe001c23f8675080a07bc2528875111621e42ec860f090a11e443588750bb207bc2be84910efa12f2248c86b10ea1764257801f00321d6c3b6849110be050c18e857f10e623ac91a90d30af2214c99f88828aff428c22692cf269112463b683ab075a0e0c248457d895e0eac1d68fd310be12f41c187810efa1dbc248c78d229215cc47b887288f321ac33a84af003e00641d583ad01061ff47e9916d10be1df43c483830ec21e3439888730ae63eb42238805039e3f82202c83706fa41ec255802509c60eb4313824123ea39da1ffc2791009001e003887e85531a3c5fc4177875617642ed890082671d8c39283fd25be42e2006c18f075a2ddc46484aa800f0eb4003818f1bae003440580070cea0784262877f2036218c1b482a916810036006880b000e19d40f084c50efa1c6c1d6813302ee0ad444c88ef0c4e43b44624375863606d614982d482ef0dd418a88f28267063c618410f8ed6462a006c80b000e009c00f8025003220bc40f867503c213143bf901b031e0eb400687f71be2375c40c400d83c2003441190a308961134409881d105a15ec2b391e6801b19d40f084c50efe1e8c80d877d0eea1d6c1d68fc71052189c40c83691682433493f8423105a43fc13b8812800f202c33a8027003e009400c8007101a129440f88290c1e003441183fd097a1df43ad87751e5a42e440981b3218220b408782770fed043e33a84bd0efe1d647d8400d905e12bc27284d709c6137c8518813070a003423d844b104a1fdc2ec81eb098a1df43c6857b089220b2006d0a310260e1441784af07560eb42459157097a205c3be87830bb61acc3c68573088e033407087f703d602e407a40079116001c005c6c90f02468a003c1e7101619d415283a107560eb41ff915708f215fc24584a507ba13143c0877d0f8a1dd400385d50bae17643f988ed11fe002c2fe85c50266454c0ad802f001a1aec35f86950dc21cec20083b523223dda006c12d1fce05dc815400b8756455c2ec88ed0c96079c33a84c50efe1e8c2f9856f0c75001e0f38675098a1e043e2876f0756455c1d685ff021e001c00681ff04061fd43f987f1026e002c8999153025a1aec35f86950e7646ec3e983fd1e2e3b3c1738f3e821f19d40f384c50f021f142fd85c50b8217fc3be87750ede0e840da864d0a0a04cc8a9815b005e10148b488ed11fe40ac248810f080240dc0964405805e14140898fe70d761a543b286e108ca15f48dd913282670e840d88137026623b447f902b21721194200917a836b19d40f384c50f021f142ff85fb0efa1dd43b78785095e06d43c8840502ba06e409b85b48f23079c33a84c50efa12bc0ad800b037216d68fe88fe836b45a447f860f205606d43c84405805e17043c0876f0f0a0e841d681131fce1aec35f86950eca1cec98684650fa6183c8998791009e46ec64184050d2515fe0f3867507421fac9548849026e454c0ad802f09160f7426287810efa1dbc3e2875b226645a42da85fb0bfe142402781130b8a3f9c35d86950eca1b8434987b3261a102461a857d087111e60f3880b0cea0c0418a82b5100a20dc26287830f4a214c5fc868f1106233c8bf43ff87fe0c3442f43ff83ce19d425783a1075613143c0877d0f8a0ffc3ba8e8302ba20f43f78131036206e409b8133094a22e445a88bb08f2183c85c902b0ba61e3420085b50bf617fc28284650b8a45ea1ffc1e70cea12bc15283a10e2220c42da83ff026a176c91f922b22be056c2fd8203022213b4285804d005e3f9c35d8fbd0e0a1b842628c4509261df42bf917c87ff19d441885b50ede079c15283a1107a1fbc25284c5116a22ec3bf8759109e044c017812d0d761afc36087650e761eec232913316c649442848aa90b8a331c1ff84268b6b16d42e085fa909f079c33a84c50efa1dd41d583ad02b6002c09881b1117242e423d847907fa22cc33288b700ea111c070880090631c443b781e7054a0eac8b4883102b604d445c847b1c9a39541f088b29063079c33a84af074200bc262877d0f12213c087812d0d761c1444b883102fa05ec24987ef11721a4c23d806f1165124e2ed923f092617ea44bc3a1075a189c252883f0fd620f40bc91d322bd213e3ba802f075a40ac4188627094a20fc954883d22fa17fc91f932f22be098428281110096088409686c10de920c61d588ff117611ec91588e307c60f947bc480b854a0eac418890d03ce19ec44b84c50f021df43c486c90ede1c443e287311142213c42284a51212232c405915708f622fc474830d247e3a0c91592f326a2056c97883e31ef1232e152817d11962f7c482916925e6) (ReplayFast.packedGroup 6 0x21ac4298075046a349469183df0b5634a21c0c01f0032054c04081d521460ad41848873269a1ff443583bb00ea009427183ab048241ec6928d11049235821bfc3e51de907560ea830910be0754187885b06020a4c83d82d2854f120c00341d58602001c15a88050d1a0e7c0fc82a703aa1ff40698852854f001c346839f037e41e41bf41d586020ad440281d5000e1a345fc83ad0c4e20dc41082a7026a21fc1d68627111e480443c42a7854e22f21bfc5e505f90a9e00388bf1176480423e81371171075600388050d1a0ad401284e30c420e7c0de823f06a5069601988d282f311b40d8902a82b717142e09012824305cc1b89198823f3e746f98f85084637a2086c4b519a1035e0f29284804f3674736400d83d6333c05c911a8017048c94340079116002c003847f10e9001e43f800b000e128c31783ab001a455c013881123461df43ad847b0242035c077844d023e056c8d187810f8a1c4433d83ab061a176c903922b247e17ec29483e307ca16cc2e78f790f6a1d948c540d7a3461e043e287110f12079c34383ab22ae19ec257862f034a04d41869237240e45cc0ff804d005e114c91f922b061a0eac8ab84b90742428c84f858901ae208406681d50cde174c99785fb021a16cc27685cf0f6a1c14349817909250696459807510010486003800b10fe0eac0069157004e204423d867b229e04844008453213e22d406680b924350486251914f1176468c3be875b089a04820adc8bb024322dc45a8f2d269e0ad425485df06e220f208fc81d23461df43ad87810f8a19ec40e88b311c204d4186922b229e45cc01787130e96434a06bc3ab075a197432f90ce804f009c1d5800d22ae21fc33d885f102221ac441830d23fd009e23d800d90fe002c00384e509ae138c26f8825001a122c48184a311fe468c3be87890eb61cc447684a91092009c851844b11364d14404402791da240c47c8f2d113638b415a400d90fe138c26f800b09ae139441281e7000e128c47f867b091612a4262884911da1df40b9875b089e112440488f901aa0ff43bb864d0871002e43f867b001a45b43c186b303d6002c00384a30c5e12a408f80d70242211401380b9056a43c441c412183d602d4913837721e20ad4319889c81af07ac45488ad107602e406b90f12681047e33d916d0f121cc461188052022425c185914106020dc416a883f052620f2006c00d0ff901461808b62801b21fc0058007023e003442d80278cf649f43c4873103da0c441cb400d8cf6002c0fa85d9000e128c15a8805004e04842548051115a20ec4528891001a401a028c1210cf61764259815b109620fc41c817d0c320d7c11a83430e3a1e4c2b9858100a2211a0adc67b02b6069478188ee834b0d847e8415b918e0694462402789ca009c271906720a20c8414f411f8cf6128c2548c232496201493e84850f021df43b7875b00a221bc43c80d7108e210c1fe923b077606dc21b40d786e22fba028c3ab075a23da005c0070946009c00f802500320eac1d6857f001620a4406811f0eb61dd441581e100a21dfc80d875902b6492c40f80d711ee208a06bc7e90742035a0adc80d0fee02d43fb84a31052203402887830d66078431990f106e223f208fc77d10fe014633d90bc8017001c00584a310f1002e43f8007026e056c2ec84690c5e19ec0f3805101de122c1ee800b023e05748ed87810ede1f148b491330bf617fc22e804f09da0a9c2e787bb0d560f0a08fc301062a4ac44024051823e15fc0ad8469000e01441ee848a82430e041c2889480a3079c09b84b323b601443c087110efa1fe4090837f0d4603540698847214620e21bfc16f02fa20fc8299243050a48fc41e412186fe0e1415a883880a3079c8ed87810ede45a422f845d0f1219ec09b84b302e601443f1932f06fe0e041c282b5100a22541ba889280a3079c8ed87810ede44cc33d862f0b6a1f9c403805124b20c5440283751e06200a028c05103ce04dc1d091750cd6153c09084ed054e47dc2e745b583ce476c3c0876f226601443c186b30cf618bc46c80d5016e1f842da866b054e153a2dac15901e50a9e2768b750f65047e09b857f02b611a400384a3268620ec08f88ad0ffe22bc245867b20521f8a08fc15b0afe20ec09b81db08d2122c4578b350cf61fb49a180070c5e0e8422588ab054e45d4335854f0242047c25185b109da22b42e791f70fc515fe254800682b7056c0038027003e009400c84a909462034415881f105219ec0d2c37722c1056e00384a9026e0c4c0d2917502b6076c426415b862604dc8ba815b0d8e406c426923111e115069358d08834b048c41b4007800e223a0bbc1eb134500362bd8581116211344554007800e00340d2880502ee28bc40a81e50f8e1cbc3c284c1115d05de003800d034a201440d81770a8220bc8a2872f0f0a130448545418cee15042bf8ca7240915fe27284d709c6137c1d585d90bb620948ab88168a83171c33b91810c96439a153c86710b5069600381a5054e0e3c15a8891004a006445480c50ade09e4458857b221a22ba153c1a509ae0064003821b02ee009415385c7018a23cc13c931f1d310a9e01284e3071e0ad411f8eed1d3609247ba41a589ae0064003821b02ee0094271838f056a08fc73b417789ca009c01284e306e60ad4402823f06f20d9c1be88a51076)) (q (ReplayFast.packedGroup 6 0xf6c40bc2a51fb12056008901887b7204c152800311ce0b1440a83db19320f7c554873f0d5a3e8c1808809095a2e4a40ac81311ce0b1400182a519323e8c5c986b98d721f4a409c81318220b145e1481385820b0c5f64811857242023f5c3e501b112b6017807d095a1faa404cc5d10122fb2407c5f10fe120360a987f090172e4c66a83e102b24a62404c1591725201e403803d00662d62403cbd7005e2dca402c3f30a851ff627e82c10ff9200e28a853e900312e425d83ef26110ade27d82b725451ffe2d88c068ffb48b486e921c8ff70ae497847f98906121419a47f78a56272a3fad183065d1fce7f4803d21f91fc61f9848a8fdf487427e90dd24591fb635c8cb2851f0a3c583899306262ae23f5c04d07b51fa608087e78082302c04147e38036020a3f0c13722e51f7e026804f07b51f660088c0a8f8f16c46444027804e3ad46d082471cdd1f0e33a90de8f673c943ba877d249d0eb61ae873285f71a341d682fa8f230c9c958407f8026006c052807f02ca4b4a3b0c04120051d2e16281590ef51c9627e8bea8e2b02d489d47138af63c7a371c0b524e1169633f85a48d9b406c97c46cb80c6316a363c0b71ff51a8e05a87d88193495414985b9019119de0f7905f0355194674d82b91d01192e2308b788c8b03a4014463d86e241c21e4cb7f079118ee0e6931a826715e4099463383c249b2311c60f0f1a1df457345338cca195c306421b859e42ec10d45318ab2139a263c533098e14c228bc51725d917ee1bc9044800f001c77845df800e188a2ebc007191d1756003910a8a6f001c29b4535800e14d22e9c00722c5163e003858e8b0b001c2c240cb800e032a2dcc0071f69050600381408293001c0a44029800e00a2273c00709cd16d627a87de8aff072c99d44e583c213922bec3210dc507b60f68916828f051c6c945738d064b62071c00704be0b4c071451b8706480a272c6752245135e1bd9014841712cc32842058cfa19120bec313240d032632e82fe802f08240648205002d03260be82d3019208d40838205041239d428d40c9819205f4105820909ae41b410288c30ad6041c28d82450496366a064c88102fa0324105820909ae41b42268279094e21841698359119a23443ae88d482fb05f427243fd87fa463a0bec7fb09ae032492683010afa1a1c253857305a60e140698877046a0d7c258817d10ae4a24240880f10ba078c09a81bb0d461c0c3628b03209621c4224886888db468c23687808afb40d416940c981920b4c11a8572819303242b9c20b0412135c8368860819320d41b28209019221b405e8dac8a37081410492c31cf9135e26b82050412005e73b8107002d1396169825f04f5137e105820706464ce226bc88d041608241be836710c24ccc41a42d390f6214416980df25d215cc13982771102219426f81ed10c20d643d8856b10d90b4e428851b09ae139426f82d310c20d7c42b44d78ff607ac26b906110c9146e26b851b09cb214426f84e510c9146e26b820b040e219444387330bbe0c04185880f20d22172169c20b040a0c9c16944e586b2218226bc85109ae46aa271cdb30492366226fc20b04120d341a781c90cbe4ba226bc0eb0b2a4ba2265c68f073d124e33e90b289030c6c5fc44798cf647aa236c71122ce48fa1a8c351069a117e2ac8bc48757099413e42b589962e22153c51b21910a0628584f10a5d090e2f0852083ab34cc69c85b91ad503de28792ae810b07840ef81dd1291020607580e104f500960a785ed242d007e13c8334803300646a583e31eb500661f083df1aa5001e003848310fe02040038493100a0064193885a8033075443f81e701ee40cc3c187a509260ad4402801908da1664121401983aa054c83d808101ee166401280070be2007c26b84df00320eac22f82a70a7e021469e8d3f1a160a046a2445f88be20140ea887f01ee19fc0408025000e0c9c19192451145117e249887e887713e41da40818102204421d82b510fe079c42980f70af649b4437443b81ee0094340923d06d6079444f92f70f621b342b4856b108910e633f917287ff0f8c79e40f788f2007c21c80191106217c1ff87fd054e020c435800701ee204443f8493100a0cac22f40f7804a04d429d81e30d961acc07b8fb3019a427c43943ff84ee214c227886b0876204409a802510fe48a41ff443b889a21cc2c08007090210ec43a4479800e121c23c4493804a315a23cc007090611e443580070872220c226827710e6217c429931508fa21d223cc46d102110e60038439063e0c8c42d8805004a48f443f446d90d601d43fe44398872220a22fc025075634f469f83df0b56351221cc007086f179434583a0878734fc1ef8d4487770f841f28f46875b06fc1cf43a18b5618321cbc1ed0af907564088081890e001a012c007090e20441d0859903aa21fc0f390330f061e94012830101020ad44028243a56221020eac3a10b320a9c01281d50602001c26b84df0bca0e5c40281e510fe14fc4318ebb0486223a1d0c02506020e5c1d0887e872f0e3c1cb43a183ce0e8416d82a7004a20143418883269a21ac226887308f209dc42943a18742020440243a1804a09e44414397800e20141c0c68d03f20e7a012c2a70049090e1ae906081030c2442f4025804a075427183810486007c00c815301020eac13f88630ffa) (ReplayFast.packedGroup 6 0xf520b2c4ef2241057e0b2815f0ab920d60b2815f03ad20ce026850b17e520c60b0816703ad20be1628e9a905b17dc6ee41058aba031207dc10501f6075a415c0a703ad20a64cf86ba89f7046c0a8403b89f600ec8e8482588b20a7a40dc81b104a37b41238ef6904b092412a8db090470d2c12048218c3e063240fc54b2015206e6ca8ea9049e39e2394cab7158a2a7c5588729158d11de23b911e90330d6483848178382435a409c38b0286075a408c1f501be075a328c2af0ca2380a407c18b208d203618e9054901711fc012480981c609c2403c26500ed0186030805d03ad20067228f631aaa1fc4356873f15523d723f8c04f07c61fc23ffc4ed1f751fc60ac802f00f91f7e1a281d68f9f13e484847c79e221e3e15c91008ef71eac81e843a8ee702940eb47618bca38123afc1f321111c969068b1f0ade2cca365cfa9143628bc1858a1e8007000c36546eb80061d8228bc0030a2d01fe001807e8dcf000c97e4699800634c2337c0031d59199e0018fd682d3000c0b446618006497a32cc003237d18a6001930a8b9b000c98c45bd8006307a2aec00324c912ee00192ee8973000c84d44b78006344a256c0031891123e0018ff488b3000c2de441d8006450a208c003220d09be001826e8813000c3e742df8006415a10cc0030c51083e001866e83af000c0eb41d380061b2c1eb41cd862a315a001c78f0005071628786e0800707142048002838b000c10783010432074c32c84b9038a199c01881cd07ba05b424585f10c1a200440984fb23121f1c2d883e1193d07361078003043203645eb8c9902b2083c001821901b213ec8bc841d009e1732001c1cd16be083c16f841102b217c410c8bfb0aba000c4008bff18220f843ff929a882307345e142df839a2f0c0e68b5f041e0c0410c81d3097207140ac816d091630441ee8bfb20b6301a107c1cd05be2fec0e682df16be12b410c820f0be2182c0018c1107ca1ffc952420f839a0b7c5af820f17361044001880117fe0f845e182190972304460384f9101a422a208cbc3005a12da16fc4ad0432102420882df01b2086425c83dd07ca0f84245800302a6200464f812f17b50b7e01882190be2182c00182df07ca43e2208c20f0d3110261078b5504a22dba107c20f17062e4c2d88b73039a2d7c10c84bb08121044392440996de18e45c6420f839a123c22c80030fbe0b7c10c880711ce12dc0fe84f10f5a083c37286eb0dda1d941d38c9919121f1c08984670dbe102434f44b7843212dc5fd84ef0fa63044603873f0e761ffc08986c30f2a173c650812c8abb08645fd84ef07ca422c603448f891e07345be8c85180a083c001845987e61162107c4fd04321f7c1f2820f01de13f410c84bb05be1eb437387990aba115a2d7c1731d0d11662d58458895b074c0e28b6702da16bc1ee84ac8b5f07345fa8c510432036220ec031172d086e27c8810839b073410d8c55096e08640e6821b18ba16c462884f9083a2d9c25683dd100e10ec39d87950b9e18bc5e581130e7e1b0c2d744ad98ba086432c84b90cce122c62a8bcb0be218342d88c5110024a6c1f08c528437073410c86590cce086c4038661095a1834400875f193233145f68cab0226202a3afc5f104321d7c5eb8be317b616c41f08fca8ebf199c32c860d09fe17c410c875f19121dec2798c928ebf086427c874b193e40341f08bb10ebe066463844ad8cc2086c20e84b909160f743b9800311ce12b44bf86ad0bee1cfc3e98c988ee7107425c87f08cc3201c10d841d039a086425c81591012239c5eb8be3100216c45ed83e1101e3f2a10dc1cd0cb2199c5c98661000618342fb8b93083a12e4245880717060f742d8821a8cc312ec1f991a0883b41640e6c1cd083a239c00186610cb2201c6498c650c8632642758639043212dc255818f086632220e6c41d11ce000c10c86610cb212dc25d803d039a190c3b990250956063c40b812d0d7e1cec3e98b8d083e2df240bc113195e107c6614773883a239c0e688170bea1dca40bc00309de239c01e86590cc2190c7f9873f0d86086425b85ae8beb0b3c10945af903604b220ed00f039b198432c81c5039a12dc0d583db8c8612aa10dc21916e63f2c5c94219843608646088c7d058e2fb210dc21904362fdc1668bd28437086416482cb1785086610c881918960a947ec841d0432086c473803507b6000c6628c3b172632641d481130402023c3ef90a10fa50f6e1528fa284370a947d18661039a10741a9821900060b7c1ed82a5198a2efc61d8b9319320ea402287d30436335439a8c291f7a46cc89a85af05b60a7220ec5f5043207140e6841d0356205c00188e7083a08cc1528b4d177e207c7d18b92903f06643ef80350122331408983a919321f4c39a88330d2517d663e8219902e239c16582191746107615282128433205c47382cb18e216c41d4800309da0b7c10c8c2f04021074370873518ca1f5463c441d8a9a31e210cc81711ce0b2c632881711ce0b2c20e8c6d012200d400184ed054a42b410c8fa316dd086640b80030fbe1cd41ed881f102e239c1658c7102260ea4152869303fe17d417382650431207e40c8c3f05962f221edc3db18ba313c1658bca8df31be41da481d8042090240dc18f0955206640c82b305622fb240ccbd3057231f2409cb9319320f8465543db9026))) (q (q (ReplayFast.packedGroup 6 0x11340838277021203fc2d582790b5216b40858027003e051410a8fbf223a1344269801100260f5c80c841903a60d540a9881325ca1734180865d1186047c175834f11fe23f21aac33710d9051608581091fa6122c05d806522ad02ee2f6814f05fa0b3c3a4401f804e09e42d58109020e113c22680bb003e054c0a28301065e0b3c478818706aa240c0e988c3094623142b788cb11e723cc7ba4903a31a42bc10b48f1889a113c08385ab04f2042c01380bb003e0514180832f059e054c47888c3023e23f447f8901a39a41b484484aa91ff276c25488ca91fb23cc47c8db91ba6086c44048f9884639fa479cf5d1c8a086c78848c595da2cc440c8b009173128c25488b920e22312478c44d089e041c08485ab004e02ec00f81d308fe238a439c257049a23a44398cda91db3d746aa83e51ee123a612b824d1b65238e1e983d510c3134456b463b9b96230a0a2c109020e18ec837814518d2074c46187df02d2373c1268daa8fbf1f7c12b824b1dc91f7e79c824f1dbd18ee96581d320de051463441d3912e0dfc127885e803f02ec013810b04f216ac07f8109020e113c226801f03a50f6e009841883a723a40c391cd11d2061c3e681cd02d2128c465849b0916074c23a81d710c231341268c58830f10548ce841682d33ce46e284251e6102ee013810b0b5a09e42d580ff021209dc083844f089a467c1c48187017642240b4834b03160f6a2b6c89710be095c41f40bba23a1a84152847f20de31a431d8dcb2596225c42f85eb023e02ec05e8423084a15b42b784331efd18ee95f88c303a7217442f825710dd061e22686a104f2041c00f88e8804f042c2d685a904f216ac07f810904ee041c227844d01de061c1c581d3004e204c47180650c761f7c2e648e38212041c077844d089e09dc07f85ab04f216a42d6810b030e074c013803702a6150440d804f09ee318446c88ec804f122c2a084f718c2009403281cd004e138c8f647df8cba12ea0e9c38b03a60c043ef88b50916204c1a584bb11c522d61c5814f0bda075c1a5820e8fbf0e2c11e86610ab222d20e9d2e503a514e64b4896f062225fa0e9c38b03a6122c0a787df1fdd074e1c58661029e122a0c3c2790b560424083844f030e14e40e948ef9cea4a7229ccc6106024b142718a7914fa14e452c48ed976601e2475ca4b14f2206452c41d38212041c0e992bf25963184271c8e524d610941f284e291cb34241f2929c83a74af40e9824f2521074e6c782491b55061e08585ad0b5209e42d580ff021209dc083844f089a074c18081870712233c471c8d92589061e19a88e311ca136c11f818702d1239619a88e311ca0d2c0b448e58602083c96288d908e60f4a471c23d09b61564472820e83a71134227810704ee042407f85ab04f216a42d6810b0d42238c467838911d2074c26d8517047e0d2c00d8fc907a9074e1c483d303a60d2c239857e91d31f34473cdcb0399239611e866109c205142f748e391b24b2c470cdcb14d12366300885f04aa225a0e6c97314f229f40e68a588a2314442f748d586b20dcc4f348d395e22b7c1b38b0891a30dc496d48cf847a08ec26d925c9197232c580836715b92336343864291970dcc1ac8aec9193116416b48c786d60ddc1bc89f6918b2c945528aeb0eba2ca2461caf718ae2c720e8c30d1255070e0e181d102d922fe0528240917b19ec3388b4889fb13e427e92951d6522ee04f844691732bdc57d89e917de2be2097c159025d18961c4820f043218921aac62b06a9008600d8020916f11cc24548b585e2083a459c1e723c522c633d8f028ec31a343b048af80060f62456c061045122ae2f3820e915325cc4e18123144519065378a7314e228844e0864114d9225e44b8ce507ca37aa452ca5714e63c5453648a38bca0c7c75d48a18d0a12da428cfbf042a0044428489d913a244244fc9c30e46292a44ec3091255226e1848a4491330b7c11748979bbe37941f18ce2912b0bbc1074893809e142480046258c4a139a448c1eb218d01f6639807c911f01148f0488d83ce244a43dc4db10f5222e7338e5107ca340a443cde90bee3792441d26f1cbd22066bf8d87083e360a2f5c5eb1c9e34041f08e568bd717ac1f283df19f917ae67d83e31c91179e2f585e709cd21fe12084e10545157606281510ab9155e2ab820e90f713842f7487989a63052010c02102a1135e4a9895109ae249a43bc6050c12083a43acbc509a64032439c3e51b5d21c66f38ceb07ca37da41dcdd91076374a437cd3b1e620f84799447780c611da436d21f091521ae0f781aa90d300e40b24867887a408a432d32116b5218e5db812c90c30dfc4308ba503ad21864318c3303ae2184634486387ca218c245486198662182431cb6510c311d40eb485f9f1e47c46ae83df1ac10dfe687885f06fe349242fc3df07c234a2400c8011e7120fe00c883f1ea921769598dcc90b7212432e8eba81831884424409b8136030242bcd7d1ba637746dc910120c610ea429c1591aa92146268822e909f1474988484d816a27aa416c82d1bb1212e04d8ea6900320047b848498d0a190a423c47d217d211632e86530c1920e6422883913d121161b9837113f5210e0d481a703ad2106888837106e6273241fcf6107ca353206cc2cd01b120f679d82cd1c6920ee1f28ce090730df4580483788ea) (ReplayFast.packedGroup 6 0x51656a81452645172e08382828993174426485ca8a7b13fc29e496b803e24440f58449098a25cc4ba80b922a10c16182897f060e25aa182c31306092d6611a8a4e86073a8c1814b55a0e225ba5a6c09d0e6309a493046aba08240ca0bbc5131f8100c60188281009a142c3cb879d1f7a1aac110817700f509f61c3827c872b1cc41ca4b498af64852574cae914e12c963468b249667144c29f4b3181be4922594cd0b1a76094c6a34b258d160a0a41ec83d1d152c8e08d82a0963f0e040638b178d1a2fe256acdc51d16095479c4ab5a396475a1c6cab506ba2b5213ec38d04f709f413d4b0984a237da583d2931ee12c068ad8a9495ef2bdc1ec4af989060cda3bbcf190f1e393230cc6190eed18ee73a863a84fb007c13e46519bfe194208bcf07022e3d6257bd03b0a2d097605e825c953f071c54f471383ce1c4a4b4ca2f14360c344b44af18542165c2de489f807a423a08dc11b113d2bae4c489728987130c4bd430392d60c0c4b744c38986255247ec2cb024623f2574ca21062625c2261c96912da130c4c048819102220e4418423084a392a121c227048510562a984149197287c62b8a2a823b047408d88cb05392b7e51792eb144118a65348a7b0a5629f22abc55308350c161828a428aa7154c2ab426f8c5247ec13745398a722b7c571c31524ad2b7e65b8a64913312dc44c4ac186fa0dc45604aa5954a298a56ec64d21d122ae1c588aa95af4c1c2f1436d86da299a558c34517820a8a2e9c5e50ba528ee4be8ab114c50c264ba8a3b0612296a564c35d149d2b1e4b6835d13012b162bd90648fef1fdc4e44ab793922a6c54984e514a12ac618a8a98954b14ac5324a9f837e06aa351c3710d4502561d280948baf005c2eb48f186d623c23bdc03d0ef522f633c88bc90230e34408480d8286203217dc32305f523fe2df88fe85bf087416f4a77874e4cb2535c02f21511a5e0ff8696821b0e140864a3386e241d209ec3830279174e92985d2858f0b1c1648e3a944b004c7ed407f814201fa3f1c0130fc5226e44d8a78943b2984515830f12f527de3498b7893cf288c52c831114f9278695688ce93bb136c4ebc01b2031273e5308a95062a25ea4d1c67b162d14c6298820e933f29e43998a58913f04740eb489b913e29fa1c9c68b0c190c2e5238a330616294a1b6c89b13010d5e1c98357157a0d84571435786ae0db455a439393e20d5c4f0428795862c845748b23050e2b620efc1df24f60e4c2ec8a3c893b127425549938a6a23324a8c95119ce254e20f8cea92a310942108d669257128425549278cea407c92747718cea1dc2272c36909c9218611588610451105e05384168c4b1894151491780c24062437c86f0c723d12489c5e50c19243633e83909217087411582df84620b7a484c7492416455a10cc4db09c217bc10c4907918e27441b989d6920b0d944e8490186b20dc44ee48ff8692047415148f186b20dc44e748e585ae422415148e392f629841848a3e86b7298454a8a4f138e19f41ad48d592e629f453c917714ed23465118a1d144a281c3ae8a288bd317a429048cf98322962465c38903ad23167ad8f731e1e472472148b99aae352c67c91c91a5d22d673d82531cf609247744245848a345240ac9cb13760c2c4df4245848a34aa3a5cedf1d16092479c42ff85fa0bfc167833689b3004400d84d9042d00fe01f84348e531ca4683824d1a191ca612482531a4118ee73b8db50496094473e45b5809e16d22f6c2151f7e134440a45b99b5609346e24511805e1d2a122c2451aa9138e11a8a4a829305242dc8510891f3b941228f38889f156411e444d91a223544ec836713ed0f5e1268dae869f34841278ce086973d0c6e3824f1dc109e65678c57157103de1d280f684ef1564107414b84a2373a0a2c25304aa371200fc107003d009e52b907114d9007e0a582770b56007c0a285e50d16113c226810901fe09e42d4810b096e009c1a582151f7e1344008860d07ae0c040e992c4804f1a2c25b834b004e39dc56486210c3e1ca41af836b15b9009e34584b7069615042f2838b1cea4a741f1881b00ca009c0e3931705fd0d2e18f88448297052c083834a8297051400f868b04ee44748cf829302950d2e22682330b56007c0a2868b089e09e413b810901fe16a408584b70ab208f411f8347116a006c1ea814b11b20d3a0a5c31f029505160838279091e0d2c10a8fbf089a113c00984d30832051400f87f509c5123e0a2834b003e113c22685ed06020c9c16786051186123c13b810b12020a942f8863b119623142b78f5d1c8a3dd48e48f10906f23e474f463b917212a44ed448f803e1a2c13b85a90216467c8449005091e12aa2f6c1450696007c227844d04f217b4243863a9033295c5368819149118ee83b88c30c76061c2518169239a232a2f6c6a109c718ec2439076828b16ac1a58109089a113c00f868b04ee03fc2d4810b028a074c23e88e2828b05142b6434f9442295c5368a6b141a0dac810434b889e11341a5827704f2295c536834f20e20914125824d1b350d3e52b8a6d14d6283494b84c086970d2c08485ab04f20d3a25dca9706ab41c4533434f98c223942718d8d14f241c452c434b803e1a2c227844d04ee042407f85ab0b52042c46c8145919e0e24013834b097621dc0114027800620dc0eb401f889e)) (q (ReplayFast.packedGroup 6 0x14e62d5808909b3007c299868b108a031c60684d92212196416a44d9911e0b621d6c3470c590e361bf824d10bd0c0e742825710b9076679b8f311a760f941c640238b56022400f885b247214cc3458303069621141cf81c1037a076413a83ad05b2008c1a984730a722b1c4298a7288e72e5c4e180b51265008e30685e1004608cc03b84d907b2111c23988ab12ba12fc3be8701160626dc1be8a1888e720fc5e18ac6875b022400f8b9a8697120c0444303811216ac345860d0bc22114011801f073e06f491c8275054a17c4241830305b2467c06385b8860709d400f835300ee0c0c26c8eb107b2172c6e587df15aa3fcc39d87370f2a1e641a58e851e8a21bc264434b803e16644e08931016a1ae2181cb73028909de42989cc848b1ca4122414d913a24ba033c14d00cd074604c88ba81d324e4497893f075a24b2033c0e900cd05f68ca8277182902260be834b011221b43e6417d8d1e0d2c044848b243e2fe413a84730606007c2d581d100ee05f20e8c539172e074229cc83b10e621c20bec17d04ea1a3c5fc89b088e70d2c044848b243e2dda1ffcf4107fe34f21a5c4730b560c0c1a5853904f6097c23985ab0606217400f8bc104ae07346e586e3094a178a29cc4730b560c0c29c834b90ba0d2c470824f1e9e0f946a348e19dc60f9468f453984ea0c0c2d6807717f22822239c089258a0c0c2dc82750606022403b88e0860716a4044817d003e2dcc13d888f16fd028e051841a82fb02240be848b243e0b6418141d192e6074453e417d828a02242d5848b243e123c2d485ad091609f400f8b2916e64b1429c8473041e156460a834705a205f449c807512f514e65d98e8c82fb14e462b8a6512de287c0be8a34931f28bc5158929001a281a4c5c9cb061a26ea4c4c853139a25ae1b28a5492bb27141be8a8492a72d9c51842f99e6e3cc427782f8922b2a5c62b8a66847308e4533836b1461243e5ac8a129157271c1be8a968e97262c3a588ab13291d2e189830f161d1b8e05c80bd124a41c449146b99b9a2fc46e442ff919a128c970423d9ba6051e773824f1eb9022635c823d028e16a42248089003e09ec3e6896b04e218ec0e481c1039e06ac17f86e30cba233422646b9828e02242dc423d847a051c2d684490112007c13a8bf90b7218ec35c8b97171a1d2c25181868e9722040ac8ce712a6338a371c34f17191ae625591cd0d722e5c4de46b98e960d3c05c80bd121d08f60a38089047a4ab42dc423d8b5a112400f839f17f206f42dc823d20924b341a7895d131e245437189a0847b16e44ce8b8913120dd4966834e828f16b422480890d4208f435c8bc9095208cc00f8a6b1b9614e44e782d9041a051c5bc80b903d612fc3bf87830dfe1acc12d90d90ade2a12535cdcb12d71f3417b85388d731124350808917920fac5ba85ab0b5a08f400f87cd0a72273c15282f71102047c53588cd0ab2090404586b913ca19ec2fb8d6502b225aa535c44d028d062653584ab1bae062411d4bc996ea11242d6823d25592dd604484490b5a08f435088e6847b1a8413a839f17f206f45358617047a15644664a6b9bae113c4954a0984ea05144d8d19f0c2e375a4d2c2b30596389a3a5c74b16ea214c1a7498b945e2af418a898a91570c444d846b9900222ac20f8f671d8a1ae46a748ab9eb238f46a58ec30752044c53548918cba14821c6cf371a763cc475e8033086902262d6808885f33cdc69d86ef1d7908e61bc8373143d022606480890471051e4e7907116f2291c44884ba81130aa413d87cd0a72162c0a382d901120be21b1c88f05f3011440442398b5611ec064827d003e005c154827b0b16112460689a523c21a84133888f0022073479a82d90352069c28081d702a208e4254836306d6315c1c64239847222ac2f3834705f126f6429874a856b0ecc15a8164934b303413880e3008a123a1b1ca1f148e0d8c53341d1861a074451c8a3f001a28224cec95d134a24544d0913d1339214e1be836713790d3e5df8853177e05641a74bc58ade18444934b6786fa26e23a5ca1914aa24fc542908d152d123e2478b670e952b1e6e98dd91b421ae46704169958e01140b44ac79e6a46f40b44969897e3edc99b911701a62842182cac712dd0c0e182896885170c0c1454bc3926202d44e0462d8ab218b248bc2df122d2f066e78f431e9e3b045c98d46977f38746be824f1c89132e0fb84ca976f11dc2234bb390be094c41f4ba9803e114a013d0b7004d0ff65098a7915020ff45464a4d816a29345d443c1878224f25d8c513115d2e8e07490c4973748e40634b97817a02e448f4b93991a477437a80b923c92e364bf897b122225544ba8ccf016a45425bec59516f92dde5bb897097132dd453e8b83861a28e2064c01f018d022680684d3008a007c00b809d0112090415480c90f9912465368a0d149229cc24889c096e7007c5b94b7f88a62df6075827096f3244449e8315125d2dde51b830d14e12dce3478bf9018d27761328b7304f60dd411e89dd04752dd64bd891112aa260489e897496e709948794b6f841e145c2f74b67849a094c7394ad589de13d47a747df806600f467b45cb9b8e3cc412b8f428b731f7c2dc8dce891f123c748414b963e172a0a2c14515aa052c7484b65a41e2c125afc11b05452d6e1a2818c8ba30a0c13d80ff04e1) (ReplayFast.packedGroup 6 0xa4c2c2852109ce102413d853104e22024066804701560734074891521ca298433a913884570fcc08b83eb08f6112418d868f070e140400b82d70b5209d41cc88c904560f6c1ad80c70fb213ec118435b905e0d6a1edc6431122032a1adc63b0d42062208bc47b04fa16a408b8045181a223c1ad827b0ff22024176888c86b71f64606831b0732157208bc5ad059e0fcc1fa8449054a0c041ee83db0ff20b6c1ad864309520bfc31092b907fa045c1b88365148d0d6e1ed87f905b60b3c1f983f508920a9418083dd06b612940c3818f2572045e08f8881022e4c8444f877b119e044c2b78f2886b70f6c3fc82db059e120c22482a507ba0d6c3508dd7089a27841fec6e307fa22021adc7f905b60a941ee835b089a2efc23983fd90ae00f46e943db8b5216b413e848308f6112418d827507320f6c24185810c2e12a425183fd138624cc9668a4d14f10ff623983fd11aa22c448f4581863611ec5a284830eee1d7c25281ab02de1ecc51c897314ea29fc5078a7d126629e41c181350bb6345c06a85810cea22747f247b387fa23744968937126a1ecc49f48dd817223521fec90f07f923560f589688eef0d6c3bb834a87b7061c24c820f11aa17bc27084d507b5235626884db07b70f6c10b435b86b612aa3bbcdd7131211cc94045318b0a0fac2d685210a61045e44088bb25ba00bc09686bb0d821c143dd8777022e1e3c5fe8f1c919f4c843e787350e761c143ca878f251a4d1c79448c78072335a45ec24d1a4522ee6ae8d590846338a446c0c70352041242ec1eb11192096463885c87130e2441248b1927224f4458892c81db026407648b386ee0de44e648ad87460e947bb48a58b164a9a44ec6110c1e2bba18ac315145d174e18988b2800f3a3c0034593814a2ac2121c5930485164618f85d2879f16441e746d58b5606b210fc2b9043d07760ee86d48c4712c431143c9874a0f220adc3a302b5226e21e89028e631cc417c48738f2a1322438c98b12a921be4168dc490db0ddc478835f13b121765608906907b2a5451f830d12f520be8a688e485f30be4107468187d63f52163c8f1120a2aba090c68102410b0e05c892085770b0c15d82c7105e380a163c2bf057a382a161c83d058e3a4c1658e0085770b0415d82c31c8d0aae15588dc862b274418a8956909b046c14d45199f5e3f5428c45558aaa111a1d8c4ef0761208e8e6841a87130e2414d4007802e300400348218656150a40ec64d2429135e26b891a902b19e42d14773a206115a394c2e905d60d242bf81d686f7274c1bd927513f50dee1bd836115d9146690582290a3201742234645917a19d433f8b4a81cb03943224715915223522f4c11b0cb10f3e1e785e88dcf15ec2bc8a1083b3305c0ec42b78f2a0ada1a4c1d706922c8a36dd159153506b61f981ac8d732a5c5648a6084573254115462d8c421b9a115c22b115a23fc16f46278eb210b21c2c3850db5165e2cb88c88bc306643fb411d823a0a7a29ccb7d1f5e3f52288c421084a3e6226cc14320a908c60d481a70d31087610e8231045608a445682df0036007441044539ac635bc7be83e31f150f0e9178ee88777029441142f98ab20d1c40e8658804729a42b78a72801b00342438022801b003425482f8871b263c5114331871a20fa17cc2f9004619dc00642f98776008c00681ef20aa4b9409f82f906621b2a17cc023001a415409f83bb0b56166417c8331803e09ec2d4836305b10c2e20f8dee801b0f0c1dd800d0046007c466865d0c424324185400d8b5600340b480c910ba007c1dd83dd08a610f47a583308783240494789ea86b74734350862686170f041ad8f91097e1dfc80d830b214e2052198c33118ae1362271c25f0ddd0f061e080b51029130e6f7841f1bc90f0e1dd800d078603242d58023003e130c4208b971075130e95f89e720d20a4c4754331929e02d44fe400d801a0cc4013400d803e09d4198893114da29c4534800d141910de21b8b1106fa27c221bc37306e228021ffc1eb0e290f0e1dd827b0b1603242d58023119e205c2428dcb04e2229461281688777132c01142ad84f616a413842ab85560b141568e288557391c1558f1286ff15bc2e740cb8196190a1b7d0cb14b90d3e050877286631214011428b8bee13b4288427794fa2e0c4b9416987fe0eec1e1408990be0dfc12486008047022421b80890b56008c0b4836f0d160a2c1098845066209d41cf8bf9223a06f41a984c3069e254c1bb827686df008c0b485ab051609d4044836f0c760cc403b868b05162fe40c4436f963e0a2a0b4c5ab011205a4345891283b311040eb41698b56022419884e303b2008c00f81690a72007c1b780888a73022413a8b1f0a71138e04485ab066216ac01180890b32178417c436f922a232c271836f0cea28d44b7892f2252120c96242f984f608e412f8f311a763cdc1f282f88bc32c7c0a24539a23a16e20ecc02303b24ae2271ca6106de2a5a0ecc5ab01120764198c84511990766044868b17f216642d581d912a60de453f40238b56022434589130b560224198802289b321344a3436d94e629b45e28a488697283c271889a804714e42d580890046216c26c834b25820db42d5801f20ee05342b780b910e114e62d580890046216c48a85ab00460d2c29c85e1258a15bc74245e18b561664461830303b1))))) (q (q (q (ReplayFast.packedGroup 6 0x277c1ac89ec850f0d941b88ae08013007c077857322e6424c143800910ca4b72143c02f025a1af4354807b08ee01340278287113e3b32256c877116d0eb622c83ad041d11de769807a887f114421e8dd686170c2c96243d5861620621e9c2cb110107660ec8a208787145c1ec438d961a2a6433f8a9486f7254445d41f5888e029e05381f50afd0c661ea83d300223d22185c52115490c0e3fb89c085e33e346b883e11f250b4e285881e854313f4752429da34a3f8a143d32109d613cc7c5423184ae34320fac49f0835072e2a08c6107ca23ba0a3c8ed1076093c1e18146814b029408d834510fd05fe136889481fb02941a291c31645014e0848107003e1214243854301fa19dc243848501fa12940fa847f003e058c029831d21120c9443581cb030212a434882f1003e1144254869102fe2bdc008830281bb0ae47b9405381ba121c24280fd094a11fc7df82150022004c26884d309aa0f64254841b02fe0c84139875f053a44740e98a2100a60a1a0bfc01f04f63f5422840dd81fa07d411892e5060215f44068143090a011c23f827b04be037c40882d30cde06040bf85d5044a03742f0824109c20a84371423181fa19dc07e804703ea175c00d80fd02c603fc337830b04e608c2185c01f090a114407e816301fe19bc2438047094a11fc181c01f04fa09ec96b84ad0616146418182f08617007400f880901ba0904270855916de0c0e254869085f3195446041dfa642077c7c584f31f11077e27584ed1f1907661bb89c0827f07845a440fd820e076409f81cf01fa41ba09fc10903ea121c242847f03b2007c09f8273073e41442a1865303be3f8482f845105f224ac03b843d06a60c2c24842f985f2007c2a18801107e1c920efc1f503b204fc1cf86570ca6007c24384850a864144139847f08a241bc82f82f9088e077c03b835306620dea17ccc411255077e00f8543107e190209fc1f50f66204c243848508fe07640a9801f03be41bc0e1827b027e1a44181847718d2110c2f082f905a90c0e00f8543060620e4185c89704ae217a181c01f0a8603bc1c6413f803e121c242854303b241bc09f82a508fe054c31784a305aa114418c843f0606178c5be9049235e1da2181c3030616220221fc01f0a8603bc2e9843d071b10fc41f92cb07190c662a18629257e1cca185c11f063217dc2da82570616221a18cc4c90f761ef4360871902520dc418c43039b960c0c46141df83ea1ecc4098487090a11fc00f86cb03bd1ece0ec905e8eef2adc703890f1df5130e2618a688e673d047a88f4d1c6e044c3f944c3941a270453783fd14d9076608481d8893722cc4a944178936105a202c40509861cb628884231f011c56690932b1dcd0b262e9811f0592365a34ccabd06e227522f0d0bf04e22df478245d3906e3da22e6c8971bca36146fc821b1b7d14c627c91ce887f20fc21f41d98a6207622dacdf71f3e3e247d090271f310e362a1838d258a225c2f085ea880b3f0c2888df683b3058c242847f080a07d40a9801f0b6a0c841398821042a3efc88e84d109a61354008801507b20a7c0ec83310e4a23cc1bd91cd095507661c381d88b6b10147df801108fe121410a84d107b21fd41c584d303ea058c2438301003e076434c443f9bb23dc47ad8d531ec210942da41d9803e492c0ec8450880b14c400f848503ea058c13e85d3090a007c22881c903ea09f4243847f06021734190839b080a194408d884d0712185c21f8dd6880b2b7c5178a2b1372101451345cd890a007c22881c903ea09f424383010fea09ec96b86e3023626ac1758b7d0b9a157425186908dc719444654699904a0e322e9c82708a10b1e43682c68b2709f40eb458189e213b42758eb28abb02945ad438da5420e3454a8a6115262434295872c871b3e44399838c8a63121418e8325090e11fc180801f03bf077c01392b51f22315c1c6ca5d14ca2a942a741df804e0e340ef8b0d25a10e3601381df1f221ccc552838d14c9077e54a89c714c22a4c29581de8a43315c58044e784ae366223cd15d133e12ec399856714c509762b7825c87fb15ec31943d783ae046c2c941d981c2076422341ed83da21721c6c4c50a9e1e0451e87c508f10d460f683d703c62522178c1811f4e21ec2ab4231847618ea074c23101d2121457c4231846247cc34782310946185c241848508f60e1c22480e90b520e6413a82ff119a0ccc30d84a911a20bc417485bd22e20d22178c30107ba1c54029c881023e23f40294231890612143478387089203a42d4839904ea0ccc11880c70fb2303425282f103060d44174869885e3084c2de865111a108c6074848509060ccc13a83990b521a3c1c3844904621d7c255900505d64c1a118c48509060f7417884ab031e06ac610841711a2014c53f897314fa29e41bc85d280a7220408f82cb057208c40298f1085e31214241833308f612941c686a12662126c10782f103ae498c7df863a871b0c041c687151102047c1fe8b8c889b004c7df44099ebe3c1c15c8e3c87fb048c4e583db8b8e27321ebc1ed10ba26521b9c35906e629520c6c49b03190d6e0f1838481d3121407442319b721dec6e94117822e092c12b8edb0ef63bca08bc1170ef608ae1eb8de6822f36a41268dc081d308ac3fc838b07e6045c28083eb07ea120c180801705ae4aac14b829505d6) (q (ReplayFast.packedGroup 6 0x1f143b78789095e216442a846f077e0c5c2538a2902f602e47dc842901ea01cc04a4317831e054c0e181290d761d9418b8fe308cd0c5e5188a2300a624a40f584bf0f021dbc2ec846f077a0efc33d81c30226063c0a981290d7e1cec35e87170d761dfc3ac87c50f1212bc42c885508ba05ec23385c50dc210042b0842682f70ebc55486930bfe033c0bd83170da106e625f87810ede1df43ba817908ba183c3a681b1037211ac24b862307ce100428286e08387014c494848708fe28ac5178a270cf6333c2ec87810ede1f140e1830102d617fc29185eb0772432c50d83211195070e5118053125228ac2438a2f199e1e043b7847f144e176433d81c300d23ee20e1c1ef07ba415497281c320be04c423783b90bd6150c23c800c8b6f117423f8a2688cf063c0a981290d76044c5118053125207ac51884670b6e175a233c76508ce183c2ebc56f0ee117262528a288b6b00841a74597899609fa149c29310b5163e7f482c510e61cea173c42524d10b0616782e710a104be160812e8ae3150c835800c8abb0b143f9406587d6019224ecf13093a3a241298f2e8a77057c7f84537831e4132292c3eb015114860218fec89d313fc599405b80b6445225ec8610019128612f8c44893b3c4c24e8dc304ae3cba1f7c4ff0a260fbc8e2449d820e01147898f2f049a478476e415f82be289223cc06125f50ece1d987bf118d114601e80391b1110fe4d28f011c7510163b9845a87fb291c62b8a4e87af03d499b83508527005c14943d587ea12e21d6c07512650e360e78bb6823b1ca408e436f807a13e421942d38212010c97140e9803e03a209bc67505a61f0a038c67503ce13143c0876f22661f143648b350bb204dc8e3854f0fc22d8c336807109da2fc4089879e86db228429a8760860716cc088886285a706dc89b4137826e14ea151cb2d18ae2bf214bc2970cfe30aa14bca930cf22a5214aca5912e60c3c51142938a6e2122143cd771b0e09246b9421d89e61c1c38487050f42133c3da8571041314942e4418b9f6e03ca071c2090282090411f80e30cdd06264a680b513f106065d4845082a316ac40241478572451a09fc26513ba4472031c47500c5045e0b58b868107005400e808281bf29b44b88a7108da28da065c36f146902ee5b2856f0a41019e030884e8013032c25480cb020e019c18d827b23b206140c08a9f267a07c4844818f054a0c04029801f0d22051c167811713ba411c05d848b07d60f7402980df25721ae4182837b110205540044117803e1a4416d830121de0bbc2ab813f07ba045c4698188827f007c55a813f02a1051e00b82d725560a5c175814704e214042c7414784d20eb2033c0cb020e4cf40f89089054a014c19a8273073613f40a382cf10c212a48ec818f003e019c1ee844b2046062c08bc5d3023e045c440418b94fe292c50785a714f5019e8ec81f1031e014c00f8451156a122c23480670bae00ac0a886290316219c0e981d786da29241b38a728317047c44085d5022616c44148fe682a337dc7b8824b1df5051e99e81f1153e4224029801f05ae051c2f4844b0886229c24541478b2e20ba09fc01f07a9037e2e992b88197032c18d827b019604fc06f810702a20b3c14a82e9028e18ea0c4cbbf047a00f499083b310ae1cd43828189049e1f1c7ba41899daa1e3c776415185ae04fc92580cb020e037c029831b12be18bc1528301003e0e3495c810b02a20f74225818904e21a842e982f9256a128c9208c5714be0a1c52389bf02e618620c4c31b05da0eac0eb92c7082e174c440811f256a0a1c4f181170af218ca0a8d2b900a6007c962856d0616226c2e9848b0b6a1d241d588e8828f042c0eb84a30ab9032e09f924b054a014c19a81f904e61a2430b821d0946190c08380ff0bd2113c16b80cb07ba112c0c3801f01de051c2e98881023e159c08b836514a20ff4505414794964b34507823502a1032e00f84510c86113c00b8053098615b40a3848b11364b341e7837b019613a4202830307ca0d9405e8de11b46378c6dd82d31bcd04fe180818b059e0a4c18d8273020e0a8c22583dd003e2ad409f8ab507ae22ac0c48187260e214c55b8a1907fa27320c4c881023e06246eb811710a625aa1ebcddb1c8a3dd47888f5d017a1dea09fc01f14f2270c507813f14f50a8e00f84c30ada226c15183030c521b6c1be85d28547007c15185d3115610fc0c48645097a1dda151ca7914f6472c7034293860209ec08380ff0216097c149801f108211e47b88d551bb63b245c98f5c852709ec00f869100a60cd4176817f093a075a0c5c01f05ae0a4c0fc831b04e60f5c22580ff0736046c2cb82a309564734315818b00ee12821ebc29304e60c6c0fc82d700a6007c22880e1020e17f446c81cb07ae11d4245429385ae005c029801f066a1a44955829705260ba4175827b01fe042c0eb85010b1e17441078559117d17f6534872514e6270405e90f48acf293c5408a130eba2a3225ec4bd0f021f1435486390ace17f454c46a9948a47ac54e46419aae3d7c1f28f728c5b193c3e445d59bea3e1c2108f968aff1a14925862d109115ce05e81231af904865678ad3157a27540908ad082a33ad438a8ee880c7018c0a845218ad62c5228bc1e711ad13f654f8661153e107223bc2e901fa075a1accddf1eee108c7bd4287850e) (ReplayFast.packedGroup 6 0x235c4e480bd097e1dfc80d8759214e294430b8ab51bee33ac1f2842c87f3014c00f8967136e28540f380bd0ad612fc6758df70efe0f9431343ed803e0fb42a1435f853603fc083827303f2014c00f838715260fe41af83ed08010d7e1c3805303f209cc08380ff0536007c54983f90ad6284c213842324721d7c5158a4f046a0d7c7754423820e0a6c00f8a930ad604242114427870e014c0fc8273020e03fc14d801f15260fe4346856b02120d443af8423938e02f467583e51bcd0d4603b8661089e496c1a8820e88030a6c00f8a930ad6041c1398df7080201dc2888f8888030a6c00f8a93020e0e1c02981f904e603fc1fc834f11dd0fe6509857b0ad625ec97a8a950a56167c6fb8a3f017a122c0a789c7083a293c33082351df50fb636a8380869f041c084827307020c9c1f6911d1fb2074a14dc27314d20d3c00f8a7b239629e4507857b00a625cc0f389a70c521e442918107021207e414d905107da15b214dc27303f2014c00f8a79141e25cc53d857b03ce0d3c8e589a720a218a4193829b14450d3e029801f14f2283c4b98ac514f50a6e1808273020e07e4029801f070e18ec1fc865f24b649842c690d5069e29e44b98a7b053604c4454843887f309cc03b88f7073603fc0fc838708860fb4057865087db07e41cd80ff070e110c05782732416014c7df8215002213441ec874908fa0cca14dc1f9211245341cd8273003e0e1c57885bd088607e48a6908905360c8c029844b248d0dfe1bf841f07ce094c7ad43e98ade4a321f3c37f083e3a841ebc37f083e108c6f283d71eb6223c7e743d7883e108c0838de486ff0dfc3968dee871b16a422d437f820e031c1bf8f9a80af0fd402b437f9f023d9c0c78e5d007a13d4165863908663e521a4c2cd09e616c47f187650f6a0dfa033c66900cd09761be825c835f198c1a4405d80ba06ba1a8c665071907b60f68350875f0e9c45642b589d60ad21a4c5bf06910d8e1b38bc4855b078405e901d206508fe1a7823e852b0a5495688a32581081e11a83650a8906960d2867b0cfa2bea0d2cb2f0d062bfa0a8c1eb21b60f5a000ce531cd60004212841f1b123984735836f040d05061f580a9887a0602000c2ad1c1602a4000813f1c2d00060a882ad1c16394c73580011a0a038c73484ff075e05041f0836282a3394c73580011a0a038c734804d09ea47a407783af055a382c0a0900f02a20a0c7ec8d8924722f0a054c2ad1c1600046828e531cd638940548e1701c639a480783f881c7013401984f519660f942858735086a47a40d287471f7a16740f1865b0de102a61d782ad1c1600046828e5302820f2c7348cb307ca1cd434a8fcd0152396c027850901c502a61d780a900ca237c73043cb89fe200a1d7c2ad1c1600046828e531cd613d41ee83f307d61efc7348e5b0e6a1424027869501c70f2c7358e5309ea1efc39f86ad006605943a3807b034a167407781e30d6e0c043f68e171cd6394c27a855f027e38941278d89008a0ebc071400187ea10046c481030082000470583e71cd2394c86192e31cb60f7c1f443639666396a0a0c4291c4a0fb46c484591c1639ac72981411a0a00cc00f8599201e0114734842707ca059421a85091c2e396c1b1920a88b339ac21482491c4910a673582071ca6050468285ab1cd20f9473584f50066166409f8e170dde10d412f842510ea36221f6c24f1cd505061f681411cb50fb600f84011b1201041f644019cd6000412a8e0a828300047058e5307ce39a4278859907be10a49394007813e005c020800700ae05044214363803e30342c58401055a0d8c7054207840e382a200c26508023892228c3f50fcd10a63ce873d22c900061fa8e5300020f9c73480431cd604241418fa325c6021c72d8c2307be1c92000c0431cd6007c7298001084f109420f8d8901c746f473040019cd60f9c73484eb0b32038c1ee8e530802389409f8e170a16059498e84510f2e21d47de825f00011006735824d1c8d0fe61278d8881c7010c00f92e31cb61f8c041808707ce39a47358e5307be151c7f884d31b122f0c071824f1c490fa610682bb17390f9e2d5914b0212121c1fc43bf87ea3a721d7ce3b006632cc3f687351c2e3f3409f8e250402304c04b91b1085e019472d8509009e1184732436f813e0c5e0228ff8855b39ac103c2531c8d070e02791a92325015e93c8c0900aa015c421405fa17e2df402f85e083731b5441f41b189a240620bdc981148a0c3454e4179855a0a0a0bac615051a05d209dc03d025a40f47f94129982a22fc0d5411d84ce09ea028c051144103d6029833681e313e42e740af88b2047204ac09504aa094c6d040959d9209446d24029840e046c179882b005101ce11784dd16bd01465158051095228c2028c05100a624a40f584bf0efa1dd43c0876f090e28bc23f8a270bb205e42e4405180a2121c517405183861724089818f02a604a435d876500a216dc23240519446014c49481c30b92216442a8073027606c40db867b0226063c0a981290d821eec35d81eb097e1e0c359877d0eea1e043e28051075e1a4c057840301e242e41f2836f0bf1014623581310bb219ec25f87810f8a1d341f383e90a5201a40dc928d00a24152039c5d90cf6070c089818f02a604a435f873b0d7a1c5c35d8a2300a624a40f584bf0f061acc3bf87590f02))) (q (q (ReplayFast.packedGroup 6 0x95c69b43b389e613e47ae4391833200d408885b3067640c4096435b89f204442d99184839f355c6a5877b1a5d0456298843a800b000400282cf1c6216cc08a8329170e340c36a85f1054a394444592a481f7212c07d888c822b0e44022821709a200145f386d5022e00248de8e5f1ca20e8c1d980ab0002399c27682cf1c6216cc1018be91c8a0a94446888f018e031409881cf23f6388c0bc93330116385419d8551064a142c651878b12da045437d835b046d0ece0028be70daa045c00480011cce340c4458e5109da24c41f591f91cb10e460028d8700021b5473384ed022e340c1678e5111160e441db89dd1c2a142c1f683b310d21cd42cc8fbd237209fa1f6c1c511050ede0028e23049639121c8c1170daa00145f3800886bf21e480641d789e6173c84187d4838b178c983904683470dbc72041858ab62b5c60a41658212430a0afc3a5038901fe281853e800b001403f86d51c8501fe0028001059e38a42d98203179e0614152807f19f2151c269815f034630520afc0051c7a35f43ea8005054a00040c282cf1c52080c2d9813f1c22142c71e83a309e61cd439d86e10f2a158c078407f827e38442858e3d09e600cc1f2829b01de223c6be80b902ca15a421a4005830a000427982cf054a095c31c827d027e00147098d7f1c5621d4807900d0b66097c72784d3182a068c67d8c8d0d3a1bca002c185027e09f412b800109e60b3c00285b31af2383c43a900f201a097c71784d3182a068c67a8c8d07ca1bd4377873d0ad632ca002c185027e09f4000863904ae13cc16782a5000a35e47078875201e40340ff825f1c5e134c60a81a319ea0f9410486ee800b000431c84f3054a01fc00281018b9e420c3e9400580020a940c2863909e60014807900d09a6305419c85cf0f6a1c1465f8e62800b095c6c28fc50026095c0c2813f1aea000431c82a5000a143c1f78d8080ff095c0c2807f020232ec8078cd6820309f46808d850202057c80681a3086101fe0c2813f04fa000431c8257054a075c66b8d750a160014084807e800b080c1d184f30b9e1ed43dd86e10a0e1cf42b28005076d075e0c2813f04fa000431c84f3054a403404e84d30482068c678850b03ae152c1b78cfe83af080c1d1835e834721d413381011d62060c41a81a90dd505961f28033041205920c2c1f90156000427982cf054a0c04807900d030a13440eb8201049a15345e88bcd1c7a38a45e783a30b660fb467c87d30e6a1cec370850b0a12384471f91fb00ba3ebc421831b0f2a14142d984f30b9e461c31a86310be61e34367872703460e444df43ed979e0d8a0ebc1f9178e075c6798363820214ea1afc4cf0f2a03c20ebc001059e38642d982031c3a18e470f81f9201a1344807818509e60a940eb825f0412041c1af4209874613cc2b5855f19661cd439d86e10f2a08221afc3e5178e1bbc70691fb00ba210c06341d79c3e00cc0fc900f030a0f941d18001059e38642d9820309e6075c285829b01de09fc2cc8435263a1594895429b809a00cc1f288330ad647a20fccbbf049a095c6bb41d79c1a09ec18d8860830b390c1268e2082df340c69b8d710ef63572099d33d09f9036e06d801f00a607e4139810703ae112c099816f03ce06145418a1506be0a5c262877d0e021d6c5818f2d046608d454791cd14a10616373926c82df25f44b389750cfe1b9c2b586330b4625543d390890e020a6a099c0db00a6075c4b981e7003e29ec1398a0f089629d41b18401160608d430b8a4a81b7036c0838053145625ec53c8133138e0ddc2b9413383ae29e4083844b04e607e43af81ab030a159a06dc01f02662a4c099827301b60dd418d92b114262a5c2d38a4e81b70fb409985f103ae112c083827300a6007c4bd80db256245743738a81142629e441e88151b9647bc3d740db860204cc1f681d7089609cc3738a81142629e451f80db0ad604d440a87a90f5e1e9c38887630e0232047968263050a2a3411a9307149d04ce1f6842323461e0c3d2827303ae112c09992b1063605bc2f88109070e1b9c2d285230011108e13981d708960fb409992b1063605bc0298427206625d421187af0ec625cc4b38ce91e5a129c4bc44278f061e944ba84238af220542b5897286c71c0c3c2903282df014c00f897d06c6079c8d1877d0f121c040b74363803e2a0a0b7c053003e25f450a80db160608cc11a8a41095e11b499782cf14a205bc1a6413387da075c2258273003e04cc0f384230802109c2148aab15460d8c5564429a3461df43808b03046a2942213cb37168e0d8c5794401956a1002211d1a30efa1d6c38081e7156a10045418a1514f62c0c7968233239a2a3a200c6e7242904ce0eb844b04e6014c00f897312fa259c4ba89810dce1f7478f87af19d204cc252897887f308cc8e643ed80a60fb41af897e87db075c2418273003e29f454c8a950a2e285a1afc48303ad08c666c82311a290d3e41f8453059617aa14dd28b12d9075e0c08273069e007c1af829b020e130c3af81d686bf0d3c139801f0952130a1a7c34f07da0d4600f84a915690d3e1f683f906be0a6c083827303f2007c1c38401141628541b18e07143214ac3448a1706a20d3c31d440186be4cd41f683f906be0a6c00f8a5106c612a454d43f9820e1d7a1f6c35f0536041c084827300a6007c1f683f919d2) (ReplayFast.packedGroup 6 0x10bc0c041a1805e012c2318c6e822b16cc017854d02de045402585611dde31ba0b7cdd3070e3b9a07dc54d1dcd012e27985b3005e04543e7929b0c6a18c439a804b0e6d03c6078854d02de03ec8078dd281f713cc078854d02de056c2d98005012600bc0888203174a374c7ad804506de3d5c1d38097030a3b0c10e86df0a0647ec07d4185874e025c896416f89e6056c2d980050126044410182a507461eac3bd813b0d761b041ee83e507c21b843dd8503230e17c4887837f02823d82078c4f302b616cc0028093005e0444152830102de1dec84a813b07c20e0c20f80f1185a31ac6128c6682df0014049802f02b60444152812d0d761c140a383391ba60d7c77340f189e616cc017811104060e8c3fd87ab0ef6425409d86350c621aec35f86c107ca158438284cf0f76051c2ee9187223217fc28687c10e1e1c6c8984093800a056c0888117059e0a94180816f01e2355c5b68b690766352c0498233011a33840c283871a9e063c148408d807a0e8c2d98111084a075c3ea87f3027618d431887350e76076c0c887050f2a1e3c0a39187026a43ac2ed871f0e421c7438881bb0f260b8c0468549043d024e08b80f11a9605bc6ab8005054a056c2d983a307662da45b6811104060c04690854d01263fa43f9813b0e6a1cec0ed87050dc21e543c781470b9e04d419f833d0c6a073c12781a0839f177436986cf0e221e3428682e2812705bc07881171a4215340498d4b1aae00140ad83b3059e109420f8ce11a9e01146a890a51aae352c1d185b316d6080c0c781a9034e073c3d586bb0eca1b848c5850308d20ef44578d4c83ab007c2a1800881e3045c002815b02de07540784291883e04ea078c38b054a16cc2798639117a00f43fd824d052203c40c78cdb0f76011439e9223214a349a0eac16f000a056c0888117054a07546af84f507da33b40cc834287db045c5c7816f01260b3c1af900d111e0e1c80784d109a6007c8978b310e4a210c904845283ab05bc0ad82a50b6613cc31c81d50f6a173a0eac16f02b6045c0028705028e0ce41af81d504ae338a0eac63906ca1fea0b7c15b022e00146b88d551aba05bc69581d50f561aec35f87050eca1cec0a38fe906720d7c1bd85e3091a3f8c6b4416f822e35c40028d5d02b616cc6aa82a50676051c38587050d821ed43d5837d01e1024e0ad8117000a0f740498d711aaa05bc695833b028e1c2c39e87cf1ab905be08b80931aaa0f7400282cf02de07560c78199070e33aa049c11703aa355c279815b0b662db41ee8005059e0a941808d4b039e22e43e7821b076e1cd439f873b0e6e076c31a87650d861e5404985231fbe462c6a843b7807a04521c5c24d1a590e1e022907e8687109409d4291806a066418141d587ba0d0c08b82cf03aa00140ad8111054a077c14886391abe00f41da889f0e6a0da48db4291822e0b3c0ea800502b6044415283871abe00f41da889f0e6a1c141b28290870f045c16781d502b60014152824d0b9e1d043dd83390e7a1f3c6ad8d23210e0d7c6714343822e0b3c0ea83dd000a0a941c3863906850e1e002815b0222045c1528d5f09ea227c0cc900f19d90d0e27985cf0f761cf43e78d5b210e403c6714171830203a422b415b8daa0b3c08b8005054a056c7958d371e3a127427687d30e6a1d9439f86c30e761e54794802f02264c347f3928d091a32820adc2cf093a056c31c8117000a0a940b88d35188e0d0c2f88009070e095c6df4387911e093476c43439e36421426483e10f763c8c39e814107ae3fa20b8c2cf02b6045c0b883b7020e223c1268d1c82e300140178171059e12740ad863909e600141528f19210e10cc29b8dba82e30014167849d02b618e415283e5210a17c40b8811704c3014c004838707160cd20b8c15b059e1274002802f054a0f9427983b50e6e1e6431c8101099a1cd434a85b10a5a166422d845707d610bc8dd8f2082b70b3c24e8117000a0c047888f0f1a5e30f478383e502e209842f8800902b6142c2848eb91e123ebc1f5831b2541056e2e08f0707ca00bc78884f3076a1cd41d191b31daa223c0e2813f0ba63c2c75c854b03fe056a130c2a507ca00bc27983b50e761e546658f0c82e3045c1678d2f093a3c442798f0f054a04042d88f0c812716cc0788631230e19c4382878f0bb6086c09a877b03b6051c0b8835b0746012c6a9826102ba0d0c36284292365012e3bd821b03b61c140a381710f1e16cc0888203007a0e8c13083430a9a1b8402583ed0a0a146a025c04b01261a4a130c5db070604d40888203007a0e8c38f87210e3a1c443e281bb0f262d3c9158c350a0a166c2a482610b0510e60b8863f0db21f443eb9313009606ea21ac3eb1ea910c60278c3688471c140a342dd9fd21cec3ca87350e0a04442d9878f028e461c3f980f10ce2076c8f58feb168108f61f28434843b0444101870d001e1e3c02782db1f5e3d520c9cf5d0a9602441d38f5f059e3c1c2d980050222080c05582a5043a051c19c823d027e467c2118ec2824b0ce41af40bf87ca227a035c6c30d5e0494007806b017d01ee01e81990326065c6fc8ced177a32cc1f287350e7e3ef4356824d1b6e04fc6d3804d188a1bc416e838500f510a6282917c884f02b4035800e88470134285825f0d2d0a76089829c880316cc84a43eda65e1f2c91543b799ba)) (q (ReplayFast.packedGroup 6 0x1bc382878f028e0b6c19d81251dee3ebc75b406f805e1aec39a812b00de1f3a05fc3a30222080c349869b0d761ed4384835a81630e8c02783e113ed025e002806502b601ec05881470e0a077c0048093054a025a058c00902b60ce419d835f1de5025e2d9802f02221aec3da812d06fa173a03dc15b00ca16cc0048005012600bc0888203022e0a940ef807b012e06640588f89072204b477986bb0d2a02fc7bd83a5009e14248dd8c370dc210bc20386a11f0502fe002800903320194049802f02b6044410182a5072210040968ef305b61afc6128faf1f063b441d38091009a1a6a058c0970332044444f813b0722217c1f28511184a3bea04bc5b3005e04446fb8de707ca227c1da808f032e1cd431b86d90845023e1f283b680f7002403281df02b6001404982a50c7216cc01783030b9e1ed43828365028d0196032808f1f1a00140048dfb0332024c0ad8111054a1b5403d408f80ca14dc002809302b604441528f8d201e01ee7d081df017d0196032836f059e01940e2800900d7093412b8db680cb1b540328009000a024c017815b0222080c0358045111e4034268827d018a3034446808b0132058c8fd81790636018c1d7824d004211a477e81c31df101ae36a81df00120014049802f023e01ac6fc8de91966093439a8db71f7a04fc6d3804d053608f46228c1d14f101ae12b800880cb041c0358065001200140ad8117011e025c03d8141023d025e002815b012600240328111011e0a940ef8257017e37e2047c2571bd101ae08b806504c20c9c229801f0602120c461856b0545019600f81ac809713fc0bb40098012045c36a86411eea3d7c27a800502b60444152804b084a107c6ee8f6b008a027c08380c3031e227a025c0090daa3dcc7af83a3000a024c017815b0222080c65987350096377402280651eca013c349808b1ff1019600486d5022e19041f58a68809700247af80930daa3dcc6598735022e19041d18005005e056c0888203059e0c04025804d009e3b2c7b28faf07d60c6c461404ba6261a4c7768091038a3daa004c117001206e400483dd054a00140ad809300960ecc04b80f10b6600bc088820307de3d6c0a081811eae10bc1d3854b0122469c8968757043a3b0a004c2a5000a056c049804b0766025c07880651eb60fbc152800502b6024c02583b3012e03c47aa800900ca3d6c27f85b3005e0444167860b038a3b9c2a6808f01ee3b0c1f9906a80130a94002815b0126012c1d9809701e20024017811104063d5c1d3809100d610c47aa406b854a00140ad809300960ecc04b80f100ca0fbc7ad406580120a94002815b0126012c1d9809701e216cc0888203059e0ecc01782a5016223e47ab83a70a960244896806b1d861d5c36f91a70a1210bc0328f5481630ecc01780b102823d52058c3a5009e14240e292771dcd0026152800502b6024c02583b3012e03c42d9802f0222080c167800911f202c436a8f5b02823d541d2804f0a121a7c36e81c501f50026152800502b6024c02583b3012e03c4004810f1eb5002600483b302b616cc15285cf0f6a1a54152800502b6024c02583b3012e03c40178111021a3d5c0a08f55074a013c8dd9313085e1a84773410d854a00140ad809300960ecc04b80f1005e064a004c0090c5e0a94002815b0126012c1d9809701e2063c01784ab091a0a747ac4009812e18bc1528005022e056c049804b076603c40c78ba5005e0444101810d0f6a461c2f8810f1eb600242558171091a3d6421783a91fba1dac3b384270e86252c8dd8434821f0fcc534410d854a056c1d982cf021a461c3db8799021e231430583f31641043e002815b0e0a1e3c16d8695012e18c431a82a50126012c1d980f10b66080c18087ff1d863ebc7aa83a523261424370854904150436002815b0e0a1e3c16d8fcd1f7a0a94049804b0766025c07881550c6218d40c8819518c616cc01781110406176c0878f5b022a3d547d78ec3191a04348d381411ead045634a83a52376142461a86e10a92146a087c00502b61c143c785db054a024c02583b3012e03c4318863518be318c2d982030602148c1f787db22323d542a4815e81e316cc0178111084a1f540eb87f302761cd439d86350e0a1e543c78147230e06841d183e500de48ac989913e812f012c049815b022e00141528f5d01e21dec47683e1012d03c60558f5d074631d463b83b30b660444101818f032a03c405885d3021e05043178f6307c20eda087c02f028212ac7b18f6f091a013c2078fe281e30e8c2d9802f02223fa43f987350e7605543828795028e461c2e786710871012e0258c7518ee056c2d98005012600bc0888117054a3d741d983a301e23dc447681010fa61dec10d929b0ce21cd40ab81550e0a10e40a340f18096403c6ed409787de3d8a025c2a5000a056c04b809307de403c5d08dd31baa0f84025409781e2063c279815b0b66024c00282a5021e0f740d08dd302de15347ad8005012600bc0ad811104060dbc1f58f57075e3d5404b8892821f03c40c784f302b600140498117054a0c0408a810f03420f9416e814107ad043e1528005022e056c04980f1031e04546e9816f0a9a3d6c279815b0b660014049802f0222080c1b78f57074e025c0c28ec3217e08747ac8469021d045627985b3040620fc08a81a11eb63d5402785090792) (ReplayFast.packedGroup 6 0x21140cb40f78d4606cc519405784f6090c196404f815e1942025c3f5000d01262d68156805b01245ea8c91005a12c46438fe30eca1ed45fe8c6280930124027805701ee027c0a086a700962d5c1f08bd88097405c02583dd005a12c412483df07c22e145c58b8102223f8c77783490ece2d743a184ff050241ac5b04249828200b42588ca5193a3f8c3b287b517fa319a07bc04900ae012c027802d0962092407b8b7b17ba0f946588cad1dde0d248078c0281ef012c07b424980ae013c1ee818117160f841f28ca5199211142899209020707148264057809e0f743f4404f896612bc027810307ea015c23f8b26809f00b4257804b08c6092464e83eb02822c74027841f19810926016804b08c62f843e787350d2a09f45c0404b806600f45ab40078206001c22081808093012c5d38b9500962ee401e802d01ee2eb42588141175601245da83f3175e3f8c77784630ece0d241f0874317322d4c14081091d3a2e7a07bc2610e9e488a025c02d0c9212cc25780f709e6092401c84251dde3fcc02587350d2a32b40a08b39193a455c23e847f00920a0456d8b3f0fb62682148c1091d390a0625a84b3244903de64880f7194a00b427c804b028232d207bc0f70502332414883e1171604247194291807200b42318cc0850300e4024802c81ef03dc124cc9104ae318a07bc3dd005a00e42318cc105021cd434a80f707d6327207bc3dd078a09f465e83f71701013e2318cac80971084817840c80930f7c3f2402d99a600b40248cb90492303c1b78bbd184a093c61c40498092325c27a841f04c21d4439c8613000101260168249181e0f740258ccd00922e441f28c9680930f74016824905a6303a016cca9005a012466683df192d01261248c0f16e232a4016804917220f8464b4049995200b41ee8249181e12d4259804302123fb464b8e9d0092309c28783cd0d2a03da016c249181e00b45c882910d2a1cd464b804f177a0a6e01c82808523010c25a84b3078e0f140248ccd07ee3fb2027c02d172212d42598001009e1cd434a83c7078a01243c38ccc809f00f427a83b4805b092460784b50966013c1e387450ea200b45de8c9704c20dbc65c402d896a12cc02783c70d2a1cd40168c97050313d48cb427d896a12cc02783e1078d098620f840a8493094c63d423f80820b6418f820e847b10740dd41e387ce48620aec1e925cd038e7ea80e280f7248c03d8940825b01d40f187810f061b24359815d036e04b20ccc1570c3e0662110c5692429087e04a8d8a843b0a1c12782551bf9086e1bb8123007d015e13e805683ab09f40ea420f84fa2d7a039c27d00e5082e13e85b4805309f4014400784fa001a099c27d0265082613e857e840709f41e141f984fa11da057c27d015d029613e80a481fb09f407e41db84fa12b20bfc27d02fd075e13e888c839f09f439841c584fa210a082c27d0209070e13e8916837709f459141b984fa2ec20d6c27d0aad046e13e811a834709f42a9419984fa10520cbc27d1131065613e88c8832709f4418419184fa21da030c27d00c1000e13e8002830b09f4330417784fa19620b7c27d0971057e13e882682b709f47e4415784fa083a0aac1731835051e13a920a82770a14020412d83c64382095c125093a0b2c7158cf507ca38ba092c2b10566000208ac5b10b6636f479384211e31044613e8666821b2f94295862c81e309f4029816707a9038e5dd855480830b5c00282d4807f38f401f8cf901e2038c1df804081c700fc67c8041197600fc67c8041008603c472180e307ba0f7c9718e3e81c73844721850b01c600fc67c8117000238d42fb83b081c70104722841f084a0432020c03f19f203c47228e0304aa35f402091e101c5043e7e680f78e6a1f52071c2491c3901fe02092e2807f01a401f8e0300fe0f741f083e51c7e390c1f780e3001a03da071c5ab079501fe01f8e031c8a13d403f813f1c3a07e4100900f0126084c72180011c6a0a942fb80e30e6e1e64263852f0ad2133410440e39c8a00fc701807f027e07e446d81a280ff384403f810f01c6390a087c03f1c0600cc72284f5053608f405c841f021b068c6be40e39c2201fc01f8e0300d2002400683f314dd01fe026803f1c06391427a80f10b3215ac3df87351f7a038c71a87ed1c8613fc13f825f04420fcc03f40e3809a03c40048e43094209fa01fc10d1c86043c65987370f320f945ce8e450492387401980f1007e3844132827f0b320ad426385c7000100fe65987370f321cd41f281fd09ea0e8c01f850b01c60a042af85c2821f39141248e1d021a390c1f284f5083e15ac720880700ee138c708410d81e203ee2d583f308b503c600f8e3d021233e407880f7020e35f472280ef177e04fc708804d05cd03de1ee83e507c2390c2748e3e81e3041c6be8e4504aa380a061c27d06c502fe5e1805312b602f44cc40b184f6036c13f406b80d63bfc1258dfa812f09f411f4093800a084a03dc361128901be277912680cb00147d140099fb2001636a815b00ca00240028093005e0a9403d806f09e618e429b8302811f007c029897c80df01ec022806502b600140ef809700de022c04781470e161b0463f408f80f6056c03285b30012024c00282a506720cec1af8efb07ca023c1b4877a80df01940028009012600bc0ad811104060a9405880bf009a)))) (q (q (q (ReplayFast.packedGroup 6 0x556029801f132e27cc0918abe827312a44e1801f02722b3c2518acd02aa2ae413a8aa1159e12a44e184a3159a081c55981550c2e2ae209cc2c303ba0922053c0a70555000600085f71ada05647334001800205646b840cb9f4617b400640b3862600c2036c32500a602cc49780b303de01b484480ab03060c741948325060200c4530867b199e080c0318781019a1dbc3e2815b146a47ac1f180ca816701b418e83290602014c62b8939006207bc62b9089015628fc0f48c9b0e561c4433e8041050a32040db815c80db0c04029828900da315c49c406d851209bc18e8325060207a464d872b0f8a1c443b78c570cfa01b415682050a4e0ff443e813901660f8c865847f150d02ce2ed81e919361cbc35a872b0e22124c3bc80f3036e033c059869705c50ab662b8a3e851309bc18e832506020a2451a8053125e176c530867b22da0f443c083e30ede11fc0654289864a2984137832500a624bc03180b914b109be194803082730a2409c8c8083af049415c803e81bb037478782cb0939037615880dc836306c4002800d13ba148c062885b05c200c42fb806a83630ab4002800d04ea21841ba80c50a46051c154868f13ba0b9c14092470b520b840d88449042e0044009901909b6075a0d8c0c5000a0034156868f04ea148c14082e110c22774154814706ea0b9c92385a909a606c400d844903af10640eb826f19d5075e06281d7023e0d2a170c523105a00c2156c0c5000a09ec006858b13ba070c0eb8ceb19c209be1268cda83af17dc291800d0b3200c43458845096e3ebc44b84c70f3a1cf43e98de71b5e09346e941c380d63772064c7f1209e2fc2062c01f008a031404c80c90fb247841098005055240340bc84d1045e010417981d6834713fc004857080cf019c0e140f181e22e1a053c2bd087d02860d180a6811b028404640a58392029207ec1c901f907d60e481f483b719940ed41c384de070a13fc4df06d902960de80a481fb06f407e427380a6116a107c20f0081098e0298334849302d44a141dd817a0b0a018c031152904c656e87b0806300c40988a9d1396077454c801f127a08d61ff90e303661b343bf41dd82622a740188221139504c60988031139618f430b8a648263294c0988a990062272c1568a7c826b05cc94141318262128c5484131803e24f401889cb0c7a299405a8173026207740698342826300c44e58173003e24f431e8a65016a07841bb8365145e294c611837512fe290c09a8249068500c60188a6509520e5c54e403181b600c454e8a7d046a2a642b58885127a129c0f580b9152248548198ff7264e19342bb85750efa1dfc3c187750eb21acc216842b266e0f9482184ef0066100c0d980d10f2e118424a403194fa08d454c8889110a19d42b7826306f20d9c5178a5306ea290c0188325000a0c044bf81e7026a3c7c573864f0c9a15dc2ba857b0f021e0c3b88a170e221e9413982e10b42160449e85b3060646d2018c26306ce294c1bc8a2f06ea290c0c18a7d0ade19d411a8a9903e60e7c3298fab22120a14018805304e625fc3898a16806308cc54c893d04fe02e47dc9099264e4c3c13387810efe193c2c987110dfe1d64098825b085a0b941f2803084c708d454c80db213a24f211ac01f127a29f40f58275142e02e406990f10d621acc380878315ce2a74262864704c608cc11a910514a50d0e13a8a16867f4c04510422186fa07842b482210c9a3b5a036c06d01a242ca19ecd5504c3093c690423184c208c412a82511aa90c467d28ae3131a0c444d9430f92c60c3c4fa433985da164a051c58b0b0e16244eb92668043305c0d680a30042164a0d0c2b903410c0e096916c83b328840ec9211007d0b9e029859685bf2c1c16f8b091d5d0b7e12984e685bb042482e42c38586270a15fcf91010a27c215ec2bf057a0002143ca69075a25ca123c6070c06055a10ec21d050e38241238e22809f0a9402782ba806b00d40178ce085b70dcc8ea409b820e026a04ece3905ba35ec16d8e0105be027470d824d1c690b7e16e83171af50b5e16b8c8c85bb095c71a42db84a638d216bc25f01610b56341867513450b4e42d80171325087e10f8e7104ae39ba167c53502210ad642284b685470ee47ea41d183a2058c0e285a90b5a07440b184850302007c0f78105008a3034075848504f60c9419083890ca201420e8c1ef0b5a16a4242847f03020ad440b800d217e0a8c0e884470d4e0b7a15ac01f08a10a8e3b4816c8317007c3f340638316333a02bc2a304260ad400f806319de181430584510d16005c241848702e20e340c881d1059e09d47ea805702ad0b3e1098c0d04f6117c3b083890ca2022451042b5803e11443ec800d114a16ac00f87d90d16090c228800c8567111c7ea8ba2854716ac151868b003e14cc2418487010e1f64121800c8547120c345801f064e018c0c0838d03a209ec7ea8605032212640d6429d844a1642140c60d108a179448542038cf644e203fc4a90191018e00f87d90b56120c0c0844508fa42fc00f807f0d16080c1ec84db018e3034031828102f20d1c60a4281801a0c0402082130dc5018e243876100c6071213ec0170b0a1892130cceb19b2094c670415782ae177c0d6411b821603fc08d423b92c625641888956811b099c11d402d805a0232124c02d07090186030822e8487) (ReplayFast.packedGroup 6 0x35c53680bd00c5035e59780bb003e01a452b893109821e0c35980f3017b02e453440bb94ae4b249658143060241544e081a5003e03dc49840a98b56070a029c0b922dd009e40e87708017009c0058c57017612a4013800b00a602f44b9801f167a035c39786d701522b3c1b580bb1386048c0cf84a31675009e00580bb01b602a402984a9004e039c07f40bd817602f408381730946178c2dc40bd820e02f406d80a901ea120c0c080bb0946002c00f84a901de048407080db015203d405d868502164b5c0c8804f0ba6113435340ef86d61a6205ecc570015009e00580bb01b602a402984a90e9641c41b881848017036c530805301b625bc08380db001602a408889d1003e2afc0f38109157215ac31980bd0af2046c6f38ceb15760f942258026801702ec254800a817f095c05f400b81de02ec06d80a90016039e0808848801702ec25181e7001640cc3be871b01de02ec06d8849007e188409189ef13b2120c80489c3030227a40eb856b01cd002e0f380db003e04145858111246627cc005901b0efe12fa082c4a3017503be05d80db0152014c00f80ef06222c4c8d187810efe1b2480d81051616129c91989f3033602f4582410581b6007c0778b13161a02ec25480db0152007c91989f302aa16ba077c1e720661dfc80d80bb01b602a40298105039a036c0548053066e03ba082c4a9051e48c40c240efa0661e0c3d2810901de15ac46b8d471e8616848ee810702e6068c40385b881ff41c450e40e782120bc4083843d023d00ce01983b481530414054810901ce0752054c1070152041400282a106020f7424181d106364ae41528109003e03bc6cb837b1ffe18ec1d58094815303fc05480e700a6041492381d081cf039c05d40ff8176041417c924b0896120c35084170332074434480bb2496007c07f810b06721742098c5f70061041605d80e700a6057495884a30302041c082843d0bc6491c3e685b8820b007c05d92b101ce0574029848b0082060408380b10216128c402811112be492c47d847502be4b5429c8c4302620c2c0828f3682bb041c22582d90176128c0c3805301ce4ac44738131803e02ec07388050212014c14a8a3b0ad6047c2ea81c311020a2c1bd411b8ad61aaa05dc01f00e202ec08880db086e014c4af801f22ba29840988a968177036c0ae811100a6007c4af81b504420df4871811b0efe18f457286ff01762c148aa825d07f22c2a0dac397137d057608880db10820d5208dc4e521c61dfc80d90a7049e1c8a05dc01f017504461a8811102ba079c08384a903e2422408d415d8222041c25481f12112036c00f807105b629840da8a968237036c00f807105b6485425d864d124d044608884a9020e07c484480db00a60c1406d805316a90446029897a81cf039c42d924b02221884085847d09061e4400f811b0ba2411c0ae81b911f5046e241801f07960b62073d24b03220c7c020811b01cd0776106823083a3036c13141c386fe48620dac1e5026100b615c802c8347367c76084251d7d06760ce8804824b1024092849d059638aa0cec60b070203ea0c2c31504760c4c1874173820e372a0a8c0d502a104f618d820e822b0e640fd410d8732164a082c9e3224a276c08689e482030b1c3108824818f220408f85d30596232a05bc1c921ed025e0b180c7064a02dc7df8321065609d434781f70c7611fc04b40c7816e07dc0298163020902de2428053218602da035c06b038502fe76d824b1b8102de02980b703a2031a05bc0bf06420cac19280b7042a11fc268848500220f6413a80150d1e085426a84d10bde068c10a84d5053e134c88e805303a60e340b881f510d60d3424840bf86420c9400a80b7042a135414f848508fe004426883d90656068c0ef8275223a004c347805302a618bc92584a90c86128c3538171088e03340e980bf0b9a040456c8b1b13862c8458c813d16390406440811f0ba60dec08a82cb020208aa05bc275064207dc23f868f0656058c31d8097830a086404b404988b60e34024406b80d64c92047c399015d01c6549808f127602dc54d8235016e2a4c0388a63233641c2038c08f1276067454980b7153619d40da897d060629bc0b9803108f601c4544419d83ba023c0ce820302e600c405b8a9b152624ec1868a4106ea29441b3803f02b2018a101c08f127602e453d419d939205cc0188a93016e2a6c33a808f127628b410181f3033a0c04189830712fa2904972806900c645b4055877f0ebe12943d18af50bf5067605b8a9b145a05cc01885c7152619d4047893b03d608144be830314de19ac0ce420582e600c405b8a9b145a171c047893b152607ac23f866b1511080e05b8a9b145a0de4549907114c502de05b8173890605ca05bc0b703bb25f40dac48502e502de047845b016e067623d8a88816f02dc3dc8a9302a60a5c3f084a9068105ce047845a816f0a9404780310c5e02dc22d808f12762a4c66787810ede07ac1ee847b151219ac59a854f226613b4946879b17e102de047893b152600c4667877f203629ec0f584a91392128c05b8a8f00c605cc0ac819c811f023c06d8a62811f2a4c04792b720e1023e1c780530952023c75592ba811f06d4528808f03ca2a6c308835d15362ad487441b5871e12a454981dd036a08e483841dd86024a7a0aec5590775056e6e882571e75)) (q (ReplayFast.packedGroup 6 0x25c19781810b120204435933d016e111c97f855b0202045c19840818286060404b8081038900b60428f91005a03ea083d329140902360468a72820b468c3c08711027648fa016c1e90059040600180248017002c0a840ff80160cfa024c00b009103f6005811481f7002c15f4017802e091a07bc017059d03d600b815680f7002c03d40f380162c92078c00b071903be005817881db002c20240e7801607b2072c00b09ad038e005847281c3002c0a640dd80161f6206dc00b050d035e0058b78817b005c0a440bb80164c0a057c0170bcd02160058084815b002c48c4091801624a203cc00b123901be005893880ab002c488403b8016250a01cc00b127d00b600589248047002c22b4021a07e05ac02a82728033352c00c8ce11aaa1f5439a87650e7a00fc6ab8d511fc616c424682610072355418080231a1a008401984ef074600646708b69046600b469782c11a3607fc28586dd0a96178c6a740398032338419e8d3b0046343400c8ce1027e346c0068d55084a00e4037810f007501be1f5800b08a900ee00c8ce1085e10f403c4039804200cc285801919c200e441f806f0bee355a011c1dd003300ec68680ad00320244025401980fe00ec0488d55004609140108019007635546868c251a96353c20f87ee815b355c166803e81230f746a5803b1a1a00fc06c8d568077355401d836f1a9e107c6a5403b9a96008401980931a7600fc01d80c51aae17dc5a185690b1d00ee0488093007e34341228b4d1a9602446aa86050c1206446ab817d059a00ec1a38d2e8123015c0a54079a34e353a010c00b01f5006600c8d4c800f06c46fb88e9000d007e2d580ad0042185c13a88cd089e01fc00f80050c75007e01082f920e641440df8b8705b200340a3921708920bfc106924d0c2e09d4466844f00fe007c2dc806b006211cc2fb81e300f1008613a861700fe23342278021019618ea010d24b04ea185c343801f0732008423d817108fa0ccc405814f121211146108592804300845c3924b012209fc10486511f7e004410a84d1095203a41ec834f03b100861cc88cd0c3a2e1c17c924b0d0e128c03f801f015e09fc05d813901d2008419f837a817711f4057c09106662e1c03f801f08f604e40b8880b067e10f41bd409181d2122a03cca7911aa24ca012c333012e0cba001c0bb00f2295c001830105520094046c00b1262270411a8a6c804b000c180800b14e600940468ae8804b2f0c4e0830106ea292482885ab06ca00940df81c1020621ba012c301094609d41698b2b154e29b44fc8189040d000e03c8a570122000c04b808a8007035c04881f30016122c0a78003083a0094222818080070aa424582750d1e12040f985a9004a242461080af0356000c22280ec812302f404880d78646015c2dc868f04ea16a425b844f068e0bea05eca6d1382002c49880bb016a078404880bd1336333c3c186b321e209d44c140bd8062468c3c186b321e209d450640bb812202b604b84ca8123295c03cc07914d9022e0a1808a811b16ac2f28eba8117021c82a4079871e01e434585e518ae0c041d0407980c6315a034c0b92275016e00582828097002c22d404384a609446f3403d8906211a019c02b000e02ac58340079bb200f40218f3700b600fc7b88f5b09ea024c74b804b02823db46a9800700661cec3ca8f73059a0fa201ec03d1eb5016e7ad8f7106fe00f60218f37012600fc01e8f728087010c015c03f1ee600ac7b6404380863dc47ad803f084a0dfc6ec809f062e3a5c0258f6d025e354a021cf5b007e1ff474b403d9fd21cfc37684f9007a474474b402b80d2354c7ad802b022e3cdc045807900d2354c7ad8fe90e761e5439a8fbd0086044c00582c50aba332c0a9830d05ba3b1c111805b1ec101e62798f7080d33d6c015807900d23d6c045c4251ee101e67ad802f02260ea4005815302b23cdc00280791ee21f5421287350eca3f8c246828707ba120c0d08333066e3c3c175839b05823b1c0ff804d0d26022c04881ad1ecd01e60158f5a80d3044c7ad80bb1e6e00147f487350eca46b4234873f0d5a1b0c017806907521fcc09380dd05823b1c0ff804d0d26023403c83dd107e0c640158091087a3d9a046c0ad011a376205dc1590ab900ae6ec80bb0055001e1ee8007107d02ee1b7837f1ee100ae7b6803f1fd21cd40158f70811b0b1406e85f51e6d00ae39f86c31bb2002c04691e1111e41340158e97031e488401f408d9bb2002c7e68ee9116a03141b7845711be3d9a043c3f500b1015604381670522010c00f8fa31fda05bc02a808d099602ea046c01f011a132c0bc408d814a0102041ce211b0a093c733405983160164043801f0996020c1539069017618ec0b3808d01fa04740c9408d8c76050c17b808d208e038c0c040bb8a42151c7d1801b00aa134c17b824102f1020e05d818b01ae010c31d8087099609ec1338083017a064a06bc0bb0316035c31d80870996020c05e80f081af021c2658059003e14847d18055008205e405280f0817b1b2c05282d080b301641f8801f017a016413287e3238102f6148863a81071fa40438167017a06042c48087003e005c041816101b6035c07240db888e164c2dc880f0bc502f605e80d78086051205ec01f25c502ee2438087803e021a01dc03b0fde1ba42b782b680c7007c49880bb00d2) (ReplayFast.packedGroup 6 0x1b403a8495082629dc3ab875500d21b741468175001e16ea03ac64b21f6104a036c1fd0402096a007c4ef07ca0e9c03686ed00d21eb412d82010676003c03e84130ea63f343ca873500ea1f3c08c407d892a11843da807480db1d5c3de841300ea1252034c6fd0dda08dc3d6825a804f28ac33f8569012207ac84c909d261e4c9c013877f20720d9c2ba84ed0dfe1d6451180b900da01a421680cf0dee0f9403e87eb04b501f637c823680f30fd405b40778ec205da026cc8d009a01f2038cfd5000d018e85589cc80a7014c05a806280cb0014428406392ca15a401d405380f215a402940038006067202fc00300e1016e001853c80b3000c076405780061912029c0030159014600189908097000c4c24049800626a2021c003136500f600189ae8077000c4b0402b800626b2011c003132d007e0018a028037000c025400d800626d2005c00300b5002600180b0800f008c001c00301d2002c0048007001a365c00181170b560dec0e182c90fd6010a006c00b0012001c001811706f60014006800b000e002400180050602031a006c003012e002400580ff0ba60f4c08f40078006003404b8006801b000c01d800d003e29fc00d802b0005006e001801b007703a406d401b80060de44b9801b000a00ec01e8ace8037002c118801b00ad00f60018301009219d45a8837915961124561402b822e006200dc00b07ea08c2006c003000f0c0495c4003800e01fc006800b0b5609d401e8003027e021403b85b8800700ac01e801b0006001c13a801f090a014413b8aeb06ea0d2a028c00b028900f61548007800e00ae2418002800f006c0018007090a4ab2003c01b14b2315c00d8a78800716ac004807f003600340c0851900f6000c01580b7260a00f400389e680573f5413d4003801201fc00d818101e2036c0018817088d000e015800900fe006c00681810a32036c045800300f6002c2d59305090e072c03b89e6805701fc0068009030203c428c80030056002c98285b880570acc0b4401b8012002c6e5800900fe00ac00685230036112400585ad023e17dc018848907260a042f2827511c60c2402980e08057002400580a88037002400580a90016002403f800d0036060428c800307c60f9401590bf023e11f4098401b80fe0024005837a80130164005863b00c61a2c004807f001a006c05188511fb20ad200dc06300120034051801700be006c028405f80be0024031800d0146005c13d800b0a4a01640e9868b0b72019410b829d20fa134c9098419089241dc060807680cb0024031800d01461a2c00886a7032d005e28a8fc509fe004c00b40638012016402f8063001616e42d5807f000f002c31d800700ee19dc95680b901ad018e02c800b001216e402f863b042a3e8c7ec8fbf001a134c00985250832074c224806280130164005863b00be01640058065000a002410a8fbf09a6004c20c8449087a11040e9800310a203ba02fc059001616a42d5805f0c76019400282151f7e134c009841b0832112421e81d3020212640c8405f8b56007c3478059001616e402f807f0396021c5fc808c810f002c0e5854111de16641f584f71036032410e407f87ea015a02fc27500be0fd413a868f010a2fe402c800b0b7216ac03bc00b01c6001a02fc05700f612f202cc0590bc6129407140598d4201dc02c83010892015c132800c80b301dc13a86a108924b14350844900ae309400585ab112d015e0b2805880570d64005c02b010e002a015c0c3001500960ca813c801716ac01280e90015009601280570916002c0c0802b0666053c02f402b81ba322c0c080f1001601fc13a868f00ae0094062848b063614040ca8229079e010413e802b01be2ecc300407f8016009402b83350916053c0c0805fa48e11140814025a09a002c24280248017015c82682a900be112482680cb09b20224073807f0156035c4e782d5098a002c3c48a5b072a2a12065c05f011212143e64089801a037407c80ca80bf4134154800d0b56031413d826501b2018c044800d04f609ac132904d00be3ebc0a781c481b3003413d82650197031424740439b2e010c2e940c1804a4152010c3f5004102de6a380c101960064060825719be403c05b40cb8032093409f8d1e8183342c1298018816f02dc0068d3d1a92342c04e80d907ba012a05bcd191a8a142c0ff8d3d09ea0e8c1b787df1a8235242a592230e6a1b842d88d42815f3cc400c83e51e72371414d87351f7a095474585b9003204fc00682d71d7901ee025807b03ee050c02c816c80f71a3c03d891304ea40fc006920b248d01ee2d5804a805b00b41698293009500b6424861b005a03040028329064e12a424180fd047e09ec0758180805b120c0258487207e2124310924b0952007c03f80f705a60cb41808003005a006441d883f11da036c0a088f8805b00b481f83c106ae031c62b84bf028201ec096834f130d021606580b0810323d48ef407589f24a32036c6751f7101463458242809301d409b402b8cba076a012c487004a01b404b8301258900960b18081004a060422281c4804b05ac54f933d03de009426a823d020216ac0158050804b16ac042933d020200940578a9f03de014401581af009102160f7933d153e138411e92ff0102060404b8301087a040401580c704f100ae328812b024a00ac1f280188103))) (q (q (ReplayFast.packedGroup 5 0x3b047a784ef0d4a0ed201cc01b06de0fac0384037800208c401b804d012a087a016c02d191a3ef437287ad1d2a2e4c6c8402d80020254737402980be15a48168063007100460538010803f005c00f80e4804b009c3af401d83ae007405f8f11049e3b5200ec1d71b720b2c6bc401784360032000c0170a3e0174116800100b1005e000802d000d004e011839b0732004a00ac03113022a5c59a8a8a8027013c012800e802301040074001808600241368001002e016a000c043004200447df800506de0024136800b100e16e4009839f037a0004422824306a6007401e804080030a94000801a8027010c00580111f7e085c26984d1001209ac1ce8013044a00a4020401380160e7460b80608023010c1b78045001209ac136800b0042201c0088013002a01241cd839d01e6012c428822f0082136c4118072809716e4004800b0afa0034025804106ea0634208404b8166003a024c043002a004c008836f001209ac136800b100e0124006804b044e014410a84d300aa0bb40bf841b0732127c2c94055801e002413685b9048602ca028c0130082084417a80f480972144117804109b614740bb900508350126010857d03ee01941cf4045808600840228807001607cc1cf865322122c5c2dc800904d606ac7d384d3042a085c1528041002201cc03d800187ba00c403581df0bee020c01988e91f3e3e24000908a808b002c0f9800904da024c1cd806505de02840d540438086201c31d4043813e41340d386a70352008c005839b00cd00f6346916b00ed00b67ea8008804f009c8068045042613441ba802d1ffa0e1c05d809b045e0d4c04c865f007709c4004402d804e024c0228bf90ca60202013c01b090a006c2418069004641340c181f301ba00b41ba804109f6009c20e402d801e009c152865106660ba4086402b84ce0022013c00901d6001a011c2bb05b2003a00fc9ff020e007a006c97300da009c00684a900da009c0068055007a00ec31e8023009200b402184a30cf604d4015404986ca185c028402780aa01b401e81eb01722b9c2b7913b0efe033406980d50eb2012c024842b0b2a009a03ac67306fa1b1c3d787d7216901b64bd805501720024003806912ee015400d806d0eda1df484c406d80aa0f742b5911303d619fc84c811b1f7244e4987877f036e033c06886f70c9e15dc2ba86ff0eb201b4216842b09de01d41fd82a308e101a623d801a804f0fec02c400f80be003c2b58a22801f288c5158027012219fc0f59099261e4c9c05c8fb90f021df43bf87892072193c32685790aee15d489c871b0eea1bfc3ac81b3036e033c06886f7085610b41d383e509de) (ReplayFast.packedGroup 4 0x120c00e80070c2e015c0088ce9004e005c11980050082003c15784c50efe1bfc24d802904b10016008801d000e009c2418617002e11ec1fa83dd068a007c00783750532001404e80130006077c0138003016e00bc000800904be00f42e583b50e6a1cec7de8795002a00cc6468ebc802b18e45fe8014800b003c1ee839b073200141058009005608c402381cf04be164c05e82df006200dc0168105148a0df44dd401f804e185c00b82a5003e004c1cc8333005607e200fc027054a00240158269003e051404e8fd9059602bc019401f8736023a00bc5b900d618ec002800f002e0f6c00f4007800e002200ec01d004a2a5c0048617000d009602f856900de01d453c401d938e004601a81f3004a00440d5401382b63d4a008c01d002600145fc86550002071c17e80a500210096012801d002600145fc8657000200ea012c03503e60092009c03503e6004c012c1c90355004e01a863b001209a40128012803b007401a81f30356060c003401d806a007431d81f30265007601a800f03e6085426984d5004a4cf409481bb003a01aa01ac009004e001e003801b00022df48238680804300cc01f8021003200e400d83dd04be000401a8159009a3b240298da080870af40198019007e00bc0ac82c5009a3b2a01ec01b00f20f7412f80011e86)) (q (ReplayFast.packedGroup 1 0x6c2428483000e001400883f507ba00044388375001e0af400c803f02b20032000c3010046000c30b80010012097c021800f06ea05ec1be8020800b) (ReplayFast.packedGroup 0 0x16))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26648 : (runProg 6 (evenMask 217) (s26648,get4 s26648 0) p26648).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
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
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [30] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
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
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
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
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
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
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h22 h84 h86 h88 h94 h102 h104 h106 h108 h110 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u105 := (R u110 (R u108 (R u106 Z2163 106) 108) 110)
  have u98 := (R u110 (R u108 (R u106 Z2173 106) 108) 110)
  have u122 := (R u110 (R u108 (R u106 Z2174 106) 108) 110)
  have u74 := (R u110 (R u108 (R u106 Z2175 106) 108) 110)
  have u44 := (R u108 Z2242 108)
  have u46 := (R u110 Z2348 110)
  have u112 := (R u110 (R u108 (R u104 Z2491 104) 108) 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26648 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4000,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5189 u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1879,Z6202,Z1879,Z1879⟩,⟨(R Z3097 u44 44),(R Z7041 u74 74),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z189,(R (R Z4242 u20 20) u84 84),Z189,Z189⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R (R Z5288 u20 20) u84 84) u112 112),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u108 Z2278 108),(R Z6536 u98 98),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u63 Z3273 63),(R Z7216 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4680 u112 112),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1394,Z5716,Z1394,Z1394⟩,⟨(R (R (R Z2593 u98 98) u118 118) u122 122),(R Z6745 u74 74),(R (R (R Z2593 u98 98) u118 118) u122 122),(R (R (R Z2593 u98 98) u118 118) u122 122)⟩,⟨Z3536,(R Z7567 u94 94),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4936 u20 20) u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6007 u105 105),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 Z2826 63),(R Z6892 u74 74),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3760,(R Z7745 u98 98),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4088 u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z940 u20 20),(R (R Z5225 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1931,(R Z6272 u105 105),Z1931,Z1931⟩,⟨(R u127 Z3154 127),(R Z7079 u74 74),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4368,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1286,(R Z5422 u102 102),Z1286,Z1286⟩,⟨(R Z2347 u105 105),Z6592,(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨Z3326,(R Z7254 u98 98),Z3326,Z3326⟩⟩,⟨⟨Z470,Z4754,Z470,Z470⟩,⟨Z1426,(R Z5759 u102 102),Z1426,Z1426⟩,⟨Z2645,(R Z6782 u94 94),Z2645,Z2645⟩,⟨Z3595,(R Z7599 u105 105),Z3595,Z3595⟩⟩,⟨⟨(R Z695 u46 46),(R (R Z5025 u102 102) u112 112),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1659,(R Z6059 u94 94),Z1659,Z1659⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6921 u94 94),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3813,(R (R Z7852 u118 118) u122 122),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4148,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1074 u86 86),(R (R Z5244 u20 20) u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 Z2007 104),(R Z6412 u98 98),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z3203 u46 46),(R (R Z7120 u74 74) u94 94),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R Z294 u86 86),Z4472,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1302,Z5541,Z1302,Z1302⟩,⟨(R (R Z2477 u44 44) u46 46),(R (R Z6667 u105 105) u118 118),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨Z3418,(R Z7341 u118 118),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z543 79),Z4815,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1470,(R (R Z5813 u102 102) u112 112),Z1470,Z1470⟩,⟨(R Z2697 u84 84),Z6821,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3642,(R Z7649 u98 98),Z3642,Z3642⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5063 u20 20) u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1782,(R Z6102 u74 74),Z1782,Z1782⟩,⟨Z2966,(R Z6969 u118 118),Z2966,Z2966⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4206 u20 20) u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1148,(R (R (R Z5264 u20 20) u84 84) u112 112),Z1148,Z1148⟩,⟨Z2102,(R (R Z6494 u94 94) u98 98),Z2102,Z2102⟩,⟨(R u127 Z3255 127),(R (R Z7151 u74 74) u122 122),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4560,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1364,Z5655,Z1364,Z1364⟩,⟨(R u113 Z2534 113),(R Z6720 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3465,(R Z7424 u98 98),Z3465,Z3465⟩⟩,⟨⟨(R u108 Z600 108),Z4918,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1506,Z5967,Z1506,Z1506⟩,⟨Z2761,(R Z6854 u118 118),Z2761,Z2761⟩,⟨Z3684,(R Z7702 u94 94),Z3684,Z3684⟩⟩,⟨⟨(R u15 Z762 15),(R Z5134 u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1822,(R (R Z6147 u74 74) u105 105),Z1822,Z1822⟩,⟨(R u127 Z3049 127),(R Z6993 u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4028,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5209 u20 20) u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1891,Z6222,Z1891,Z1891⟩,⟨(R u108 Z3116 108),(R (R Z7051 u74 74) u118 118),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z193 u84 84),(R (R Z4247 u20 20) u84 84),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1247,(R (R Z5300 u20 20) u84 84),Z1247,Z1247⟩,⟨(R u108 Z2288 108),(R (R Z6548 u98 98) u105 105),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R u127 Z3294 127),(R Z7226 u122 122),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4708,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1400,(R Z5724 u102 102),Z1400,Z1400⟩,⟨(R u49 Z2597 49),Z6751,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3559,(R Z7579 u94 94),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z659 79),(R Z4970 u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6022 u118 118),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 Z2840 127),(R (R Z6900 u74 74) u122 122),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3764,(R (R Z7766 u98 98) u118 118),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4104,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z964 u84 84),(R (R Z5230 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1946 u40 40) u46 46),(R Z6292 u122 122),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u127 Z3165 127),(R (R Z7096 u74 74) u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4388 u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1290,(R Z5475 u102 102),Z1290,Z1290⟩,⟨(R u110 (R u106 Z2393 106) 110),(R Z6599 u122 122),(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,⟨Z3352,(R Z7263 u118 118),Z3352,Z3352⟩⟩,⟨⟨(R Z482 u42 42),(R (R Z4770 u20 20) u84 84),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1436,(R Z5779 u112 112),Z1436,Z1436⟩,⟨Z2661,Z6790,Z2661,Z2661⟩,⟨Z3615,(R (R Z7621 u105 105) u118 118),Z3615,Z3615⟩⟩,⟨⟨(R u110 Z712 110),Z5033,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6064 u98 98),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6933,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3828⟩⟩,⟨⟨⟨Z88,Z4168,Z88,Z88⟩,⟨(R u22 Z1083 22),(R (R Z5248 u20 20) u84 84),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u104 Z2062 104),(R Z6442 u118 118),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u63 Z3235 63),(R (R Z7128 u74 74) u98 98),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4500 u112 112),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1306,Z5550,Z1306,Z1306⟩,⟨(R u49 Z2511 49),(R Z6703 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3434,(R (R Z7351 u94 94) u118 118),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z551 79),(R Z4855 u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1492,(R Z5870 u112 112),Z1492,Z1492⟩,⟨(R u49 Z2701 49),(R Z6828 u122 122),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3649,(R Z7659 u122 122),Z3649,Z3649⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5070 u20 20) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1788,(R Z6120 u74 74),Z1788,Z1788⟩,⟨Z2987,Z6973,Z2987,Z2987⟩,Z3863⟩⟩,⟨⟨⟨Z141,(R (R Z4214 u20 20) u84 84),Z141,Z141⟩,⟨(R u88 Z1159 88),(R (R (R Z5268 u20 20) u84 84) u102 102),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2189,(R Z6500 u94 94),Z2189,Z2189⟩,⟨(R u127 Z3259 127),(R (R Z7171 u74 74) u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4588,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1370,(R Z5663 u102 102),Z1370,Z1370⟩,⟨Z2541,Z6728,Z2541,Z2541⟩,⟨Z3493,(R Z7441 u94 94),Z3493,Z3493⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z4923 u20 20) u84 84),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1510,(R Z5985 u94 94),Z1510,Z1510⟩,⟨(R u22 Z2768 22),(R (R Z6872 u105 105) u118 118),(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3703,(R (R Z7710 u94 94) u118 118),Z3703,Z3703⟩⟩,⟨⟨(R u15 Z766 15),Z5138,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1840 u40 40) u44 44),(R (R Z6163 u74 74) u118 118),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u127 Z3061 127),(R (R Z7000 u98 98) u122 122),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4056 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z910,(R (R Z5214 u20 20) u84 84),Z910,Z910⟩,⟨Z1896,(R Z6232 u122 122),Z1896,Z1896⟩,⟨(R u63 Z3128 63),(R (R Z7057 u74 74) u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z201 1),Z4316,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1260,(R (R Z5305 u20 20) u84 84),Z1260,Z1260⟩,⟨(R Z2316 u46 46),(R (R Z6563 u98 98) u118 118),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3316 u112 112),(R Z7236 u118 118),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4734 u20 20) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1407,(R Z5749 u112 112),Z1407,Z1407⟩,⟨(R u113 Z2622 113),Z6755,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3575,(R (R Z7586 u94 94) u118 118),Z3575,Z3575⟩⟩,⟨⟨Z676,Z4999,Z676,Z676⟩,⟨(R Z1628 u24 24),(R Z6027 u122 122),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u127 Z2849 127),(R Z6906 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3771,(R Z7795 u122 122),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4120,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z969,(R (R Z5234 u20 20) u84 84),Z969,Z969⟩,⟨Z1990,Z6314,Z1990,Z1990⟩,⟨Z3182,(R (R Z7105 u74 74) u118 118),Z3182,Z3182⟩⟩,⟨⟨Z256,Z4412,Z256,Z256⟩,⟨Z1294,Z5522,Z1294,Z1294⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6619,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3392,(R Z7291 u122 122),Z3392,Z3392⟩⟩,⟨⟨Z512,(R (R Z4774 u20 20) u84 84),Z512,Z512⟩,⟨Z1443,(R Z5785 u112 112),Z1443,Z1443⟩,⟨(R Z2672 u20 20),(R Z6808 u98 98),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3619,(R (R Z7633 u94 94) u98 98),Z3619,Z3619⟩⟩,⟨⟨(R u15 Z731 15),(R Z5052 u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1733 u42 42),(R Z6080 u105 105),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2920 49),Z6937,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4194 u20 20) u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u22 Z1093 22),(R (R Z5255 u20 20) u84 84),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u112 112),(R Z6456 u98 98),(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112)⟩,⟨(R u63 Z3247 63),(R (R (R Z7135 u74 74) u98 98) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z305 15),Z4522,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R Z1335 u74 74) u94 94),(R Z5577 u112 112),(R (R Z1335 u74 74) u94 94),(R (R Z1335 u74 74) u94 94)⟩,⟨(R u113 Z2525 113),(R (R Z6710 u118 118) u122 122),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3452,(R (R Z7360 u98 98) u118 118),Z3452,Z3452⟩⟩,⟨⟨Z562,(R Z4899 u112 112),Z562,Z562⟩,⟨(R Z1496 u94 94),Z5942,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2719 49),(R (R Z6833 u94 94) u105 105),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3665,(R Z7686 u122 122),Z3665,Z3665⟩⟩,⟨⟨(R u79 Z752 79),Z5104,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1809,(R (R Z6127 u74 74) u94 94),Z1809,Z1809⟩,⟨(R Z2991 u42 42),(R Z6981 u122 122),(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z3873⟩⟩,⟨⟨⟨Z152,(R (R Z4222 u20 20) u84 84),Z152,Z152⟩,⟨Z1181,(R (R Z5275 u20 20) u84 84),Z1181,Z1181⟩,⟨Z2215,(R (R Z6512 u94 94) u105 105),Z2215,Z2215⟩,⟨(R u63 Z3265 63),(R Z7186 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4608 u102 102) u112 112),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1377,(R Z5679 u102 102),Z1377,Z1377⟩,⟨(R u49 Z2545 49),(R Z6732 u74 74),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3500,(R Z7450 u98 98),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4927 u20 20) u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u22 Z1514 22),(R Z5990 u98 98),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2774,(R (R Z6883 u118 118) u122 122),Z2774,Z2774⟩,⟨Z3721,(R (R Z7730 u94 94) u118 118),Z3721,Z3721⟩⟩,⟨⟨(R u79 Z786 79),(R Z5144 u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u108 Z1853 108),Z6174,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z3071,(R Z7014 u118 118),Z3071,Z3071⟩,(R Z3938 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4076,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z914 u84 84),(R (R Z5221 u20 20) u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1920 u102 102),(R Z6250 u94 94),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z3140 63),(R Z7069 u74 74),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4336 u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1268,(R (R Z5310 u20 20) u84 84),Z1268,Z1268⟩,⟨(R u110 Z2329 110),(R (R Z6568 u98 98) u122 122),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨Z3320,(R (R Z7246 u94 94) u118 118),Z3320,Z3320⟩⟩,⟨⟨Z429,Z4748,Z429,Z429⟩,⟨(R Z1420 u20 20),(R Z5755 u102 102),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R u113 Z2633 113),Z6767,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3587,(R (R Z7591 u98 98) u105 105),Z3587,Z3587⟩⟩,⟨⟨Z688,(R Z5012 u102 102),Z688,Z688⟩,⟨(R u88 Z1649 88),Z6035,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2859,Z6914,Z2859,Z2859⟩,⟨Z3794,(R Z7815 u118 118),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4132,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1064,(R (R (R Z5238 u20 20) u84 84) u102 102),Z1064,Z1064⟩,⟨(R Z2001 u40 40),(R Z6347 u122 122),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3195,(R (R Z7116 u74 74) u118 118),Z3195,Z3195⟩⟩,⟨⟨(R u22 Z263 22),Z4448,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1298,(R Z5533 u102 102),Z1298,Z1298⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6627 u122 122),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3410,(R Z7321 u94 94),Z3410,Z3410⟩⟩,⟨⟨(R u15 Z524 15),(R (R (R Z4780 u20 20) u84 84) u112 112),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1447,(R (R Z5803 u102 102) u112 112),Z1447,Z1447⟩,⟨Z2684,(R Z6817 u122 122),Z2684,Z2684⟩,⟨Z3635,(R (R Z7641 u94 94) u118 118),Z3635,Z3635⟩⟩,⟨⟨(R u15 Z736 15),(R (R Z5059 u20 20) u84 84),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1765,(R Z6095 u118 118),Z1765,Z1765⟩,⟨(R u49 Z2932 49),(R Z6960 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4199 u20 20) u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u22 Z1098 22) u24 24),(R (R (R Z5259 u20 20) u84 84) u102 102),(R (R u22 Z1098 22) u24 24),(R (R u22 Z1098 22) u24 24)⟩,⟨(R (R u104 Z2081 104) u112 112),(R Z6486 u118 118),(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R u127 Z3251 127),(R (R Z7143 u74 74) u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4540 u112 112),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R (R Z1340 u74 74) u94 94) u122 122),(R Z5608 u102 102),(R (R (R Z1340 u74 74) u94 94) u122 122),(R (R (R Z1340 u74 74) u94 94) u122 122)⟩,⟨(R u113 Z2529 113),Z6714,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3458,Z7420,Z3458,Z3458⟩⟩,⟨⟨Z579,Z4910,Z579,Z579⟩,⟨(R u22 Z1502 22),(R Z5960 u74 74),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2744 113),(R Z6840 u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3672,(R (R (R Z7691 u94 94) u98 98) u105 105),Z3672,Z3672⟩⟩,⟨⟨Z758,Z5127,Z758,Z758⟩,⟨Z1815,(R Z6135 u74 74),Z1815,Z1815⟩,⟨(R u63 Z3024 63),(R Z6989 u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3879⟩⟩,⟨⟨⟨Z163,(R (R Z4236 u20 20) u84 84),Z163,Z163⟩,⟨(R u88 Z1228 88),(R (R (R (R Z5281 u20 20) u84 84) u102 102) u112 112),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2241 u105 105),(R (R Z6528 u94 94) u118 118),(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨(R u63 Z3269 63),Z7193,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4628,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1389,Z5712,Z1389,Z1389⟩,⟨(R u49 Z2549 49),(R (R Z6737 u74 74) u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3517,(R Z7460 u122 122),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4932 u20 20) u84 84),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u22 Z1518 22),Z5998,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u63 Z2814 63),(R Z6888 u74 74),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3739,(R (R Z7735 u98 98) u105 105),Z3739,Z3739⟩⟩,⟨⟨(R u79 Z792 79),Z5155,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u108 Z1864 108),(R Z6194 u98 98),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z3092 u44 44),(R Z7035 u122 122),(R Z3092 u44 44),(R Z3092 u44 44)⟩,Z3980⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4004,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5190,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1880,Z6203,Z1880,Z1880⟩,⟨(R u108 Z3105 108),(R (R Z7042 u74 74) u94 94),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4244 u20 20) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z5289 u20 20) u84 84),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z6537 u98 98),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u63 Z3274 63),(R Z7217 u98 98),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u104 Z392 104),Z4684,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1395,(R Z5719 u102 102),Z1395,Z1395⟩,⟨Z2594,(R (R Z6746 u74 74) u118 118),Z2594,Z2594⟩,⟨Z3542,(R Z7568 u98 98),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z647 79),Z4956,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6008 u105 105),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2829,(R Z6893 u74 74),Z2829,Z2829⟩,⟨Z3761,(R (R Z7746 u98 98) u118 118),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4092,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z941 u20 20),(R (R (R Z5226 u20 20) u84 84) u102 102),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1934,Z6284,Z1934,Z1934⟩,⟨(R u127 Z3162 127),(R (R Z7080 u74 74) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4372,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1287,Z5451,Z1287,Z1287⟩,⟨(R u110 (R u106 Z2380 106) 110),(R Z6594 u118 118),(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨Z3327,(R (R Z7255 u98 98) u118 118),Z3327,Z3327⟩⟩,⟨⟨Z471,Z4757,Z471,Z471⟩,⟨Z1427,(R Z5760 u102 102),Z1427,Z1427⟩,⟨Z2647,(R Z6783 u98 98),Z2647,Z2647⟩,⟨Z3596,Z7602,Z3596,Z3596⟩⟩,⟨⟨(R Z696 u46 46),(R Z5027 u102 102),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6060 u94 94),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6922 u98 98),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4152,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1075,(R (R Z5245 u20 20) u84 84),Z1075,Z1075⟩,⟨(R u104 Z2009 104),Z6416,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R (R (R Z3225 u94 94) u118 118) u122 122),(R (R Z7125 u74 74) u94 94),(R (R (R Z3225 u94 94) u118 118) u122 122),(R (R (R Z3225 u94 94) u118 118) u122 122)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4478 u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1303,(R Z5542 u102 102),Z1303,Z1303⟩,⟨(R (R Z2478 u40 40) u46 46),(R (R Z6668 u105 105) u118 118),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨Z3420,(R (R Z7343 u94 94) u98 98),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z544 79),(R Z4817 u102 102),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1471,(R Z5814 u102 102),Z1471,Z1471⟩,⟨(R Z2698 u84 84),(R Z6823 u105 105),(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3644,(R (R Z7650 u98 98) u118 118),Z3644,Z3644⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5064 u20 20) u84 84) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1783,(R Z6104 u74 74),Z1783,Z1783⟩,⟨Z2969,(R Z6970 u122 122),Z2969,Z2969⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4208 u20 20) u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1153 u24 24),(R (R Z5265 u20 20) u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2104 u42 42),(R (R Z6495 u94 94) u98 98),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3256 127),(R (R Z7160 u74 74) u105 105),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4572,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1366,(R Z5659 u112 112),Z1366,Z1366⟩,⟨(R u113 Z2535 113),(R Z6721 u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3467,Z7431,Z3467,Z3467⟩⟩,⟨⟨(R u108 Z601 108),Z4919,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1507,Z5968,Z1507,Z1507⟩,⟨(R u22 Z2762 22),(R Z6855 u122 122),(R u22 Z2762 22),(R u22 Z2762 22)⟩,⟨Z3686,(R (R Z7703 u94 94) u118 118),Z3686,Z3686⟩⟩,⟨⟨(R u15 Z763 15),Z5135,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1828,(R (R Z6148 u74 74) u105 105),Z1828,Z1828⟩,⟨(R u127 Z3050 127),(R (R Z6995 u98 98) u105 105),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4048,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5210 u20 20) u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1892,(R Z6226 u118 118),Z1892,Z1892⟩,⟨(R u108 Z3117 108),(R (R Z7052 u74 74) u122 122),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z194,(R (R Z4248 u20 20) u84 84),Z194,Z194⟩,⟨Z1251,(R (R Z5302 u20 20) u84 84),Z1251,Z1251⟩,⟨(R (R u108 Z2293 108) u112 112),(R Z6558 u98 98),(R (R u108 Z2293 108) u112 112),(R (R u108 Z2293 108) u112 112)⟩,⟨(R u127 Z3295 127),(R Z7227 u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4716 u112 112),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1401,Z5744,Z1401,Z1401⟩,⟨(R u49 Z2598 49),Z6752,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3560,(R Z7580 u94 94),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z660 79),(R Z4975 u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6023 u118 118),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 Z2841 127),Z6901,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3765,(R (R Z7767 u98 98) u122 122),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z35,(R Z4108 u112 112),Z35,Z35⟩,⟨(R Z965 u84 84),(R (R (R Z5231 u20 20) u84 84) u112 112),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R Z1948 u40 40) u46 46),Z6298,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u127 Z3166 127),(R (R Z7097 u74 74) u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z247,Z4392,Z247,Z247⟩,⟨Z1291,(R Z5478 u102 102),Z1291,Z1291⟩,⟨(R (R u110 (R Z2398 u102 102) 110) u112 112),(R Z6600 u122 122),(R (R u110 (R Z2398 u102 102) 110) u112 112),(R (R u110 (R Z2398 u102 102) 110) u112 112)⟩,⟨Z3357,(R Z7264 u122 122),Z3357,Z3357⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4771 u20 20) u84 84),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1439,Z5781,Z1439,Z1439⟩,⟨Z2664,(R Z6791 u118 118),Z2664,Z2664⟩,⟨Z3616,(R Z7630 u118 118),Z3616,Z3616⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z5042,(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6067,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6934,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4172,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u22 Z1084 22),(R (R (R Z5249 u20 20) u84 84) u102 102),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u104 Z2063 104),(R Z6448 u122 122),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u63 Z3237 63),(R (R Z7129 u74 74) u98 98),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4512,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1307,(R Z5551 u102 102),Z1307,Z1307⟩,⟨(R u49 Z2514 49),(R Z6704 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3436,(R (R Z7352 u94 94) u122 122),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z555 79),(R Z4859 u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1493,Z5872,Z1493,Z1493⟩,⟨(R u49 Z2706 49),(R (R Z6829 u94 94) u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3651,(R Z7665 u118 118),Z3651,Z3651⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5071 u20 20) u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1789,(R Z6124 u74 74),Z1789,Z1789⟩,⟨(R Z2988 u42 42),Z6974,(R Z2988 u42 42),(R Z2988 u42 42)⟩,Z3864⟩⟩,⟨⟨⟨Z146,(R (R Z4216 u20 20) u84 84),Z146,Z146⟩,⟨(R u88 Z1161 88),(R (R Z5269 u20 20) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2204,(R Z6503 u94 94),Z2204,Z2204⟩,⟨(R u127 Z3260 127),(R (R (R Z7172 u74 74) u118 118) u122 122),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4592 u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1371,(R Z5668 u112 112),Z1371,Z1371⟩,⟨(R u49 Z2542 49),(R Z6729 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3495,(R (R Z7442 u94 94) u118 118),Z3495,Z3495⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4924 u20 20) u84 84),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u22 Z1511 22),(R Z5986 u94 94),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u22 Z2769 22),(R (R Z6873 u105 105) u122 122),(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3706,(R (R Z7711 u94 94) u122 122),Z3706,Z3706⟩⟩,⟨⟨(R u15 Z767 15),(R Z5139 u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u108 (R u104 Z1849 104) 108),(R (R Z6164 u74 74) u118 118),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u127 Z3062 127),Z7006,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4064,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z911 u84 84) u86 86),(R (R (R Z5218 u20 20) u84 84) u112 112),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1897,Z6234,Z1897,Z1897⟩,⟨(R u63 Z3136 63),(R (R Z7058 u74 74) u98 98),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u1 Z206 1),Z4320,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1262,(R (R (R Z5307 u20 20) u84 84) u112 112),Z1262,Z1262⟩,⟨(R Z2317 u46 46),(R (R Z6564 u98 98) u118 118),(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨Z3317,(R Z7237 u122 122),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z415 1),Z4740,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1410,Z5750,Z1410,Z1410⟩,⟨(R u113 Z2623 113),Z6761,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3578,(R (R Z7587 u94 94) u122 122),Z3578,Z3578⟩⟩,⟨⟨Z677,(R Z5003 u102 102),Z677,Z677⟩,⟨Z1629,(R Z6028 u122 122),Z1629,Z1629⟩,⟨(R u127 Z2850 127),(R Z6907 u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3773,(R (R Z7796 u118 118) u122 122),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4121 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,(R (R Z5235 u20 20) u84 84),Z1023,Z1023⟩,⟨Z1993,Z6338,Z1993,Z1993⟩,⟨Z3184,(R (R Z7106 u74 74) u122 122),Z3184,Z3184⟩⟩,⟨⟨(R u22 Z259 22),Z4432,(R u22 Z259 22),(R u22 Z259 22)⟩,⟨Z1295,(R Z5523 u102 102),Z1295,Z1295⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6620,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3395,(R (R Z7292 u118 118) u122 122),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z513 15),(R (R (R Z4775 u20 20) u84 84) u102 102),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1444 u84 84),Z5787,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R Z2673 u20 20),(R Z6812 u105 105),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3620,(R Z7634 u94 94),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z732 15),Z5054,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1735,Z6090,Z1735,Z1735⟩,⟨(R u49 Z2921 49),Z6943,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4196 u20 20) u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u22 Z1094 22),(R (R Z5256 u20 20) u84 84),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R (R u104 (R Z2078 u102 102) 104) u112 112),Z6460,(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112)⟩,⟨(R u127 Z3248 127),(R (R (R Z7136 u74 74) u98 98) u122 122),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4524,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5581 u112 112),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u113 Z2526 113),(R (R Z6711 u118 118) u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3454,(R Z7368 u118 118),Z3454,Z3454⟩⟩,⟨⟨Z565,Z4903,Z565,Z565⟩,⟨(R Z1497 u94 94),Z5955,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2738 113),(R Z6836 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3666,(R (R Z7687 u118 118) u122 122),Z3666,Z3666⟩⟩,⟨⟨(R u79 Z753 79),Z5105,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1812,(R (R Z6128 u74 74) u94 94),Z1812,Z1812⟩,⟨Z3018,(R (R Z6982 u94 94) u98 98),Z3018,Z3018⟩,Z3874⟩⟩,⟨⟨⟨Z154,(R (R Z4224 u20 20) u84 84),Z154,Z154⟩,⟨(R u88 Z1216 88),(R (R Z5276 u20 20) u84 84),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u108 Z2223 108),(R Z6524 u94 94),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3266 63),Z7190,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4616 u102 102),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1381,Z5684,Z1381,Z1381⟩,⟨(R u49 Z2546 49),(R Z6733 u74 74),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3503,(R (R Z7451 u98 98) u118 118),Z3503,Z3503⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4928 u20 20) u84 84) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u22 Z1515 22),(R Z5992 u98 98),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2806,(R Z6884 u74 74),Z2806,Z2806⟩,⟨Z3722,(R (R Z7731 u94 94) u122 122),Z3722,Z3722⟩⟩,⟨⟨(R u79 Z787 79),Z5145,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u108 (R u104 Z1861 104) 108),Z6182,(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨Z3073,(R Z7015 u122 122),Z3073,Z3073⟩,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4080,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z915 u86 86),(R (R Z5222 u20 20) u84 84),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R Z1922 u102 102),(R Z6252 u94 94),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z3151 127),(R Z7070 u74 74),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z225 65),Z4348,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1282,(R (R Z5311 u20 20) u84 84),Z1282,Z1282⟩,⟨(R u110 Z2330 110),Z6570,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3323,(R (R Z7247 u94 94) u122 122),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z446 65),Z4749,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1421,(R Z5756 u102 102),Z1421,Z1421⟩,⟨(R u113 Z2634 113),(R Z6768 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3589,(R Z7594 u98 98),Z3589,Z3589⟩⟩,⟨⟨Z692,Z5019,Z692,Z692⟩,⟨(R u88 Z1650 88),Z6036,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2860,(R Z6915 u118 118),Z2860,Z2860⟩,⟨Z3797,(R Z7816 u122 122),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4136,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1070 u86 86),(R (R Z5239 u20 20) u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2002 u40 40),(R Z6348 u122 122),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z3198 u46 46),(R (R Z7117 u74 74) u122 122),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u22 Z266 22),Z4452,(R u22 Z266 22),(R u22 Z266 22)⟩,⟨Z1299,Z5534,Z1299,Z1299⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6628 u122 122),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3412,(R Z7322 u98 98),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4781 u20 20) u84 84),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1452,(R (R Z5807 u102 102) u112 112),Z1452,Z1452⟩,⟨Z2687,(R Z6818 u94 94),Z2687,Z2687⟩,⟨Z3637,(R (R Z7642 u94 94) u122 122),Z3637,Z3637⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5060 u20 20) u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1770,(R Z6098 u122 122),Z1770,Z1770⟩,⟨Z2935,(R Z6961 u98 98),Z2935,Z2935⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4200 u20 20) u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u22 Z1099 22) u24 24),(R (R Z5260 u20 20) u84 84),(R (R u22 Z1099 22) u24 24),(R (R u22 Z1099 22) u24 24)⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u112 112),(R Z6490 u122 122),(R (R u104 (R Z2082 u102 102) 104) u112 112),(R (R u104 (R Z2082 u102 102) 104) u112 112)⟩,⟨(R u127 Z3252 127),(R (R Z7144 u74 74) u122 122),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4544,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1341,(R (R Z5621 u102 102) u112 112),Z1341,Z1341⟩,⟨(R u113 Z2530 113),Z6716,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3460,(R Z7421 u118 118),Z3460,Z3460⟩⟩,⟨⟨(R Z588 u44 44),Z4911,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1503,Z5962,Z1503,Z1503⟩,⟨(R u113 Z2745 113),(R (R Z6842 u98 98) u105 105),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3680,(R (R Z7694 u94 94) u98 98),Z3680,Z3680⟩⟩,⟨⟨(R u15 Z759 15),Z5128,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1817,(R Z6136 u74 74),Z1817,Z1817⟩,⟨(R u63 Z3025 63),(R (R Z6990 u94 94) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3880⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z4238 u20 20) u84 84) u112 112),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R (R Z5282 u20 20) u84 84) u102 102),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u108 (R u106 Z2270 106) 108),(R (R Z6531 u94 94) u122 122),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u63 Z3270 63),Z7199,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4636 u112 112),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1390,(R Z5713 u112 112),Z1390,Z1390⟩,⟨(R u49 Z2550 49),(R (R Z6738 u74 74) u98 98),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3521,(R Z7486 u118 118),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z633 15),(R (R (R Z4933 u20 20) u84 84) u112 112),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1519,Z5999,Z1519,Z1519⟩,⟨(R u63 Z2815 63),(R Z6889 u74 74),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3756,(R (R Z7739 u98 98) u118 118),Z3756,Z3756⟩⟩,⟨⟨(R Z810 u112 112),Z5156,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1871,(R Z6196 u98 98),Z1871,Z1871⟩,⟨(R Z3094 u44 44),(R (R Z7036 u118 118) u122 122),(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R (R Z3982 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4008,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z5192,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1886,Z6204,Z1886,Z1886⟩,⟨(R u108 Z3107 108),(R Z7044 u74 74),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4245 u20 20) u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1235,(R (R Z5291 u20 20) u84 84),Z1235,Z1235⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z6540 u98 98),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u127 Z3291 127),Z7218,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u88 Z393 88),Z4692,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1397,(R Z5722 u102 102),Z1397,Z1397⟩,⟨(R u49 Z2595 49),(R (R Z6747 u74 74) u122 122),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3553,(R Z7577 u122 122),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z648 79),Z4963,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6019,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 Z2834 127),(R Z6898 u74 74),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3762,(R (R Z7747 u98 98) u122 122),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4098,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z960,(R (R Z5227 u20 20) u84 84),Z960,Z960⟩,⟨Z1943,(R Z6286 u118 118),Z1943,Z1943⟩,⟨(R u127 Z3163 127),(R (R Z7081 u74 74) u122 122),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4376,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1288,(R Z5469 u112 112),Z1288,Z1288⟩,⟨(R u110 (R u106 Z2381 106) 110),(R Z6595 u118 118),(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,⟨Z3328,(R (R Z7256 u98 98) u122 122),Z3328,Z3328⟩⟩,⟨⟨Z480,(R Z4764 u112 112),Z480,Z480⟩,⟨Z1432,(R Z5764 u112 112),Z1432,Z1432⟩,⟨Z2652,Z6784,Z2652,Z2652⟩,⟨Z3613,(R Z7604 u122 122),Z3613,Z3613⟩⟩,⟨⟨(R Z697 u46 46),(R Z5028 u102 102),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6062 u98 98),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6930 u118 118),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4156 u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u22 Z1081 22),(R (R Z5246 u20 20) u84 84),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u104 Z2010 104),(R Z6428 u105 105),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z3233 63),(R (R (R Z7126 u74 74) u94 94) u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4480 u102 102),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1304,Z5546,Z1304,Z1304⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z6672 u105 105) u122 122),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3432,(R Z7345 u94 94),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z545 79),Z4838,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1490,(R Z5824 u112 112),Z1490,Z1490⟩,⟨(R Z2699 u84 84),Z6826,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3645,(R (R Z7651 u98 98) u122 122),Z3645,Z3645⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5065 u20 20) u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1786,(R Z6108 u74 74),Z1786,Z1786⟩,⟨Z2976,(R Z6971 u94 94),Z2976,Z2976⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4210 u20 20) u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1156 88),(R (R Z5266 u20 20) u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2107 u42 42),(R (R Z6496 u94 94) u98 98),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3257 127),(R (R (R Z7162 u74 74) u105 105) u122 122),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4573 u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1367,Z5660,Z1367,Z1367⟩,⟨(R u113 Z2537 113),Z6722,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3488,(R Z7432 u118 118),Z3488,Z3488⟩⟩,⟨⟨Z608,Z4920,Z608,Z608⟩,⟨(R u22 Z1508 22),Z5970,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u22 Z2763 22),Z6860,(R u22 Z2763 22),(R u22 Z2763 22)⟩,⟨Z3697,(R (R Z7704 u94 94) u122 122),Z3697,Z3697⟩⟩,⟨⟨(R u15 Z764 15),Z5136,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1834,(R Z6160 u74 74),Z1834,Z1834⟩,⟨(R u127 Z3051 127),(R Z6998 u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4052,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z864,(R (R Z5212 u20 20) u84 84),Z864,Z864⟩,⟨Z1893,(R Z6230 u122 122),Z1893,Z1893⟩,⟨(R Z3119 u122 122),(R Z7053 u74 74),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4250 u20 20) u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1254,(R (R (R Z5303 u20 20) u84 84) u112 112),Z1254,Z1254⟩,⟨Z2295,(R Z6560 u98 98),Z2295,Z2295⟩,⟨(R u127 Z3297 127),(R Z7228 u98 98),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4732,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1404,(R Z5747 u112 112),Z1404,Z1404⟩,⟨(R u49 Z2607 49),(R Z6753 u94 94),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3561,(R (R Z7582 u94 94) u105 105),Z3561,Z3561⟩⟩,⟨⟨Z669,Z4976,Z669,Z669⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6024 u118 118),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z2846 127),Z6902,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3767,(R (R (R Z7768 u98 98) u118 118) u122 122),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4112,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z966 u84 84),(R (R Z5232 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1950 u40 40) u46 46),(R Z6307 u94 94),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨Z3175,(R Z7098 u74 74),Z3175,Z3175⟩⟩,⟨⟨Z249,Z4404,Z249,Z249⟩,⟨Z1292,Z5507,Z1292,Z1292⟩,⟨Z2401,(R Z6607 u105 105),Z2401,Z2401⟩,⟨Z3359,(R Z7270 u118 118),Z3359,Z3359⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4772 u20 20) u84 84),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R Z1441 u84 84),(R Z5783 u112 112),(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R Z2670 u20 20),(R Z6792 u122 122),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3617,(R Z7631 u122 122),Z3617,Z3617⟩⟩,⟨⟨(R u15 Z726 15),Z5048,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6071,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6935 u94 94),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4176 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1085 22),(R (R Z5253 u20 20) u84 84),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u104 Z2066 104),(R Z6450 u94 94),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u63 Z3238 63),(R (R (R Z7131 u74 74) u98 98) u105 105),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z300,(R Z4518 u102 102),Z300,Z300⟩,⟨Z1308,(R Z5554 u102 102),Z1308,Z1308⟩,⟨(R u49 Z2515 49),(R Z6707 u122 122),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3437,(R Z7353 u98 98),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z556 79),Z4866,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1494 u94 94),Z5890,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2707 49),(R Z6830 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3654,(R Z7675 u105 105),Z3654,Z3654⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5072 u20 20) u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1791,(R (R Z6125 u74 74) u94 94),Z1791,Z1791⟩,⟨(R Z2989 u42 42),Z6979,(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3866⟩⟩,⟨⟨⟨Z148,(R (R (R Z4218 u20 20) u84 84) u102 102),Z148,Z148⟩,⟨(R u88 Z1162 88),(R (R (R Z5273 u20 20) u84 84) u112 112),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2212 u44 44),(R Z6504 u94 94),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3261 127),Z7173,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z349,(R Z4600 u102 102),Z349,Z349⟩,⟨Z1375,Z5671,Z1375,Z1375⟩,⟨(R u49 Z2543 49),(R Z6730 u122 122),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3496,(R (R Z7443 u94 94) u122 122),Z3496,Z3496⟩⟩,⟨⟨(R Z612 u74 74),(R (R Z4925 u20 20) u84 84),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1512,(R Z5987 u94 94),Z1512,Z1512⟩,⟨(R u22 Z2772 22),(R Z6881 u118 118),(R u22 Z2772 22),(R u22 Z2772 22)⟩,⟨Z3716,(R (R Z7720 u94 94) u105 105),Z3716,Z3716⟩⟩,⟨⟨(R u15 Z768 15),Z5140,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 Z1851 104),(R (R Z6168 u74 74) u122 122),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u127 Z3063 127),(R Z7007 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4068,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z912 u84 84) u86 86),(R (R Z5219 u20 20) u84 84),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R Z1918 u102 102),Z6244,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z3137 63),(R (R Z7066 u74 74) u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u1 Z207 1),Z4324,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1264,(R (R (R Z5308 u20 20) u84 84) u112 112),Z1264,Z1264⟩,⟨(R Z2318 u46 46),(R (R Z6566 u98 98) u122 122),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3318,(R (R Z7238 u94 94) u98 98),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z423 1),(R Z4742 u102 102),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1413,Z5751,Z1413,Z1413⟩,⟨(R u113 Z2624 113),(R Z6762 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3579,(R Z7588 u98 98),Z3579,Z3579⟩⟩,⟨⟨Z682,(R Z5008 u112 112),Z682,Z682⟩,⟨(R Z1630 u24 24),(R Z6031 u74 74),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u127 Z2852 127),Z6908,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3774,(R Z7805 u105 105),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4122 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u22 Z1025 22),(R (R Z5236 u20 20) u84 84),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z1998 u40 40),Z6340,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z3188,(R (R Z7107 u74 74) u94 94),Z3188,Z3188⟩⟩,⟨⟨(R u22 Z261 22),(R Z4436 u102 102),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1296,(R Z5528 u112 112),Z1296,Z1296⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6623 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3397,(R Z7296 u94 94),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4776 u20 20) u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1445 u84 84),(R Z5790 u102 102),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2678,Z6815,Z2678,Z2678⟩,⟨Z3632,(R Z7635 u94 94),Z3632,Z3632⟩⟩,⟨⟨(R u15 Z733 15),Z5055,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R Z1736 u42 42),Z6091,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2926 49),(R Z6944 u118 118),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4197 u20 20) u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1095 22),(R (R Z5257 u20 20) u84 84),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z6472 u105 105),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u127 Z3249 127),(R (R Z7139 u74 74) u105 105),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4534,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R (R Z1337 u74 74) u94 94) u122 122),(R Z5583 u112 112),(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R (R Z1337 u74 74) u94 94) u122 122)⟩,⟨(R u113 Z2527 113),(R (R Z6712 u118 118) u122 122),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3455,(R Z7412 u94 94),Z3455,Z3455⟩⟩,⟨⟨Z567,(R (R Z4904 u20 20) u84 84),Z567,Z567⟩,⟨Z1499,Z5956,Z1499,Z1499⟩,⟨(R u113 Z2739 113),(R (R Z6837 u94 94) u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3668,(R (R Z7688 u94 94) u98 98),Z3668,Z3668⟩⟩,⟨⟨(R u79 Z754 79),(R Z5111 u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1813,(R (R Z6131 u74 74) u98 98),Z1813,Z1813⟩,⟨(R u63 Z3019 63),(R Z6983 u94 94),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3875⟩⟩,⟨⟨⟨Z159,(R (R Z4232 u20 20) u84 84),Z159,Z159⟩,⟨(R u88 Z1217 88),(R (R (R Z5277 u20 20) u84 84) u102 102),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u108 Z2224 108),(R (R Z6525 u94 94) u118 118),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3267 63),(R Z7191 u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4617 u102 102),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1382,Z5699,Z1382,Z1382⟩,⟨(R u49 Z2547 49),(R Z6735 u74 74),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3505,Z7458,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4929 u20 20) u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1516,Z5994,Z1516,Z1516⟩,⟨(R u63 Z2808 63),(R Z6885 u74 74),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3733,(R (R (R Z7732 u94 94) u118 118) u122 122),Z3733,Z3733⟩⟩,⟨⟨(R u79 Z789 79),Z5146,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u108 (R u104 Z1862 104) 108),Z6188,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨Z3082,(R (R Z7025 u105 105) u118 118),Z3082,Z3082⟩,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4084,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z917,(R (R Z5223 u20 20) u84 84),Z917,Z917⟩,⟨Z1923,(R Z6256 u98 98),Z1923,Z1923⟩,⟨(R u127 Z3152 127),(R (R Z7071 u74 74) u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z226 65),Z4352,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1283,(R (R Z5312 u20 20) u84 84),Z1283,Z1283⟩,⟨(R u110 Z2331 110),(R Z6579 u105 105),(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨Z3324,(R Z7248 u98 98),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z449 65),Z4750,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1423,(R (R Z5757 u102 102) u112 112),Z1423,Z1423⟩,⟨(R u113 Z2635 113),Z6780,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3591,(R (R Z7595 u98 98) u118 118),Z3591,Z3591⟩⟩,⟨⟨(R Z693 u46 46),(R Z5021 u102 102),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R u88 Z1652 88),Z6038,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2870,Z6917,Z2870,Z2870⟩,⟨Z3799,(R (R Z7817 u118 118) u122 122),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4140,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1071 u86 86),(R (R Z5241 u20 20) u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 Z2004 104),(R Z6406 u94 94),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z3200 u46 46),(R (R (R Z7118 u74 74) u94 94) u98 98),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u22 Z267 22),(R Z4456 u112 112),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1300,(R Z5538 u112 112),Z1300,Z1300⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),(R Z6663 u105 105),(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨Z3413,(R Z7332 u94 94),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4782 u20 20) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1464,(R (R Z5811 u102 102) u112 112),Z1464,Z1464⟩,⟨(R Z2695 u84 84),(R Z6819 u98 98),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3639,(R Z7643 u98 98),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5061 u20 20) u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1773,(R Z6099 u122 122),Z1773,Z1773⟩,⟨(R u113 Z2953 113),(R Z6965 u105 105),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4202 u20 20) u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u22 Z1100 22) u24 24),(R (R Z5262 u20 20) u84 84),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z2095,(R Z6492 u122 122),Z2095,Z2095⟩,⟨(R u127 Z3253 127),(R Z7149 u74 74),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4548,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1355,Z5653,Z1355,Z1355⟩,⟨(R u113 Z2531 113),Z6718,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3463,(R Z7422 u122 122),Z3463,Z3463⟩⟩,⟨⟨(R Z590 u44 44),(R Z4912 u102 102),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1504,Z5963,Z1504,Z1504⟩,⟨(R Z2750 u118 118),(R (R Z6846 u98 98) u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3682,(R (R (R Z7695 u94 94) u98 98) u118 118),Z3682,Z3682⟩⟩,⟨⟨(R u15 Z760 15),(R Z5129 u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1818,(R Z6139 u74 74),Z1818,Z1818⟩,⟨(R u63 Z3036 63),(R (R Z6991 u94 94) u122 122),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z3881⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R (R Z4239 u20 20) u84 84) u112 112),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R (R Z5283 u20 20) u84 84) u102 102),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R (R Z6532 u94 94) u122 122),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u63 Z3271 63),(R Z7200 u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u88 Z385 88),Z4648,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1392,Z5714,Z1392,Z1392⟩,⟨(R u49 Z2551 49),(R Z6739 u74 74),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3525,(R Z7487 u122 122),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4934 u20 20) u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u22 Z1520 22),Z6000,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u63 Z2820 63),(R (R Z6890 u74 74) u94 94),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3758,(R (R Z7740 u98 98) u122 122),Z3758,Z3758⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5161 u102 102) u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1873,Z6198,Z1873,Z1873⟩,⟨(R Z3095 u44 44),(R Z7038 u74 74),(R Z3095 u44 44),(R Z3095 u44 44)⟩,(R (R Z3984 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4016 u102 102),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5208 u20 20) u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1887,(R Z6212 u105 105),Z1887,Z1887⟩,⟨(R u108 Z3114 108),(R Z7050 u74 74),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4246 u20 20) u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1236,(R (R (R Z5299 u20 20) u84 84) u112 112),Z1236,Z1236⟩,⟨(R u108 (R u106 Z2284 106) 108),(R (R Z6547 u98 98) u105 105),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u127 Z3292 127),Z7224,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4696 u112 112),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1398,(R Z5723 u102 102),Z1398,Z1398⟩,⟨(R u49 Z2596 49),Z6749,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3557,(R (R Z7578 u94 94) u98 98),Z3557,Z3557⟩⟩,⟨⟨(R u79 Z658 79),Z4968,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6020,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 Z2837 127),(R (R Z6899 u74 74) u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3763,(R (R (R Z7757 u98 98) u105 105) u118 118),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4100,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z961,(R (R Z5229 u20 20) u84 84),Z961,Z961⟩,⟨(R (R Z1945 u40 40) u46 46),(R Z6291 u122 122),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u127 Z3164 127),(R Z7095 u74 74),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4380,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1289,Z5471,Z1289,Z1289⟩,⟨(R u110 Z2384 110),(R Z6598 u122 122),(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨Z3351,Z7262,Z3351,Z3351⟩⟩,⟨⟨(R Z481 u42 42),Z4766,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1433,(R Z5775 u112 112),Z1433,Z1433⟩,⟨Z2655,Z6785,Z2655,Z2655⟩,⟨Z3614,(R Z7606 u105 105),Z3614,Z3614⟩⟩,⟨⟨(R u110 Z706 110),Z5030,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6063 u98 98),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6931 u122 122),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3826⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z4160,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R u22 Z1082 22),(R (R Z5247 u20 20) u84 84),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2029,Z6438,Z2029,Z2029⟩,⟨(R u63 Z3234 63),(R (R (R Z7127 u74 74) u94 94) u122 122),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4496,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1305,(R Z5547 u112 112),Z1305,Z1305⟩,⟨(R u49 Z2509 49),(R Z6702 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3433,(R Z7350 u94 94),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z550 79),(R Z4850 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1491,Z5836,Z1491,Z1491⟩,⟨Z2700,(R Z6827 u118 118),Z2700,Z2700⟩,⟨Z3647,Z7657,Z3647,Z3647⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5069 u20 20) u84 84) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1787,(R Z6110 u74 74),Z1787,Z1787⟩,⟨Z2978,(R Z6972 u98 98),Z2978,Z2978⟩,Z3861⟩⟩,⟨⟨⟨Z139,(R (R Z4212 u20 20) u84 84),Z139,Z139⟩,⟨(R u88 Z1158 88),(R (R Z5267 u20 20) u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2108 u42 42),(R Z6499 u94 94),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3258 127),(R (R Z7170 u74 74) u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4581,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1369,Z5661,Z1369,Z1369⟩,⟨(R u113 Z2540 113),Z6723,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3489,(R (R Z7434 u94 94) u98 98),Z3489,Z3489⟩⟩,⟨⟨(R u108 Z609 108),(R (R Z4922 u20 20) u84 84),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u22 Z1509 22),Z5984,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2767,(R Z6861 u118 118),Z2767,Z2767⟩,⟨Z3699,(R Z7709 u94 94),Z3699,Z3699⟩⟩,⟨⟨(R u15 Z765 15),Z5137,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R Z6162 u74 74) u118 118),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u127 Z3057 127),(R (R Z6999 u98 98) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3894⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4054 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z888 u20 20),(R (R (R Z5213 u20 20) u84 84) u102 102),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1894,(R Z6231 u122 122),Z1894,Z1894⟩,⟨(R u63 Z3127 63),(R Z7055 u74 74),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4252 u20 20) u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1259,(R (R Z5304 u20 20) u84 84),Z1259,Z1259⟩,⟨Z2313,(R (R Z6562 u98 98) u118 118),Z2313,Z2313⟩,⟨(R u127 Z3299 127),Z7229,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4733,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1406,(R Z5748 u112 112),Z1406,Z1406⟩,⟨(R u49 Z2610 49),(R Z6754 u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3572,(R Z7585 u94 94),Z3572,Z3572⟩⟩,⟨⟨Z671,(R Z4993 u102 102),Z671,Z671⟩,⟨Z1606,(R Z6026 u122 122),Z1606,Z1606⟩,⟨(R u127 Z2847 127),Z6905,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3769,(R Z7794 u118 118),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4116,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z967 u84 84),(R (R Z5233 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1977,(R Z6308 u94 94),Z1977,Z1977⟩,⟨Z3177,(R Z7104 u74 74),Z3177,Z3177⟩⟩,⟨⟨Z251,(R Z4408 u112 112),Z251,Z251⟩,⟨Z1293,Z5521,Z1293,Z1293⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6608 u105 105),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3380,(R Z7290 u118 118),Z3380,Z3380⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z4773 u20 20) u84 84),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R Z1442 u84 84),(R Z5784 u112 112),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R Z2671 u20 20),(R Z6807 u94 94),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3618,(R (R Z7632 u118 118) u122 122),Z3618,Z3618⟩⟩,⟨⟨(R u15 Z728 15),(R Z5051 u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1725,(R Z6079 u105 105),Z1725,Z1725⟩,⟨Z2912,(R Z6936 u98 98),Z2912,Z2912⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4188,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u22 Z1086 22),(R (R (R Z5254 u20 20) u84 84) u112 112),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u104 Z2075 104),(R Z6452 u94 94),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u63 Z3241 63),(R (R Z7134 u74 74) u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4520 u102 102),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1316,(R (R Z5555 u102 102) u112 112),Z1316,Z1316⟩,⟨(R u49 Z2524 49),(R Z6708 u122 122),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3451,(R Z7354 u98 98),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4872 u102 102) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1495 u94 94),Z5918,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2712 49),(R Z6831 u94 94),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3661,(R Z7685 u118 118),Z3661,Z3661⟩⟩,⟨⟨(R u79 Z751 79),Z5103,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1808,(R (R Z6126 u74 74) u94 94),Z1808,Z1808⟩,⟨(R Z2990 u42 42),(R Z6980 u118 118),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3868⟩⟩,⟨⟨⟨Z150,(R (R (R Z4220 u20 20) u84 84) u102 102),Z150,Z150⟩,⟨Z1174,(R (R Z5274 u20 20) u84 84),Z1174,Z1174⟩,⟨(R Z2214 u44 44),(R (R Z6511 u94 94) u105 105),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3263 127),(R Z7177 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z353,(R Z4604 u102 102),Z353,Z353⟩,⟨Z1376,(R Z5675 u102 102),Z1376,Z1376⟩,⟨(R u49 Z2544 49),(R Z6731 u74 74),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3498,(R Z7444 u98 98),Z3498,Z3498⟩⟩,⟨⟨Z618,(R (R Z4926 u20 20) u84 84),Z618,Z618⟩,⟨Z1513,(R Z5988 u94 94),Z1513,Z1513⟩,⟨(R u22 Z2773 22),(R Z6882 u122 122),(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3719,(R (R (R Z7721 u94 94) u105 105) u118 118),Z3719,Z3719⟩⟩,⟨⟨(R u79 Z785 79),Z5143,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u108 Z1852 108),Z6172,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z3068,Z7013,Z3068,Z3068⟩,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4072,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R Z5220 u20 20) u84 84),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R Z1919 u102 102),Z6248,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z3138 63),(R (R Z7067 u74 74) u122 122),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u1 Z213 1),Z4328,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1265,(R (R (R Z5309 u20 20) u84 84) u112 112),Z1265,Z1265⟩,⟨(R Z2319 u46 46),(R (R Z6567 u98 98) u122 122),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3319,(R Z7245 u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z426 1),(R Z4747 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1415 u20 20),Z5752,(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u113 Z2632 113),(R Z6763 u122 122),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3582,(R Z7589 u98 98),Z3582,Z3582⟩⟩,⟨⟨Z683,Z5009,Z683,Z683⟩,⟨(R Z1631 u24 24),(R Z6032 u74 74),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2855,Z6909,Z2855,Z2855⟩,⟨Z3793,(R (R Z7806 u105 105) u118 118),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4124 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1049,(R (R Z5237 u20 20) u84 84),Z1049,Z1049⟩,⟨(R Z1999 u40 40),(R Z6346 u122 122),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z3190,(R Z7115 u74 74),Z3190,Z3190⟩⟩,⟨⟨Z262,Z4440,Z262,Z262⟩,⟨Z1297,Z5532,Z1297,Z1297⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6626 u122 122),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3399,(R Z7305 u118 118),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4779 u20 20) u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1446 u84 84),(R Z5793 u102 102),(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨Z2681,(R Z6816 u118 118),Z2681,Z2681⟩,⟨Z3633,(R Z7640 u94 94),Z3633,Z3633⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5058 u20 20) u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1737 u42 42),Z6092,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2929 49),(R Z6945 u122 122),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4198 u20 20) u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 Z1096 22),(R (R Z5258 u20 20) u84 84),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),Z6484,(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R u127 Z3250 127),(R Z7142 u74 74),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4536,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R (R Z1339 u74 74) u94 94) u122 122),(R Z5589 u102 102),(R (R (R Z1339 u74 74) u94 94) u122 122),(R (R (R Z1339 u74 74) u94 94) u122 122)⟩,⟨(R u113 Z2528 113),(R Z6713 u74 74),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3456,(R Z7413 u98 98),Z3456,Z3456⟩⟩,⟨⟨Z576,Z4907,Z576,Z576⟩,⟨Z1501,(R Z5959 u74 74),Z1501,Z1501⟩,⟨(R u113 Z2743 113),(R (R Z6838 u94 94) u122 122),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3670,(R (R Z7689 u94 94) u98 98),Z3670,Z3670⟩⟩,⟨⟨(R u79 Z757 79),Z5114,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1814,(R (R Z6132 u74 74) u98 98),Z1814,Z1814⟩,⟨(R u63 Z3023 63),(R Z6984 u94 94),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3878⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4234 u20 20) u84 84),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u88 Z1218 88),(R (R (R Z5279 u20 20) u84 84) u102 102),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2235,(R (R Z6527 u94 94) u118 118),Z2235,Z2235⟩,⟨(R u63 Z3268 63),(R Z7192 u98 98),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4620 u102 102),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1388,(R Z5708 u102 102),Z1388,Z1388⟩,⟨(R u49 Z2548 49),(R Z6736 u74 74),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3506,(R Z7459 u118 118),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4931 u20 20) u84 84),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u22 Z1517 22),Z5996,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u63 Z2811 63),(R Z6886 u74 74),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3735,(R Z7733 u98 98),Z3735,Z3735⟩⟩,⟨⟨(R u79 Z790 79),Z5147,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u104 Z1863 104),(R Z6192 u94 94),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z3086,(R Z7034 u118 118),Z3086,Z3086⟩,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4086 u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z937,(R (R Z5224 u20 20) u84 84),Z937,Z937⟩,⟨Z1930,Z6260,Z1930,Z1930⟩,⟨(R u127 Z3153 127),(R (R Z7072 u74 74) u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4356 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1285,Z5421,Z1285,Z1285⟩,⟨Z2341,(R Z6580 u105 105),Z2341,Z2341⟩,⟨Z3325,(R Z7249 u98 98),Z3325,Z3325⟩⟩,⟨⟨Z460,(R (R Z4751 u20 20) u84 84),Z460,Z460⟩,⟨Z1424,(R Z5758 u102 102),Z1424,Z1424⟩,⟨(R u113 Z2636 113),Z6781,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3593,(R (R Z7596 u98 98) u122 122),Z3593,Z3593⟩⟩,⟨⟨(R Z694 u46 46),(R Z5023 u102 102),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R Z1655 u94 94),Z6039,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2880 u40 40),Z6920,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3800,(R (R Z7840 u105 105) u118 118),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4144,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1072 u86 86),(R (R (R Z5243 u20 20) u84 84) u112 112),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 Z2006 104),(R Z6408 u94 94),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R Z3201 u46 46),(R (R Z7119 u74 74) u94 94),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨Z269,Z4468,Z269,Z269⟩,⟨Z1301,Z5539,Z1301,Z1301⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),(R Z6664 u105 105),(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,⟨Z3417,(R Z7333 u98 98),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4783 u20 20) u84 84),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1465,(R (R Z5812 u102 102) u112 112),Z1465,Z1465⟩,⟨(R Z2696 u84 84),Z6820,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3641,(R Z7644 u98 98),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5062 u20 20) u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1774,(R Z6100 u122 122),Z1774,Z1774⟩,⟨(R u113 Z2956 113),Z6968,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4204 u20 20) u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1129,(R (R Z5263 u20 20) u84 84),Z1129,Z1129⟩,⟨Z2096,(R (R Z6493 u94 94) u98 98),Z2096,Z2096⟩,⟨(R u127 Z3254 127),(R (R Z7150 u74 74) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4552,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1363,(R Z5654 u102 102),Z1363,Z1363⟩,⟨(R u113 Z2532 113),Z6719,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3464,(R Z7423 u94 94),Z3464,Z3464⟩⟩,⟨⟨Z599,(R Z4917 u112 112),Z599,Z599⟩,⟨(R u22 Z1505 22),Z5964,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u22 Z2757 22),(R (R Z6847 u98 98) u122 122),(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3683,(R (R (R Z7696 u94 94) u98 98) u122 122),Z3683,Z3683⟩⟩,⟨⟨(R u15 Z761 15),Z5130,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1821,(R Z6140 u74 74),Z1821,Z1821⟩,⟨(R u63 Z3037 63),(R Z6992 u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3882⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R (R Z4240 u20 20) u84 84) u112 112),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R (R Z5284 u20 20) u84 84) u102 102),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z6534 u98 98),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u63 Z3272 63),Z7215,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4676,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1393,Z5715,Z1393,Z1393⟩,⟨(R u113 Z2571 113),(R Z6740 u74 74),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3528,(R (R Z7488 u118 118) u122 122),Z3528,Z3528⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4935 u20 20) u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6006 u105 105),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 Z2821 63),(R (R Z6891 u74 74) u98 98),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3759,(R (R Z7742 u98 98) u105 105),Z3759,Z3759⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5188 u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1874,Z6200,Z1874,Z1874⟩,⟨(R Z3096 u44 44),(R Z7040 u74 74),(R Z3096 u44 44),(R Z3096 u44 44)⟩,Z3996⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26648 ok26648)
