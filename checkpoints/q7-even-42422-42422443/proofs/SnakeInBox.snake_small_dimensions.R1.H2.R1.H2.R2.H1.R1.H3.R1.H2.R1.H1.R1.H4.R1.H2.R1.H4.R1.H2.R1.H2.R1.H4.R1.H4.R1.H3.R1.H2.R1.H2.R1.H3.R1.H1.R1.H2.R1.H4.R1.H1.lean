import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s28657 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10939990040) (lf 8117540273311982485564) (lf 57349)) (node (lf 1826967) (lf 783709906099617816) (lf 1826967) (lf 1826967)) (node (lf 44535523139655) (lf 1135020364117508174) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846119099) (lf 846751502105542664) (lf 16846119099) (lf 16846119099))) (node (node (lf 9731907719) (lf 1597524) (lf 9731907719) (lf 9731907719)) (node (lf 1053937981793255562) (lf 9298023790048298139676) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 103367511432038939215052822) (lf 122604942393356) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17249050817) (lf 8707836057283482812428) (lf 17249050817) (lf 17249050817))) (node (node (lf 87970662170760) (lf 117660831383638) (lf 87970662170760) (lf 87970662170760)) (node (lf 9076653869361651826838) (lf 123151745450028) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103322218653) (lf 1098969576328912934) (lf 139103322218653) (lf 139103322218653)) (node (lf 3359035) (lf 7748398213060121411620) (lf 3359035) (lf 3359035))) (node (node (lf 119309428007049) (lf 9664593936) (lf 119309428007049) (lf 119309428007049)) (node (lf 581699) (lf 983124) (lf 581699) (lf 581699)) (node (lf 7584210991) (lf 1004423676739420234) (lf 7584210991) (lf 7584210991)) (node (lf 3473761) (lf 9002839863767970807850) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1597579) (lf 819744752848519196) (lf 1062957271447371844) (lf 1597579)) (node (lf 15100813469) (lf 864774698855563288) (lf 15100813469) (lf 15100813469)) (node (lf 1513271053890756686) (lf 9298140915524447191126) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 141304224719069) (lf 666609716033650700) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 5033517067) (lf 981891933365026870) (lf 5033517067) (lf 5033517067)) (node (lf 4094009357) (lf 1008892085954936860) (lf 4094009357) (lf 4094009357)) (node (lf 53332287348761) (lf 105013293219860) (lf 53332287348761) (lf 53332287348761)) (node (lf 3293449) (lf 6789167512429386874900) (lf 3293449) (lf 3293449))) (node (node (lf 1220629) (lf 138551552344176) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550600218) (lf 11677859886) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106390194929471084095471648) (lf 1004423675128807474) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3162439) (lf 7305757420083579682852) (lf 3162439) (lf 3162439))) (node (node (lf 14698111123) (lf 927820693713305616) (lf 14698111123) (lf 14698111123)) (node (lf 47834057990151) (lf 8265006136212335362102) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443662547) (lf 1004423677276291154) (lf 16443662547) (lf 16443662547)) (node (lf 3342709) (lf 8117540267814424346674) (lf 3342709) (lf 3342709)))) (node (node (node (lf 11074084997) (lf 1335340) (lf 8117513257211776352326) (lf 11074084997)) (node (lf 1315075282931302404) (lf 9298140881439586730008) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 981902380672499858) (lf 860278797419986952) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1056863) (lf 747674509326467084) (lf 1056863) (lf 1056863))) (node (node (lf 9731940491) (lf 1135009371618508858) (lf 9731940491) (lf 9731940491)) (node (lf 8781505959233624260750) (lf 14630469676) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 67626072694859) (lf 1004403882979688484) (lf 67626072694859) (lf 67626072694859)) (node (lf 3490077) (lf 7305793440084505690132) (lf 3490077) (lf 3490077))) (node (node (lf 5838675991) (lf 7600761199080276983824) (lf 5838675991) (lf 5838675991)) (node (lf 68723570860061) (lf 8265105211006091182126) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925283) (lf 1004411581708681284) (lf 1925283) (lf 1925283)) (node (lf 3244369) (lf 8707773020082839044132) (lf 3244369) (lf 3244369))) (node (node (lf 121506572230805) (lf 8265123208911926280208) (lf 121506572230805) (lf 121506572230805)) (node (lf 14564237449) (lf 105560633147456) (lf 14564237449) (lf 14564237449)) (node (lf 2007282) (lf 630578719991365640) (lf 2007282) (lf 2007282)) (node (lf 3359103) (lf 8707755016679445807160) (lf 3359103) (lf 3359103)))) (node (node (node (lf 11208302727) (lf 138551552344108) (lf 990907372917112912) (lf 11208302727)) (node (lf 1515687) (lf 105563585773596) (lf 1515687) (lf 1515687)) (node (lf 51133264076821) (lf 972852292678778888) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023615) (lf 7453331359479384997900) (lf 2023615) (lf 2023615))) (node (node (lf 13892706443) (lf 1135020368882270286) (lf 13892706443) (lf 13892706443)) (node (lf 133603213631667) (lf 1135009369000722476) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133398294557) (lf 1062954526426628132) (lf 51133398294557) (lf 51133398294557)) (node (lf 3326247) (lf 9002956945263654748180) (lf 3326247) (lf 3326247))) (node (node (lf 48932092846101) (lf 79172890624016) (lf 48932092846101) (lf 48932092846101)) (node (lf 516151) (lf 12885590080) (lf 516151) (lf 516151)) (node (lf 16846266603) (lf 1099000917779185732) (lf 16846266603) (lf 16846266603)) (node (lf 3277145) (lf 828753596270444582) (lf 3277145) (lf 3277145))) (node (node (lf 778273) (lf 819738698689380376) (lf 778273) (lf 778273)) (node (lf 14832722117) (lf 113257214541902) (lf 14832722117) (lf 14832722117)) (node (lf 13872496543863466033208) (lf 7231862342004387381256) (lf 13872496543863466033208) (lf 13872496543863466033208)) (node (lf 927831143100301328) (lf 882808886426894396) (lf 927831143100301328) (lf 927831143100301328))))) (node (node (node (node (lf 155655) (lf 927848735823216664) (lf 9003074060844199149628) (lf 155655)) (node (lf 2214830105) (lf 117657945423896) (lf 2214830105) (lf 2214830105)) (node (lf 100949364644900102929432590) (lf 1135024762163740756) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727329366077) (lf 7969876220142187741192) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 9731907717) (lf 14631329882) (lf 9731907717) (lf 9731907717)) (node (lf 4094009387) (lf 8265069172313467502620) (lf 4094009387) (lf 4094009387)) (node (lf 118211661586583) (lf 1004421473555382284) (lf 118211661586583) (lf 118211661586583)) (node (lf 3187075) (lf 6789140490831622602772) (lf 3187075) (lf 3187075))) (node (node (lf 5570207763) (lf 119857707090010) (lf 5570207763) (lf 5570207763)) (node (lf 66524816023607) (lf 117655797940268) (lf 66524816023607) (lf 66524816023607)) (node (lf 778331) (lf 1004410480452206634) (lf 778331) (lf 778331)) (node (lf 3375425) (lf 9002776810074652622884) (lf 3375425) (lf 3375425))) (node (node (lf 7969822186296669536392) (lf 819734302656217104) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1630403) (lf 123159932829786) (lf 1630403) (lf 1630403)) (node (lf 16040714415) (lf 122609640030288) (lf 16040714415) (lf 16040714415)) (node (lf 3162467) (lf 846770193803214890) (lf 3162467) (lf 3162467)))) (node (node (node (lf 872488965) (lf 927848736091652124) (lf 9002956971651933814852) (lf 872488965)) (node (lf 12953329809) (lf 8265069170114444247064) (lf 12953329809) (lf 12953329809)) (node (lf 1728595) (lf 117655798153302) (lf 1728595) (lf 1728595)) (node (lf 141304224522429) (lf 6272631652368769122316) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 13624254603) (lf 107214598504502) (lf 13624254603) (lf 13624254603)) (node (lf 59927477723173) (lf 95663149137964) (lf 59927477723173) (lf 59927477723173)) (node (lf 66526426865689) (lf 972882532805312532) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244301) (lf 7231952420594004721684) (lf 3244301) (lf 3244301))) (node (node (lf 10182981044251920580612) (lf 6420151563962208682000) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 138001394393259) (lf 7600923345159537033262) (lf 138001394393259) (lf 138001394393259)) (node (lf 9445746397716005191840) (lf 105015709139000) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3293511) (lf 7969840206738331500580) (lf 3293511) (lf 3293511))) (node (node (lf 1286173) (lf 927820695592353808) (lf 1286173) (lf 1286173)) (node (lf 12027736550504384708614) (lf 963870383332311094) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846315731) (lf 1099000918718709842) (lf 16846315731) (lf 16846315731)) (node (lf 3424633) (lf 7231970454783723536440) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11074183301) (lf 105564055535660) (lf 9003002008747719229510) (lf 11074183301)) (node (lf 10773348923200854310916) (lf 83570937692184) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 51133264076883) (lf 1004403881100640264) (lf 51133264076883) (lf 51133264076883)) (node (lf 115457138689183988937637950) (lf 8707628891700623392780) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10537279629) (lf 113260637093966) (lf 10537279629) (lf 10537279629)) (node (lf 4362461201) (lf 16912449580) (lf 4362461201) (lf 4362461201)) (node (lf 104576584825608357357895706) (lf 891817740586237988) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3522847) (lf 8117450179329202356244) (lf 3522847) (lf 3522847))) (node (node (lf 10268893319) (lf 702640714223419408) (lf 10268893319) (lf 10268893319)) (node (lf 68723570745373) (lf 1008901981559586862) (lf 68723570745373) (lf 68723570745373)) (node (lf 7852630117) (lf 107757508788287) (lf 7852630117) (lf 7852630117)) (node (lf 3195219) (lf 1098968476817162276) (lf 3195219) (lf 3195219))) (node (node (lf 121506840682637) (lf 79172891181072) (lf 121506840682637) (lf 121506840682637)) (node (lf 1663051) (lf 8265105220901695832128) (lf 1663051) (lf 1663051)) (node (lf 8121147495) (lf 6051198663690790535176) (lf 8121147495) (lf 8121147495)) (node (lf 3506559) (lf 9002920936257845018680) (lf 3506559) (lf 3506559)))) (node (node (node (lf 11208417415) (lf 107214061338670) (lf 1098997064119550032) (lf 11208417415)) (node (lf 1351817) (lf 7084369465202851627036) (lf 1351817) (lf 1351817)) (node (lf 64327672045637) (lf 1062972116733624328) (lf 64327672045637) (lf 64327672045637)) (node (lf 2105473) (lf 8707709956493916209164) (lf 2105473) (lf 2105473))) (node (node (lf 7600842263877932630150) (lf 123156241842260) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1089973376620322978) (lf 981890277923356716) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 68725987057693) (lf 1099000915631702052) (lf 68725987057693) (lf 68725987057693)) (node (lf 3244337) (lf 9003001981259928535060) (lf 3244337) (lf 3244337))) (node (node (lf 84628054252200188107210772) (lf 783705505637187600) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1564855) (lf 12885884992) (lf 1564855) (lf 1564855)) (node (lf 16846250187) (lf 122608834707526) (lf 16846250187) (lf 16846250187)) (node (lf 3440987) (lf 7748515307749944885286) (lf 3440987) (lf 3440987))) (node (node (lf 86441664369572614215221262) (lf 963853888912719896) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14832722061) (lf 8265105228598277226574) (lf 14832722061) (lf 14832722061)) (node (lf 8389615707) (lf 6789167505832317108232) (lf 8389615707) (lf 8389615707)) (node (lf 963859940119330832) (lf 9002893916859104002108) (lf 963859940119330832) (lf 963859940119330832))))) (node (node (node (node (lf 1138821) (lf 981891931351760920) (lf 9002902928456405270596) (lf 1138821)) (node (lf 2214797329) (lf 138548666662936) (lf 2214797329) (lf 2214797329)) (node (lf 999912930287337614) (lf 1135026961187029076) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 114852675792889672658288700) (lf 990866690986868744) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10268844169) (lf 1597552) (lf 10268844169) (lf 10268844169)) (node (lf 24741897609229) (lf 85769423847452) (lf 24741897609229) (lf 24741897609229)) (node (lf 9076798002144061571222) (lf 1004392886789505044) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293443) (lf 7969732111551181389844) (lf 3293443) (lf 3293443))) (node (node (lf 12013707411) (lf 123156241973344) (lf 12013707411) (lf 12013707411)) (node (lf 1405189058732695576) (lf 123153356161068) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1827035) (lf 1004423674591936554) (lf 1827035) (lf 1827035)) (node (lf 3522881) (lf 6936804524210208047140) (lf 3522881) (lf 3522881))) (node (node (lf 3959660571) (lf 7600923328666862616592) (lf 3959660571) (lf 3959660571)) (node (lf 1459221260487139394) (lf 15033368672) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 13577380161132323242064) (lf 120952655151184) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3260781) (lf 882798990822244394) (lf 3260781) (lf 3260781)))) (node (node (node (lf 1409392645) (lf 981874339434151964) (lf 8707854102468317904964) (lf 1409392645)) (node (lf 319523) (lf 83570400591896) (lf 319523) (lf 319523)) (node (lf 102158438002440724053245970) (lf 1135030259722092640) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104127525053) (lf 7305649320498383061004) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 7453250302387237781643) (lf 102265520816186) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3154468903) (lf 95665565057068) (lf 3154468903) (lf 3154468903)) (node (lf 15101272279) (lf 1099000914557960212) (lf 15101272279) (lf 15101272279)) (node (lf 3277077) (lf 7748461254658811691028) (lf 3277077) (lf 3277077))) (node (node (lf 702645114753925252) (lf 7600743184681767469072) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9224227824150619963546) (lf 8265006131814288850990) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 876645) (lf 1004423675531460664) (lf 876645) (lf 876645)) (node (lf 3244363) (lf 882795692287361060) (lf 3244363) (lf 3244363))) (node (node (lf 51131384569869) (lf 981863889644453904) (lf 51131384569869) (lf 51131384569869)) (node (lf 14430036103) (lf 9298023806540972556346) (lf 14430036103) (lf 14430036103)) (node (lf 2007157) (lf 1098997069152944216) (lf 2007157) (lf 2007157)) (node (lf 3187075) (lf 882806687403638840) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 10939433004) (lf 7969939306820854759498) (lf 1105927)) (node (lf 10847144912192639614982) (lf 85767544471580) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 51132995625029) (lf 1004413776705437704) (lf 51132995625029) (lf 51132995625029)) (node (lf 2105567) (lf 7231952416195958210572) (lf 2105567) (lf 2105567))) (node (node (lf 3154255887) (lf 981897979403911246) (lf 3154255887) (lf 3154255887)) (node (lf 7583834157) (lf 963870381587218476) (lf 7583834157) (lf 7583834157)) (node (lf 9224371956933029675162) (lf 1004413778584485924) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260709) (lf 7748542319452104507412) (lf 3260709) (lf 3260709))) (node (node (lf 14429642899) (lf 837748699420786704) (lf 14429642899) (lf 14429642899)) (node (lf 139101174472861) (lf 12214501430) (lf 139101174472861) (lf 139101174472861)) (node (lf 7852564517) (lf 945863680263340100) (lf 7852564517) (lf 7852564517)) (node (lf 3490133) (lf 9002956954059747770404) (lf 3490133) (lf 3490133))) (node (node (lf 121508719730829) (lf 7084252369413516525592) (lf 121508719730829) (lf 121508719730829)) (node (lf 12175328519691862294538) (lf 1008911877164236864) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577880279) (lf 7748299118475156291592) (lf 16577880279) (lf 16577880279)) (node (lf 107212047745040) (lf 1098979471933440056) (lf 107212047745040) (lf 107212047745040)))) (node (node (node (lf 1122313) (lf 107214061633582) (lf 8117540285406610391122) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 8264979100320919928860) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102762089264516544363790356) (lf 1004384090159480844) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8658067521) (lf 909804095912099852) (lf 8658067521) (lf 8658067521))) (node (node (lf 5435957261) (lf 13087146068) (lf 5435957261) (lf 5435957261)) (node (lf 1499191) (lf 1135012667535654956) (lf 1499191) (lf 1499191)) (node (lf 12839492374438441861148) (lf 1004410480183771174) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3227955) (lf 7969741127546529169444) (lf 3227955) (lf 3227955))) (node (node (lf 101715094462613) (lf 783705508053106704) (lf 101715094462613) (lf 101715094462613)) (node (lf 96718788228421268288241696) (lf 119860592590926) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1941613) (lf 1004423676470984774) (lf 1941613) (lf 1941613)) (node (lf 3244381) (lf 972868784883367974) (lf 3244381) (lf 3244381))) (node (node (lf 1564833) (lf 83570937135128) (lf 1564833) (lf 1564833)) (node (lf 15906414733) (lf 8265123242996786741326) (lf 15906414733) (lf 15906414733)) (node (lf 16980599027) (lf 7969795155348894924808) (lf 16980599027) (lf 16980599027)) (node (lf 1008895936393117712) (lf 8707773033276978577468) (lf 1008895936393117712) (lf 1008895936393117712))))) (node (node (node (node (lf 1138823) (lf 107212585238552) (lf 9002920942854914785348) (lf 1138823)) (node (lf 6510092321) (lf 864774696976515096) (lf 6510092321) (lf 6510092321)) (node (lf 62128917192783) (lf 8053981268) (lf 62128917192783) (lf 62128917192783)) (node (lf 139105067180253) (lf 8707836055084459556872) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1138699) (lf 878304194132918326) (lf 1138699) (lf 1138699)) (node (lf 59926403964941) (lf 8265105201110486532124) (lf 59926403964941) (lf 59926403964941)) (node (lf 53332287348821) (lf 1004410478975811604) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178761) (lf 6789149498030877360148) (lf 3178761) (lf 3178761))) (node (node (lf 12013756563) (lf 1135030262339436640) (lf 12013756563) (lf 12013756563)) (node (lf 12953526425) (lf 138546787581996) (lf 12953526425) (lf 12953526425)) (node (lf 53332555800657) (lf 891810589130145842) (lf 53332555800657) (lf 53332555800657)) (node (lf 3227973) (lf 7969822192339821985828) (lf 3227973) (lf 3227973))) (node (node (lf 10537361547) (lf 8265006115321614434320) (lf 10537361547) (lf 10537361547)) (node (lf 11953940565910645915652) (lf 16912449656) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8255332403) (lf 134155384815696) (lf 8255332403) (lf 8255332403)) (node (lf 3482023) (lf 9003001993354556440618) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630683653) (lf 107212853608476) (lf 972886377069412422) (lf 4630683653)) (node (lf 1368227) (lf 963853890657894424) (lf 1368227) (lf 1368227)) (node (lf 120410953375891) (lf 860268901815189512) (lf 120410953375891) (lf 120410953375891)) (node (lf 9445872513899808129212) (lf 8117306059743079727116) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 9887652990688889487364) (lf 981891933633462330) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 855780147877691534) (lf 12885426220) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 123159866687640) (lf 1004396186398179364) (lf 123159866687640) (lf 123159866687640)) (node (lf 3490073) (lf 9002839851673342902292) (lf 3490073) (lf 3490073))) (node (node (lf 85771907383428) (lf 684626315713904656) (lf 85771907383428) (lf 85771907383428)) (node (lf 35738222026781) (lf 981880382318870574) (lf 35738222026781) (lf 35738222026781)) (node (lf 942187) (lf 103360469008444) (lf 942187) (lf 942187)) (node (lf 3359055) (lf 8707745998485074772004) (lf 3359055) (lf 3359055))) (node (node (lf 85837127663781805736280076) (lf 1134986279256752144) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13356277897) (lf 8265069192104676802624) (lf 13356277897) (lf 13356277897)) (node (lf 13724918087124272316500) (lf 5460866824533992112136) (lf 13724918087124272316500) (lf 13724918087124272316500)) (node (lf 3416479) (lf 8707746009480191049784) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2617368583) (lf 123158389325868) (lf 9002983996548232970314) (lf 2617368583)) (node (lf 100617059360903) (lf 95667980976156) (lf 100617059360903) (lf 100617059360903)) (node (lf 46734814781461) (lf 945860934235734024) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056415) (lf 8707691942095406694412) (lf 2056415) (lf 2056415))) (node (node (lf 9731956871) (lf 113260637323342) (lf 9731956871) (lf 9731956871)) (node (lf 1466419) (lf 1135007169977434156) (lf 1466419) (lf 1466419)) (node (lf 53332555817045) (lf 1004418176631062564) (lf 53332555817045) (lf 53332555817045)) (node (lf 3211559) (lf 990873288056635412) (lf 3211559) (lf 3211559))) (node (node (lf 1253401) (lf 963849490866208784) (lf 1253401) (lf 1253401)) (node (lf 138551150198940) (lf 138550679928886) (lf 138551150198940) (lf 138551150198940)) (node (lf 7315742763) (lf 990899676537126980) (lf 7315742763) (lf 7315742763)) (node (lf 3490135) (lf 8707854084876131860516) (lf 3490135) (lf 3490135))) (node (node (lf 8117414157133615939724) (lf 702645112806801432) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 13893197963) (lf 1135012667536048192) (lf 13893197963) (lf 13893197963)) (node (lf 66528440393785) (lf 9002677715489687502856) (lf 66528440393785) (lf 66528440393785)) (node (lf 819744752043212816) (lf 8707836081472738623544) (lf 819744752043212816) (lf 819744752043212816)))) (node (node (node (lf 1188963496369373188) (lf 13087752250) (lf 8707854113463434182744) (lf 1188963496369373188)) (node (lf 129204361715851) (lf 8043645193033766928412) (lf 129204361715851) (lf 129204361715851)) (node (lf 48934106587207) (lf 860280996711710732) (lf 48934106587207) (lf 48934106587207)) (node (lf 8657969249) (lf 1062926485121794060) (lf 8657969249) (lf 8657969249))) (node (node (lf 720655664502898824) (lf 1008923975214694486) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 101717107859607) (lf 1008919572671741996) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980353243) (lf 990896932522786854) (lf 16980353243) (lf 16980353243)) (node (lf 3424567) (lf 7231889378995314442276) (lf 3424567) (lf 3424567))) (node (node (lf 119307817394325) (lf 9664364560) (lf 119307817394325) (lf 119307817394325)) (node (lf 9445602264933595545760) (lf 14362001492) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16980484331) (lf 111057050402890) (lf 16980484331) (lf 16980484331)) (node (lf 3318163) (lf 9002983976757023670310) (lf 3318163) (lf 3318163))) (node (node (lf 1564827) (lf 783709903683698712) (lf 1564827) (lf 1564827)) (node (lf 129755929673868) (lf 1008919573745631310) (lf 129755929673868) (lf 129755929673868)) (node (lf 16846315739) (lf 8117396129536604045320) (lf 16846315739) (lf 16846315739)) (node (lf 1135014318145765392) (lf 1062952873400860732) (lf 1135014318145765392) (lf 1135014318145765392)))))) (node (node (node (node (node (lf 90117) (lf 13087473688) (lf 8707836083671761879100) (lf 90117)) (node (lf 1564815) (lf 100065759117336) (lf 1564815) (lf 1564815)) (node (lf 61028331806795) (lf 981902372551442516) (lf 61028331806795) (lf 61028331806795)) (node (lf 2072701) (lf 8707709954294892953608) (lf 2072701) (lf 2072701))) (node (node (lf 10268778631) (lf 14362632278) (lf 10268778631) (lf 10268778631)) (node (lf 1053944578863022218) (lf 927827290783072284) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 119311441748167) (lf 945832893937762316) (lf 119311441748167) (lf 119311441748167)) (node (lf 17248821441) (lf 9002983962463372509196) (lf 17248821441) (lf 17248821441))) (node (node (lf 87970662154376) (lf 1135024766928781398) (lf 87970662154376) (lf 87970662154376)) (node (lf 9076653868811560468630) (lf 7516880940) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353181) (lf 860288695306485802) (lf 16980353181) (lf 16980353181)) (node (lf 3506491) (lf 7969759141945038684196) (lf 3506491) (lf 3506491))) (node (node (lf 6789122479188201341064) (lf 9664659472) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 614467) (lf 16912449620) (lf 614467) (lf 614467)) (node (lf 7449731119) (lf 1098989367538040895) (lf 7449731119) (lf 7449731119)) (node (lf 3490145) (lf 7231970447087142141994) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1335443) (lf 878301993364799516) (lf 1098986069003206724) (lf 1335443)) (node (lf 10805780625) (lf 864774699392434200) (lf 10805780625) (lf 10805780625)) (node (lf 1513262256791076880) (lf 1008923971792142422) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 141304224719037) (lf 7969660049559096819724) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 9597722763) (lf 1008913531129298998) (lf 9597722763) (lf 9597722763)) (node (lf 7315365933) (lf 9298167905236374257692) (lf 7315365933) (lf 7315365933)) (node (lf 66526426882073) (lf 81370236452884) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326217) (lf 8707628896098669903892) (lf 3326217) (lf 3326217))) (node (node (lf 46731190509587) (lf 138551552344184) (lf 46731190509587) (lf 46731190509587)) (node (lf 103916399648939) (lf 11677925422) (lf 103916399648939) (lf 103916399648939)) (node (lf 106390194929471083827036192) (lf 882810542673657912) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3211591) (lf 7453331372673524531236) (lf 3211591) (lf 3211591))) (node (node (lf 12550627467) (lf 7896134284241535614992) (lf 12550627467) (lf 12550627467)) (node (lf 12027736550504854511682) (lf 864791191529979958) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16443662515) (lf 1062972121699680338) (lf 16443662515) (lf 16443662515)) (node (lf 3252619) (lf 8707836078174203740210) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000375941) (lf 1597484) (lf 9002956972751445442630) (lf 10000375941)) (node (lf 1315106069726666786) (lf 1008889886931681304) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 1089988771729391762) (lf 860285394489851912) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1007735) (lf 6789167508031340363788) (lf 1007735) (lf 1007735))) (node (node (lf 10537246859) (lf 1135014320964337722) (lf 10537246859) (lf 10537246859)) (node (lf 4362461229) (lf 15033172012) (lf 4362461229) (lf 4362461229)) (node (lf 67626072629275) (lf 860290893927120932) (lf 67626072629275) (lf 67626072629275)) (node (lf 3522845) (lf 882786896194338836) (lf 3522845) (lf 3522845))) (node (node (lf 5838659591) (lf 702640712344371216) (lf 5838659591) (lf 5838659591)) (node (lf 35738221912093) (lf 963865985285799982) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990851) (lf 909834889686761540) (lf 1990851) (lf 1990851)) (node (lf 3293521) (lf 972867685371740196) (lf 3293521) (lf 3293521))) (node (node (lf 88521223348365) (lf 9298140877041540218896) (lf 88521223348365) (lf 88521223348365)) (node (lf 1613961) (lf 105561170018368) (lf 1613961) (lf 1613961)) (node (lf 16913441010) (lf 7969624018563054534664) (lf 16913441010) (lf 16913441010)) (node (lf 3383707) (lf 9002902921859335503928) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13355786375) (lf 11678277678) (lf 1098993765584617552) (lf 13355786375)) (node (lf 1368201) (lf 10469670940) (lf 1368201) (lf 1368201)) (node (lf 64327403610181) (lf 1004421473286946824) (lf 64327403610181) (lf 64327403610181)) (node (lf 1958111) (lf 846753701128798220) (lf 1958111) (lf 1958111))) (node (node (lf 11745222791) (lf 117660831105108) (lf 11745222791) (lf 11745222791)) (node (lf 133602945163411) (lf 927847081589604396) (lf 133602945163411) (lf 133602945163411)) (node (lf 68725718605853) (lf 1062972118612672548) (lf 68725718605853) (lf 68725718605853)) (node (lf 3162411) (lf 8117540251321749930004) (lf 3162411) (lf 3162411))) (node (node (lf 31338296188937) (lf 1134986279256424464) (lf 31338296188937) (lf 31338296188937)) (node (lf 516143) (lf 119859653066816) (lf 516143) (lf 516143)) (node (lf 15906726091) (lf 909835982755938374) (lf 15906726091) (lf 15906726091)) (node (lf 3342681) (lf 7969822193439333613606) (lf 3342681) (lf 3342681))) (node (node (lf 221207) (lf 864774695634173976) (lf 221207) (lf 221207)) (node (lf 15906463941) (lf 113257751412814) (lf 15906463941) (lf 15906463941)) (node (lf 13872528070710259286072) (lf 738665111048454152) (lf 13872528070710259286072) (lf 13872528070710259286072)) (node (lf 927848735286345744) (lf 7748515319844572790844) (lf 927848735286345744) (lf 927848735286345744))))) (node (node (node (node (lf 155659) (lf 107212584943640) (lf 891820483728162884) (lf 155659)) (node (lf 2214830097) (lf 123155503644696) (lf 2214830097) (lf 2214830097)) (node (lf 113813078204559) (lf 1008926169741606996) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727329235005) (lf 9002893888271801679880) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10268778629) (lf 15033720928) (lf 10268778629) (lf 10268778629)) (node (lf 3020251149) (lf 963856087936303132) (lf 3020251149) (lf 3020251149)) (node (lf 135804116164759) (lf 1004423672578670604) (lf 135804116164759) (lf 135804116164759)) (node (lf 3195139) (lf 6936714443421567451156) (lf 3195139) (lf 3195139))) (node (node (lf 5570453523) (lf 119859854573658) (lf 5570453523) (lf 5570453523)) (node (lf 66524279136281) (lf 1008926169741606956) (lf 66524279136281) (lf 66524279136281)) (node (lf 778327) (lf 891806191083634730) (lf 778327) (lf 778327)) (node (lf 3408193) (lf 6936777502612443775012) (lf 3408193) (lf 3408193))) (node (node (lf 7969822190145161576584) (lf 819734304535265296) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1663171) (lf 14630649946) (lf 1663171) (lf 1663171)) (node (lf 131407344681134) (lf 118760074313808) (lf 131407344681134) (lf 131407344681134)) (node (lf 3309923) (lf 7969840210036866383914) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1409359877) (lf 89620667334684) (lf 8117540277710028996676) (lf 1409359877)) (node (lf 15100813457) (lf 927825093638864920) (lf 15100813457) (lf 15100813457)) (node (lf 50033618231379) (lf 1008926170815397978) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104664527069) (lf 6789140486433576091660) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 11476787339) (lf 1135014320695902262) (lf 11476787339) (lf 11476787339)) (node (lf 59926403915789) (lf 981880382318559276) (lf 59926403915789) (lf 59926403915789)) (node (lf 66526963769369) (lf 1004421474092253204) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260685) (lf 7305739396888977145876) (lf 3260685) (lf 3260685))) (node (node (lf 10182981046450943836164) (lf 83572547584016) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 7010609527555859234970) (lf 864786791604420654) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1153045214564941984) (lf 101161445752888) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3342663) (lf 8117414159328276348964) (lf 3342663) (lf 3342663))) (node (node (lf 33537050976269) (lf 927820696129224720) (lf 33537050976269) (lf 33537050976269)) (node (lf 98531217821735768159698950) (lf 1008906379606097974) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846315699) (lf 990910671653404760) (lf 16846315699) (lf 16846315699)) (node (lf 3449251) (lf 846777890384609336) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221666949) (lf 107215269134380) (lf 9003074066341757288518) (lf 13221666949)) (node (lf 11074289796) (lf 10469343260) (lf 11074289796) (lf 11074289796)) (node (lf 48933972369477) (lf 882810539452432392) (lf 48933972369477) (lf 48933972369477)) (node (lf 2105595) (lf 9002776796880513089548) (lf 2105595) (lf 2105595))) (node (node (lf 10537246853) (lf 113262784577614) (lf 10537246853) (lf 10537246853)) (node (lf 7583834159) (lf 864791188308672556) (lf 7583834159) (lf 7583834159)) (node (lf 121510733439179) (lf 891802892548751396) (lf 121510733439179) (lf 121510733439179)) (node (lf 3178789) (lf 9002893894868871446548) (lf 3178789) (lf 3178789))) (node (node (lf 12282175639) (lf 783705503087034384) (lf 12282175639) (lf 12282175639)) (node (lf 106115557187741) (lf 1008901982096457774) (lf 106115557187741) (lf 106115557187741)) (node (lf 7315693637) (lf 107764957970500) (lf 7315693637) (lf 7315693637)) (node (lf 3227987) (lf 7969939285930133831716) (lf 3227987) (lf 3227987))) (node (node (lf 103914386137229) (lf 1134986279256981520) (lf 103914386137229) (lf 103914386137229)) (node (lf 12175328519692063694914) (lf 963875880890449984) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8121147479) (lf 6789068426640514777096) (lf 8121147479) (lf 8121147479)) (node (lf 878285499884830736) (lf 945857082321141816) (lf 878285499884830736) (lf 878285499884830736)))) (node (node (node (lf 13355901063) (lf 963877534318641198) (lf 1062970465587003472) (lf 13355901063)) (node (lf 1515657) (lf 819740902141902876) (lf 1515657) (lf 1515657)) (node (lf 51132995510293) (lf 1098983321566609416) (lf 51132995510293) (lf 51132995510293)) (node (lf 8658067577) (lf 882782498147827724) (lf 8658067577) (lf 8658067577))) (node (node (lf 1187857) (lf 123158389325908) (lf 1187857) (lf 1187857)) (node (lf 1089971177395601554) (lf 1008911876090232876) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 68725718556701) (lf 860288695038050342) (lf 68725718556701) (lf 68725718556701)) (node (lf 3309873) (lf 9003074038853966594068) (lf 3309873) (lf 3309873))) (node (node (lf 84628054252200188107210760) (lf 7895990169053459496976) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1564847) (lf 138551351017536) (lf 1564847) (lf 1564847)) (node (lf 16846250155) (lf 1004418178912763974) (lf 16846250155) (lf 16846250155)) (node (lf 3490139) (lf 7969876236634862157862) (lf 3490139) (lf 3490139))) (node (node (lf 1319067) (lf 981868287690637336) (lf 1319067) (lf 1319067)) (node (lf 15906463885) (lf 963883577471844430) (lf 15906463885) (lf 15906463885)) (node (lf 8389615675) (lf 6936741458422261956616) (lf 8389615675) (lf 8389615675)) (node (lf 963877532305375248) (lf 891816085681651772) (lf 963877532305375248) (lf 963877532305375248))))) (node (node (node (node (lf 1204357) (lf 1008913529116033048) (lf 909834882237677636) (lf 1204357)) (node (lf 4362346521) (lf 8043600154838469885976) (lf 4362346521) (lf 4362346521)) (node (lf 1071978770998050958) (lf 123152819290196) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 114852675792889672121417788) (lf 1062924286098538504) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10268844169) (lf 16912769148) (lf 10268844169) (lf 10268844169)) (node (lf 59926403964965) (lf 85769960718364) (lf 59926403964965) (lf 59926403964965)) (node (lf 9076798002144061472918) (lf 860278798225293332) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3318163) (lf 8117306064141126238228) (lf 3318163) (lf 3318163))) (node (node (lf 14161191059) (lf 123158389456992) (lf 14161191059) (lf 14161191059)) (node (lf 12953526455) (lf 1135030259721961516) (lf 12953526455) (lf 12953526455)) (node (lf 1827031) (lf 1062954526829281322) (lf 1827031) (lf 1827031)) (node (lf 3547567) (lf 7231952429390097743908) (lf 3547567) (lf 3547567))) (node (node (lf 6107144219) (lf 864770298930003984) (lf 6107144219) (lf 6107144219)) (node (lf 1459212463387459588) (lf 138553498501216) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1990771) (lf 122610311200848) (lf 1990771) (lf 1990771)) (node (lf 3342701) (lf 1062942977796210730) (lf 3342701) (lf 3342701)))) (node (node (node (lf 2483134469) (lf 981891931620196380) (lf 9003002007648207601732) (lf 2483134469)) (node (lf 352291) (lf 83570937462808) (lf 352291) (lf 352291)) (node (lf 102158438020455122562727954) (lf 122608834625599) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9445872513900345131228) (lf 7453223273088327909388) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1155085) (lf 107214866645050) (lf 1155085) (lf 1155085)) (node (lf 96218744414351) (lf 1135002771930857516) (lf 96218744414351) (lf 96218744414351)) (node (lf 123709622509721) (lf 860278799299035172) (lf 123709622509721) (lf 123709622509721)) (node (lf 3293461) (lf 7969822183543728963604) (lf 3293461) (lf 3293461))) (node (node (lf 702645114753925252) (lf 7895891089861657165840) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9224227823600260169882) (lf 864786793483468846) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942181) (lf 882810542942093372) (lf 942181) (lf 942181)) (node (lf 3260747) (lf 7748515306650433257508) (lf 3260747) (lf 3260747))) (node (node (lf 85835946946058649289785356) (lf 1008885487811330064) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 963883583311200390) (lf 927847081992372288) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 68727597867093) (lf 1099000919121363032) (lf 68727597867093) (lf 68727597867093)) (node (lf 3219847) (lf 7748515317645549535288) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1006706695) (lf 13086916652) (lf 8117513259410799607882) (lf 1006706695)) (node (lf 12282355879) (lf 981870486713892892) (lf 12282355879) (lf 12282355879)) (node (lf 64327672045651) (lf 105012487913480) (lf 64327672045651) (lf 64327672045651)) (node (lf 2105535) (lf 7305739392490930634764) (lf 2105535) (lf 2105535))) (node (node (lf 5301739535) (lf 981897981551394894) (lf 5301739535) (lf 5301739535)) (node (lf 7583670289) (lf 981884780365135916) (lf 7583670289) (lf 7583670289)) (node (lf 9224371956933029609626) (lf 105014366961700) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3309861) (lf 9002920916466635718676) (lf 3309861) (lf 3309861))) (node (node (lf 12282159239) (lf 864770297587662864) (lf 12282159239) (lf 12282159239)) (node (lf 105565801365660) (lf 123157516910646) (lf 105565801365660) (lf 105565801365660)) (node (lf 6778560549) (lf 1004418178778546244) (lf 6778560549) (lf 6778560549)) (node (lf 3359063) (lf 8117540260117842952228) (lf 3359063) (lf 3359063))) (node (node (lf 6936696433977169445004) (lf 8043483061248158040088) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 99740291233317385788735498) (lf 1008911877701107776) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577880247) (lf 7969660047360073564168) (lf 16577880247) (lf 16577880247)) (node (lf 878297594512916496) (lf 8707809059874974351416) (lf 878297594512916496) (lf 878297594512916496)))) (node (node (node (lf 9739988966106397196292) (lf 1135014320159031342) (lf 9002984000946279481426) (lf 9739988966106397196292)) (node (lf 90068884532266470469812234) (lf 9297996768450533867548) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 102762974726248130400632852) (lf 860277698176778252) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8658034801) (lf 945832893065330700) (lf 8658034801) (lf 8658034801))) (node (node (lf 5435957257) (lf 13087211604) (lf 5435957257) (lf 5435957257)) (node (lf 31339772796967) (lf 113255335444524) (lf 31339772796967) (lf 31339772796967)) (node (lf 12839492372788973043740) (lf 105014501179430) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3277107) (lf 8707610890496253411364) (lf 3277107) (lf 3277107))) (node (node (lf 119307280507029) (lf 100065222246416) (lf 119307280507029) (lf 119307280507029)) (node (lf 141300197728441) (lf 123159127523406) (lf 141300197728441) (lf 141300197728441)) (node (lf 68727060930605) (lf 1098987168514752575) (lf 68727060930605) (lf 68727060930605)) (node (lf 3277149) (lf 9002956955159259398182) (lf 3277149) (lf 3277149))) (node (node (lf 1826977) (lf 1134990677302935576) (lf 1826977) (lf 1826977)) (node (lf 15906611341) (lf 981897975981359182) (lf 15906611341) (lf 15906611341)) (node (lf 16980599019) (lf 7231952413996934955016) (lf 16980599019) (lf 16980599019)) (node (lf 89619862257680) (lf 9002920938456868274236) (lf 89619862257680) (lf 89619862257680))))) (node (node (node (node (lf 1204359) (lf 1135014318682636312) (lf 945863679390908484) (lf 1204359)) (node (lf 10805813401) (lf 7896071238244798824472) (lf 10805813401) (lf 10805813401)) (node (lf 53331750412305) (lf 138546787516500) (lf 53331750412305) (lf 53331750412305)) (node (lf 139105067180221) (lf 9002983960264349253640) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 2885787659) (lf 927841589735833654) (lf 2885787659) (lf 2885787659)) (node (lf 4094009381) (lf 8265123215508996046876) (lf 4094009381) (lf 4094009381)) (node (lf 66526426882133) (lf 891817739512496148) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211529) (lf 7231871355800711905300) (lf 3211529) (lf 3211529))) (node (node (lf 14161240211) (lf 1135030264486920288) (lf 14161240211) (lf 14161240211)) (node (lf 105565532897432) (lf 105564793733166) (lf 105565532897432) (lf 105565532897432)) (node (lf 106390194929471084095537232) (lf 1004411580500721714) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3260741) (lf 8707691955289546227748) (lf 3260741) (lf 3260741))) (node (node (lf 12550643867) (lf 864770300809052176) (lf 12550643867) (lf 12550643867)) (node (lf 1613957) (lf 7600923349557583544374) (lf 1613957) (lf 1613957)) (node (lf 7718199347) (lf 972892974609006674) (lf 7718199347) (lf 7718199347)) (node (lf 3178869) (lf 9003074050948594499626) (lf 3178869) (lf 3178869)))) (node (node (node (lf 4630814725) (lf 107212853674012) (lf 1062958370958999622) (lf 4630814725)) (node (lf 1400995) (lf 963853891194765336) (lf 1400995) (lf 1400995)) (node (lf 133605092909203) (lf 1004384089891045384) (lf 133605092909203) (lf 133605092909203)) (node (lf 9335178535360133824700) (lf 8707601870102859120652) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 9887652997286160605194) (lf 1008913531397734458) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1071961176664260774) (lf 13825065004) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51133398278219) (lf 860285396368900132) (lf 51133398278219) (lf 51133398278219)) (node (lf 3375389) (lf 846758099175309332) (lf 3375389) (lf 3375389))) (node (node (lf 85772108734596) (lf 684626316250775568) (lf 85772108734596) (lf 85772108734596)) (node (lf 68723839311931) (lf 1008901980485746734) (lf 68723839311931) (lf 68723839311931)) (node (lf 106994141370981130044981282) (lf 122608163618876) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457359) (lf 9002893903664964468772) (lf 3457359) (lf 3457359))) (node (node (lf 85837127663781805736230924) (lf 8265105194513416765456) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1777863) (lf 927847083871420480) (lf 1777863) (lf 1777863)) (node (lf 13724936101522781798484) (lf 6051162634893771505672) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 3441021) (lf 9002893914660080746552) (lf 3441021) (lf 3441021)))) (node (node (node (lf 4765048839) (lf 10939662380) (lf 9003002010946742485066) (lf 4765048839)) (node (lf 819750800901554310) (lf 7084333436405832597532) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 64327135158293) (lf 945830694914506760) (lf 64327135158293) (lf 64327135158293)) (node (lf 2056383) (lf 9002839847275296391180) (lf 2056383) (lf 2056383))) (node (node (lf 11745239183) (lf 113262784806990) (lf 11745239183) (lf 11745239183)) (node (lf 11289920813158002606098) (lf 864793387331960876) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 68725987057755) (lf 972882533879054372) (lf 68725987057755) (lf 68725987057755)) (node (lf 3227943) (lf 1098959680724140052) (lf 3227943) (lf 3227943))) (node (node (lf 31337759301641) (lf 981863889644126224) (lf 31337759301641) (lf 31337759301641)) (node (lf 138551351550108) (lf 105565599039546) (lf 138551351550108) (lf 138551351550108)) (node (lf 8255266891) (lf 1004423676336767044) (lf 8255266891) (lf 8255266891)) (node (lf 3539287) (lf 9003001990056021557284) (lf 3539287) (lf 3539287))) (node (node (lf 8117414155484147122316) (lf 9297861658262689251352) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15772377291) (lf 963883575726997582) (lf 15772377291) (lf 15772377291)) (node (lf 66528305946681) (lf 6272631650169745866760) (lf 66528305946681) (lf 66528305946681)) (node (lf 878301992559493136) (lf 9002983986652628320312) (lf 878301992559493136) (lf 878301992559493136)))) (node (node (node (lf 1188963496839159814) (lf 12886237248) (lf 9003002018643323879512) (lf 1188963496839159814)) (node (lf 129205167022219) (lf 8265006121918684200988) (lf 129205167022219) (lf 129205167022219)) (node (lf 65426780905495) (lf 882810539720867852) (lf 65426780905495) (lf 65426780905495)) (node (lf 8657969217) (lf 1098955282677628940) (lf 8657969217) (lf 8657969217))) (node (node (lf 720655664502898824) (lf 1008923977362178134) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135801968418983) (lf 113257214492716) (lf 135801968418983) (lf 135801968418983)) (node (lf 14832853149) (lf 1004423674323501094) (lf 14832853149) (lf 14832853149)) (node (lf 3506487) (lf 7305676355290286866468) (lf 3506487) (lf 3506487))) (node (node (lf 101715094446217) (lf 117657408552976) (lf 101715094446217) (lf 101715094446217)) (node (lf 1153027620231151776) (lf 14630469716) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16913375466) (lf 122609103142986) (lf 16913375466) (lf 16913375466)) (node (lf 3375457) (lf 9003074048749571244070) (lf 3375457) (lf 3375457))) (node (node (lf 1826971) (lf 7895990173451506008088) (lf 1826971) (lf 1826971)) (node (lf 129757137682572) (lf 1008919574282502222) (lf 129757137682572) (lf 129757137682572)) (node (lf 16846315707) (lf 8707691939896383438856) (lf 16846315707) (lf 16846315707)) (node (lf 878287699444989976) (lf 1098981670956695612) (lf 878287699444989976) (lf 878287699444989976)))))) (node (node (node (node (node (lf 155653) (lf 878301993096364056) (lf 8707854098070271393852) (lf 155653)) (node (lf 1826959) (lf 105563317338136) (lf 1826959) (lf 1826959)) (node (lf 61028331806791) (lf 1008923970718318676) (lf 61028331806791) (lf 61028331806791)) (node (lf 68727732084845) (lf 882780299124572168) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10268778631) (lf 14362894422) (lf 10268778631) (lf 10268778631)) (node (lf 8633913991695749628042) (lf 7896134290838605381660) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 135804250415315) (lf 1004418175020449804) (lf 135804250415315) (lf 135804250415315)) (node (lf 141304157438144) (lf 9003074034455920082956) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1204243) (lf 1008926174237950042) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 8053751852) (lf 1515577) (lf 1515577)) (node (lf 1135030266232520860) (lf 882810541734133802) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3522875) (lf 8117333094534983532580) (lf 3522875) (lf 3522875))) (node (node (lf 7969714099905612644488) (lf 138548129792016) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 680003) (lf 119861129461846) (lf 680003) (lf 680003)) (node (lf 16040943823) (lf 1099000918181838922) (lf 16040943823) (lf 16040943823)) (node (lf 3514795) (lf 7305757423382114566186) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 837759151358033948) (lf 7969939303522319876164) (lf 1597587)) (node (lf 12953329817) (lf 7896134288639582126104) (lf 12953329817) (lf 12953329817)) (node (lf 1513271052884099088) (lf 1008923972329013334) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 141304224653533) (lf 8707529812508821061644) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10403029131) (lf 100066497790006) (lf 10403029131) (lf 10403029131)) (node (lf 7315234829) (lf 11677319212) (lf 7315234829) (lf 7315234829)) (node (lf 66526963769429) (lf 122605479264276) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178765) (lf 9002776801278559600660) (lf 3178765) (lf 3178765))) (node (node (lf 46731190542357) (lf 5756068777307456864272) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001394393267) (lf 138550143057966) (lf 138001394393267) (lf 138001394393267)) (node (lf 1153045214564942040) (lf 1004410481391730744) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3227975) (lf 846766895268331556) (lf 3227975) (lf 3227975))) (node (node (lf 14698111115) (lf 8043708236831480463376) (lf 14698111115) (lf 14698111115)) (node (lf 12027664488512300269574) (lf 8265069186607118663734) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577880275) (lf 1098993765584617535) (lf 16577880275) (lf 16577880275)) (node (lf 3375481) (lf 9003001997752602951730) (lf 3375481) (lf 3375481)))) (node (node (node (lf 11074117765) (lf 100066497314860) (lf 8117540278809540624454) (lf 11074117765)) (node (lf 10773348923200854310916) (lf 1008889887468552216) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1089990970752647314) (lf 860288693024784392) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1007711) (lf 6936741460621285212172) (lf 1007711) (lf 1007711))) (node (node (lf 86321394720901) (lf 1008913531800387648) (lf 86321394720901) (lf 86321394720901)) (node (lf 3154485265) (lf 917548) (lf 3154485265) (lf 3154485265)) (node (lf 104575551798932480008470554) (lf 882810541331480612) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3359007) (lf 7748515297854340235284) (lf 3359007) (lf 3359007))) (node (node (lf 5838921751) (lf 8043483056850111528976) (lf 5838921751) (lf 5838921751)) (node (lf 68723839311917) (lf 963865985822670894) (lf 68723839311917) (lf 68723839311917)) (node (lf 1990819) (lf 909834883244310596) (lf 1990819) (lf 1990819)) (node (lf 3342673) (lf 990882084149657636) (lf 3342673) (lf 3342673))) (node (node (lf 103914654638229) (lf 1008885488885170192) (lf 103914654638229) (lf 103914654638229)) (node (lf 1777801) (lf 1135012667535818816) (lf 1777801) (lf 1777801)) (node (lf 2064629) (lf 8117197971152999383048) (lf 2064629) (lf 2064629)) (node (lf 3408255) (lf 7969903268128231079992) (lf 3408255) (lf 3408255)))) (node (node (node (lf 11208351879) (lf 878301994572759086) (lf 990910671452045392) (lf 11208351879)) (node (lf 12416491657) (lf 10469900316) (lf 12416491657) (lf 12416491657)) (node (lf 48933972254741) (lf 1004423672310235144) (lf 48933972254741) (lf 48933972254741)) (node (lf 1958079) (lf 7969840193544191967244) (lf 1958079) (lf 1958079))) (node (node (lf 13892706439) (lf 119857706909780) (lf 13892706439) (lf 13892706439)) (node (lf 133603213598867) (lf 105558753935404) (lf 133603213598867) (lf 133603213598867)) (node (lf 68725987057749) (lf 1098983323445657636) (lf 68725987057749) (lf 68725987057749)) (node (lf 3244331) (lf 8707836061681529323540) (lf 3244331) (lf 3244331))) (node (node (lf 48932092846089) (lf 95667175669776) (lf 48932092846089) (lf 48932092846089)) (node (lf 1581247) (lf 123158187999296) (lf 1581247) (lf 1581247)) (node (lf 15906726059) (lf 1004413780866187334) (lf 15906726059) (lf 15906726059)) (node (lf 3359067) (lf 8707709970787567370278) (lf 3359067) (lf 3359067))) (node (node (lf 778267) (lf 927825091356885016) (lf 778267) (lf 778267)) (node (lf 13624713357) (lf 1135020364117213262) (lf 13624713357) (lf 13624713357)) (node (lf 13872528070710125068344) (lf 7969732104954111623176) (lf 13872528070710125068344) (lf 13872528070710125068344)) (node (lf 89619862028304) (lf 8117450201319434911804) (lf 89619862028304) (lf 89619862028304))))) (node (node (node (node (lf 77978150488493595035746308) (lf 963859940656201752) (lf 7969885260326791331908) (lf 77978150488493595035746308)) (node (lf 4362346525) (lf 10201464856) (lf 4362346525) (lf 4362346525)) (node (lf 131405532684431) (lf 119854284357716) (lf 131405532684431) (lf 131405532684431)) (node (lf 68726792364093) (lf 945830694042075144) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10268778629) (lf 15033983072) (lf 10268778629) (lf 10268778629)) (node (lf 7315234859) (lf 981870486714220572) (lf 7315234859) (lf 7315234859)) (node (lf 9076798002144061571270) (lf 1099000914021089292) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3219847) (lf 7231862348601457147924) (lf 3219847) (lf 3219847))) (node (node (lf 10134659219) (lf 119859854639194) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023577) (lf 119854821228588) (lf 66524816023577) (lf 66524816023577)) (node (lf 778319) (lf 93464864358442) (lf 778319) (lf 778319)) (node (lf 3440961) (lf 7969795170742057713700) (lf 3440961) (lf 3440961))) (node (node (lf 7969822190145161560200) (lf 819734305072136208) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1728707) (lf 138553095848026) (lf 1728707) (lf 1728707)) (node (lf 7584211053) (lf 118753631862864) (lf 7584211053) (lf 7584211053)) (node (lf 3178861) (lf 8707709972986590625834) (lf 3178861) (lf 3178861)))) (node (node (node (lf 2483101701) (lf 107212853379100) (lf 8707836088069808390212) (lf 2483101701)) (node (lf 15101075617) (lf 9298086838244058185752) (lf 15101075617) (lf 15101075617)) (node (lf 102158438020456222141603906) (lf 9298167939321234718810) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104664527037) (lf 6936714439023520940044) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 11476885643) (lf 927843788759089210) (lf 11476885643) (lf 11476885643)) (node (lf 59927477723149) (lf 1008901980485435436) (lf 59927477723149) (lf 59927477723149)) (node (lf 12691900407449987498068) (lf 1004423673115541524) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3293453) (lf 7453313349478921994260) (lf 3293453) (lf 3293453))) (node (node (lf 86321931657363) (lf 6715299469142098378768) (lf 86321931657363) (lf 86321931657363)) (node (lf 9224227824150620029098) (lf 7896071250339426730030) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1153045214564909216) (lf 972882535221231672) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3162443) (lf 8707709969688055742500) (lf 3162443) (lf 3162443))) (node (node (lf 51129237020685) (lf 9298086833846011674640) (lf 51129237020685) (lf 51129237020685)) (node (lf 14430101703) (lf 8265006138411358617658) (lf 14430101703) (lf 14430101703)) (node (lf 16309182643) (lf 1004423677678944344) (lf 16309182643) (lf 16309182643)) (node (lf 3506553) (lf 8707709980683172020280) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13221798021) (lf 113260637044780) (lf 1062960569982255178) (lf 13221798021)) (node (lf 1368103) (lf 837755296490553372) (lf 1368103) (lf 1368103)) (node (lf 64327403610195) (lf 1004410478170505224) (lf 64327403610195) (lf 64327403610195)) (node (lf 2105591) (lf 801717704855011340) (lf 2105591) (lf 2105591))) (node (node (lf 702640716170477700) (lf 963883580894396494) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7583686673) (lf 927841584031383596) (lf 7583686673) (lf 7583686673)) (node (lf 9224371956933029675210) (lf 1004411579561197604) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195173) (lf 7748524305053594992660) (lf 3195173) (lf 3195173))) (node (node (lf 14429659287) (lf 9664036880) (lf 14429659287) (lf 14429659287)) (node (lf 139101174472891) (lf 95665565597742) (lf 139101174472891) (lf 139101174472891)) (node (lf 7315693605) (lf 107758515519556) (lf 7315693605) (lf 7315693605)) (node (lf 3277139) (lf 8117513238520078680100) (lf 3277139) (lf 3277139))) (node (node (lf 121506572181645) (lf 702645107706527768) (lf 121506572181645) (lf 121506572181645)) (node (lf 12175256455500754599946) (lf 963875881427320896) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8121147447) (lf 7231790284410349322248) (lf 8121147447) (lf 8121147447)) (node (lf 878287698908119056) (lf 972878680488017976) (lf 878287698908119056) (lf 878287698908119056)))) (node (node (node (lf 13356032135) (lf 1008913530592428078) (lf 1098999263142838352) (lf 13356032135)) (node (lf 101166211170440) (lf 7084387479601361141788) (lf 101166211170440) (lf 101166211170440)) (node (lf 64327672045589) (lf 1098953083654496264) (lf 64327672045589) (lf 64327672045589)) (node (lf 8658067569) (lf 8707745985290935238668) (lf 8658067569) (lf 8658067569))) (node (node (lf 1140957193) (lf 7516880931) (lf 1140957193) (lf 1140957193)) (node (lf 1089973376418857106) (lf 105560632983596) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 12839492374438441861204) (lf 860290894061338662) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3162419) (lf 6272640672762163413028) (lf 3162419) (lf 3162419))) (node (node (lf 84628054252200188107194376) (lf 8264925050528321617936) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1581121) (lf 13825114190) (lf 1581121) (lf 1581121)) (node (lf 15772246187) (lf 1004421477447696454) (lf 15772246187) (lf 15772246187)) (node (lf 3539291) (lf 9002893904764476096550) (lf 3539291) (lf 3539291))) (node (node (lf 1319063) (lf 1008889885857513496) (lf 1319063) (lf 1319063)) (node (lf 15906611397) (lf 963883578008715342) (lf 15906611397) (lf 15906611397)) (node (lf 8255332443) (lf 8707628889501600137224) (lf 8255332443) (lf 8255332443)) (node (lf 981874338628845584) (lf 8707755018878469062716) (lf 981874338628845584) (lf 981874338628845584))))) (node (node (node (node (lf 1335429) (lf 89620399128600) (lf 7969903274725300846660) (lf 1335429)) (node (lf 6509830169) (lf 819738702581776408) (lf 6509830169) (lf 6509830169)) (node (lf 1071978770998018190) (lf 123153356161108) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 114852675792886373586534460) (lf 1098953083654373384) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1187977) (lf 16913031292) (lf 1187977) (lf 1187977)) (node (lf 33538124898317) (lf 1134992876326518812) (lf 33538124898317) (lf 33538124898317)) (node (lf 9076798001593970114710) (lf 860288693830090772) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326211) (lf 8707601874500905631764) (lf 3326211) (lf 3326211))) (node (node (lf 12013723795) (lf 123156242038880) (lf 12013723795) (lf 12013723795)) (node (lf 106115288719513) (lf 8053981228) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827023) (lf 882803389875388466) (lf 1827023) (lf 1827023)) (node (lf 3178821) (lf 7305739405685070168100) (lf 3178821) (lf 3178821))) (node (node (lf 6107389979) (lf 7896071233846752313360) (lf 6107389979) (lf 6107389979)) (node (lf 1459221259480481796) (lf 983152) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7852679251) (lf 129749620613200) (lf 7852679251) (lf 7852679251)) (node (lf 3285391) (lf 8117540263416377835562) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630618117) (lf 1008895937198424092) (lf 9003074065242245660740) (lf 4630618117)) (node (lf 417827) (lf 8043744270026546003992) (lf 417827) (lf 417827)) (node (lf 102158438020456222074355730) (lf 860264503768612872) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9445872513900345131196) (lf 738667310071709708) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 24740957921293) (lf 963877535123947578) (lf 24740957921293) (lf 24740957921293)) (node (lf 131403384971431) (lf 12214255660) (lf 131403384971431) (lf 131403384971431)) (node (lf 14564384921) (lf 1004393987374891044) (lf 14564384921) (lf 14564384921)) (node (lf 3326229) (lf 8117396136133673811988) (lf 3326229) (lf 3326229))) (node (node (lf 85772108734610) (lf 8043465042451602014224) (lf 85772108734610) (lf 85772108734610)) (node (lf 1548349) (lf 864786794020339758) (lf 1548349) (lf 1548349)) (node (lf 827459) (lf 1004410481660166204) (lf 827459) (lf 827459)) (node (lf 3293515) (lf 7969876235535350530084) (lf 3293515) (lf 3293515))) (node (node (lf 85837127537679366701088780) (lf 79172354080784) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 14564253893) (lf 7896134310629814681664) (lf 14564253893) (lf 14564253893)) (node (lf 66528306045013) (lf 1062972122370768988) (lf 66528306045013) (lf 66528306045013)) (node (lf 3375485) (lf 7969876246530466807864) (lf 3375485) (lf 3375485)))) (node (node (node (lf 2617319431) (lf 119857706909740) (lf 9002956974950468698186) (lf 2617319431)) (node (lf 11745419399) (lf 1008892084880769052) (lf 11745419399) (lf 11745419399)) (node (lf 51132995624981) (lf 74773166686216) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056439) (lf 828739302619283468) (lf 2056439) (lf 2056439))) (node (node (lf 5301985295) (lf 1008919577168183374) (lf 5301985295) (lf 5301985295)) (node (lf 7583834129) (lf 1008906378532012076) (lf 7583834129) (lf 7583834129)) (node (lf 9224371956382669815962) (lf 90166329475108) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326245) (lf 945837291111841812) (lf 3326245) (lf 3326245))) (node (node (lf 14429642887) (lf 927820693310373904) (lf 14429642887) (lf 14429642887)) (node (lf 138551351550138) (lf 12214730806) (lf 138551351550138) (lf 138551351550138)) (node (lf 6912794663) (lf 972885278027612228) (lf 6912794663) (lf 6912794663)) (node (lf 3408215) (lf 8707836070477622345764) (lf 3408215) (lf 3408215))) (node (node (lf 8117288054694580748428) (lf 8264843990133075312664) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14698537163) (lf 9298167925027583557696) (lf 14698537163) (lf 14698537163)) (node (lf 16577650871) (lf 8117233999950018412552) (lf 16577650871) (lf 16577650871)) (node (lf 10939924496) (lf 9002956965054864048184) (lf 10939924496) (lf 10939924496)))) (node (node (node (lf 9739988966106397196292) (lf 12215148598) (lf 9003002015344788996178) (lf 9739988966106397196292)) (node (lf 102816082649227) (lf 7600923335263932383260) (lf 102816082649227) (lf 102816082649227)) (node (lf 102762974726248130400518164) (lf 1004392886252634124) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8658034785) (lf 972854491232206860) (lf 8658034785) (lf 8658034785))) (node (node (lf 79724190736521) (lf 138551552344148) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104730989123407855638) (lf 963883575726948396) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101305051) (lf 91265841102886) (lf 15101305051) (lf 15101305051)) (node (lf 3309875) (lf 6789167521225479897124) (lf 3309875) (lf 3309875))) (node (node (lf 88520954912905) (lf 105562780467216) (lf 88520954912905) (lf 88520954912905)) (node (lf 869299194305118368) (lf 13825343566) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13429734148749317144620) (lf 1098987168514957382) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3293533) (lf 8117540261217354580006) (lf 3293533) (lf 3293533))) (node (node (lf 1269911) (lf 95667712540696) (lf 1269911) (lf 1269911)) (node (lf 129757137682628) (lf 981897976518230094) (lf 129757137682628) (lf 129757137682628)) (node (lf 16980599003) (lf 828737103596027912) (lf 16980599003) (lf 16980599003)) (node (lf 107212048302096) (lf 972880879511273532) (lf 107212048302096) (lf 107212048302096))))) (node (node (node (node (lf 1204363) (lf 10940022812) (lf 972885277557784644) (lf 1204363)) (node (lf 10805813393) (lf 8043645190834743672856) (lf 10805813393) (lf 10805813393)) (node (lf 62127843434513) (lf 8265123247394833252438) (lf 62127843434513) (lf 62127843434513)) (node (lf 139105067049149) (lf 6051198665889813790732) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 5033271307) (lf 927848737836482614) (lf 5033271307) (lf 5033271307)) (node (lf 3020201997) (lf 981870488190664732) (lf 3020201997) (lf 3020201997)) (node (lf 48934106603545) (lf 1004411578487455764) (lf 48934106603545) (lf 48934106603545)) (node (lf 3227913) (lf 7748380189865518874644) (lf 3227913) (lf 3227913))) (node (node (lf 14161436819) (lf 13087211632) (lf 14161436819) (lf 14161436819)) (node (lf 1531963) (lf 11677630510) (lf 1531963) (lf 1531963)) (node (lf 106389051217826615441096736) (lf 97862910869554) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3293509) (lf 9002839860469435924516) (lf 3293509) (lf 3293509))) (node (node (lf 14698127515) (lf 864770301345923088) (lf 14698127515) (lf 14698127515)) (node (lf 1630279) (lf 864791189650931766) (lf 1630279) (lf 1630279)) (node (lf 16577896691) (lf 1004421478253002834) (lf 16577896691) (lf 16577896691)) (node (lf 3277173) (lf 828760193340211250) (lf 3277173) (lf 3277173)))) (node (node (node (lf 9463472261) (lf 1134996726765027356) (lf 1098987168514834502) (lf 9463472261)) (node (lf 1466531) (lf 8265123213309972791320) (lf 1466531) (lf 1466531)) (node (lf 133605361344659) (lf 860277697908342792) (lf 133605361344659) (lf 133605361344659)) (node (lf 9445872510601273245884) (lf 9002749775282748817420) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 9887652997285959254020) (lf 102265521045562) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1071961176664260750) (lf 688172) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 67626206978123) (lf 1004400584444756004) (lf 67626206978123) (lf 67626206978123)) (node (lf 3391773) (lf 8707709960891962720276) (lf 3391773) (lf 3391773))) (node (node (lf 1237015) (lf 85771570872336) (lf 1237015) (lf 1237015)) (node (lf 33539064438813) (lf 95665028497454) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990891) (lf 1004418178241675324) (lf 1990891) (lf 1990891)) (node (lf 3490127) (lf 891802891542118436) (lf 3490127) (lf 3490127))) (node (node (lf 86322065875085) (lf 963849492611383312) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630345) (lf 927847084408291392) (lf 1630345) (lf 1630345)) (node (lf 16913441010) (lf 6789032397843495747592) (lf 16913441010) (lf 16913441010)) (node (lf 3506557) (lf 891813886658396216) (lf 3506557) (lf 3506557)))) (node (node (node (lf 9597689991) (lf 13087146028) (lf 9003074068540780544074) (lf 9597689991)) (node (lf 1368229) (lf 783712102706954268) (lf 1368229) (lf 1368229)) (node (lf 51133264076869) (lf 1004418174752014344) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023663) (lf 7231970430594467725324) (lf 2023663) (lf 2023663))) (node (node (lf 13892722831) (lf 113262784872526) (lf 13892722831) (lf 13892722831)) (node (lf 11289920815357025861650) (lf 102260219002924) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 53332555816989) (lf 1004421475165995044) (lf 53332555816989) (lf 53332555816989)) (node (lf 3260711) (lf 7969939277134040809492) (lf 3260711) (lf 3260711))) (node (node (lf 31337759285257) (lf 1008885487811002384) (lf 31337759285257) (lf 31337759285257)) (node (lf 532543) (lf 12483231802) (lf 532543) (lf 532543)) (node (lf 7181262891) (lf 1062972120760156228) (lf 7181262891) (lf 7181262891)) (node (lf 3178841) (lf 9003074047650059616292) (lf 3178841) (lf 3178841))) (node (node (lf 8117414157133615890572) (lf 783709901133545496) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 129207314800843) (lf 981897974504915022) (lf 129207314800843) (lf 129207314800843)) (node (lf 13872528070710259515480) (lf 6789140484234552836104) (lf 13872528070710259515480) (lf 13872528070710259515480)) (node (lf 837759150552727568) (lf 9003002001051137835064) (lf 837759150552727568) (lf 837759150552727568)))) (node (node (node (lf 1188963496839159812) (lf 13087801408) (lf 9003074076237361938520) (lf 1188963496839159812)) (node (lf 837765199679471754) (lf 864776897878818844) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 103367511432038939215151174) (lf 1004410478438940684) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8657838145) (lf 7969939272735994298380) (lf 8657838145) (lf 8657838145))) (node (node (lf 79724123619464) (lf 117658683834454) (lf 79724123619464) (lf 79724123619464)) (node (lf 9076653869361651925158) (lf 113257751363628) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980386013) (lf 1062954526560845862) (lf 16980386013) (lf 16980386013)) (node (lf 3277113) (lf 7453250307880231714852) (lf 3277113) (lf 3277113))) (node (node (lf 119307280490633) (lf 119856431841296) (lf 119307280490633) (lf 119307280490633)) (node (lf 1153027620231119008) (lf 15033172052) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1957999) (lf 1004418179181199434) (lf 1957999) (lf 1957999)) (node (lf 3408225) (lf 6936804527508742930474) (lf 3408225) (lf 3408225))) (node (node (lf 1237135) (lf 8264925054926368129048) (lf 1237135) (lf 1237135)) (node (lf 129757137633420) (lf 9298167932724164952142) (lf 129757137633420) (lf 129757137633420)) (node (lf 16846250203) (lf 9002839845076273135624) (lf 16846250203) (lf 16846250203)) (node (lf 89620398571544) (lf 8707809062073997606972) (lf 89620398571544) (lf 89620398571544)))))) (node (node (node (node (node (lf 90119) (lf 878304192119652376) (lf 9003002003250161090620) (lf 90119)) (node (lf 8191210140627507527822) (lf 10201235480) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 100949364644900102929465358) (lf 117655797940308) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727329366109) (lf 7748515291257270468616) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1122439) (lf 14631067738) (lf 1122439) (lf 1122439)) (node (lf 3020251173) (lf 8043708243428550230044) (lf 3020251173) (lf 3020251173)) (node (lf 135804116164807) (lf 972854491702034444) (lf 135804116164807) (lf 135804116164807)) (node (lf 3162371) (lf 6272631656766815633428) (lf 3162371) (lf 3162371))) (node (node (lf 3422724115) (lf 1008926176385433690) (lf 3422724115) (lf 3422724115)) (node (lf 35737953558553) (lf 1008923970718318636) (lf 35737953558553) (lf 35737953558553)) (node (lf 794719) (lf 882798991828877354) (lf 794719) (lf 794719)) (node (lf 3350935) (lf 8707628904894762926116) (lf 3350935) (lf 3350935))) (node (node (lf 7969822190145161576596) (lf 7084369458605781860368) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1614019) (lf 123159664394326) (lf 1614019) (lf 1614019)) (node (lf 16040943791) (lf 115455096930384) (lf 16040943791) (lf 16040943791)) (node (lf 3539297) (lf 7453331375972059414570) (lf 3539297) (lf 3539297)))) (node (node (node (lf 7158066364012550996100) (lf 878304192388087836) (lf 8117513256112264724548) (lf 7158066364012550996100)) (node (lf 15100813465) (lf 8043708241229526974488) (lf 15100813465) (lf 15100813465)) (node (lf 1513271053890756624) (lf 9298167937122211463254) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 141304224653501) (lf 6125057699778824273932) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 11476770955) (lf 107214598438966) (lf 11476770955) (lf 11476770955)) (node (lf 33538124849165) (lf 864786790262095916) (lf 33538124849165) (lf 33538124849165)) (node (lf 53332287332377) (lf 1004418175557320724) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195149) (lf 6789203541226405904404) (lf 3195149) (lf 3195149))) (node (node (lf 10182728842672787832836) (lf 684626311150501904) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 103916399583387) (lf 7084369475098456277038) (lf 103916399583387) (lf 103916399583387)) (node (lf 1013431976714764448) (lf 1004411580903374904) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3260743) (lf 7748479277853414228004) (lf 3260743) (lf 3260743))) (node (node (lf 14698373275) (lf 8265069165716397735952) (lf 14698373275) (lf 14698373275)) (node (lf 12027736546106338197510) (lf 100063075008566) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577880243) (lf 1098993770618060882) (lf 16577880243) (lf 16577880243)) (node (lf 3408249) (lf 9003074055346641010738) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13221601413) (lf 107214597963820) (lf 9002983994349209714758) (lf 13221601413)) (node (lf 1315106069256880132) (lf 9298167903037351002136) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8929206034056095482002) (lf 828737104602660872) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 974943) (lf 765688907835981836) (lf 974943) (lf 974943))) (node (node (lf 9731940485) (lf 105564055928896) (lf 9731940485) (lf 9731940485)) (node (lf 7583686701) (lf 983084) (lf 7583686701) (lf 7583686701)) (node (lf 104576584825608357357961242) (lf 1004410480049553444) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3490079) (lf 7969876226739257507860) (lf 3490079) (lf 3490079))) (node (node (lf 10268893331) (lf 8264843985735028801552) (lf 10268893331) (lf 10268893331)) (node (lf 68723839311901) (lf 981880383795314734) (lf 68723839311901) (lf 68723839311901)) (node (lf 133056612024482) (lf 1004413780731969604) (lf 133056612024482) (lf 133056612024482)) (node (lf 3162451) (lf 1062939679261327396) (lf 3162451) (lf 3162451))) (node (node (lf 121506840682645) (lf 1008885489422041104) (lf 121506840682645) (lf 121506840682645)) (node (lf 118760544960648) (lf 8043744292016778559552) (lf 118760544960648) (lf 118760544960648)) (node (lf 2023543) (lf 8707493781512778776584) (lf 2023543) (lf 2023543)) (node (lf 3441023) (lf 8707773031077955321912) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13355835527) (lf 927848737299611694) (lf 1062968266563715152) (lf 13355835527)) (node (lf 1515685) (lf 10469965852) (lf 1515685) (lf 1515685)) (node (lf 64327403610133) (lf 1062954524547579912) (lf 64327403610133) (lf 64327403610133)) (node (lf 9445859000902036996286) (lf 8117414146134136815628) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 13892968591) (lf 119859854393428) (lf 13892968591) (lf 13892968591)) (node (lf 837769598262853778) (lf 963875879145439276) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53332555767837) (lf 1098968476817285156) (lf 53332555767837) (lf 53332555767837)) (node (lf 3309867) (lf 9002983966861419020308) (lf 3309867) (lf 3309867))) (node (node (lf 84628054144109948558278664) (lf 7600842263873569800208) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1564859) (lf 12885819456) (lf 1564859) (lf 1564859)) (node (lf 16040943787) (lf 108858027147334) (lf 16040943787) (lf 16040943787)) (node (lf 3391835) (lf 882796791798988838) (lf 3391835) (lf 3391835))) (node (node (lf 778263) (lf 83568521216024) (lf 778263) (lf 778263)) (node (lf 15906611403) (lf 8043744299713359953998) (lf 15906611403) (lf 15906611403)) (node (lf 2056315) (lf 8707601867903835865096) (lf 2056315) (lf 2056315)) (node (lf 107212048072720) (lf 8707746011679214305340) (lf 107212048072720) (lf 107212048072720))))) (node (node (node (node (lf 1106053) (lf 963877532842246168) (lf 8117459212916736180292) (lf 1106053)) (node (lf 6509830173) (lf 10201530392) (lf 6509830173) (lf 6509830173)) (node (lf 1071978770998051014) (lf 119854821228628) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 114852675792889672658419804) (lf 972852292208951304) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1122437) (lf 1335408) (lf 1122437) (lf 1122437)) (node (lf 33538124898341) (lf 1008892084881096732) (lf 33538124898341) (lf 33538124898341)) (node (lf 8191327264458147414166) (lf 860277698713649172) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3285391) (lf 7748371182666264117268) (lf 3285391) (lf 3285391))) (node (node (lf 10403094675) (lf 1135026965952036954) (lf 10403094675) (lf 10403094675)) (node (lf 1405158271937331224) (lf 123152819290156) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1843423) (lf 1004418177033715754) (lf 1843423) (lf 1843423)) (node (lf 3506497) (lf 8707664933691781955620) (lf 3506497) (lf 3506497))) (node (node (lf 1269787) (lf 7084387473004291375120) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 15033303136) (lf 1613893) (lf 1613893)) (node (lf 7584194641) (lf 122610042732624) (lf 7584194641) (lf 7584194641)) (node (lf 3244397) (lf 7305793452179133595690) (lf 3244397) (lf 3244397)))) (node (node (node (lf 4630585349) (lf 963877533110681628) (lf 9002983993249698086980) (lf 4630585349)) (node (lf 303139) (lf 1008889885857841176) (lf 303139) (lf 303139)) (node (lf 102157552558725185994768402) (lf 123153356292192) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139104664395965) (lf 7231862344203410636812) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 13624500363) (lf 927848738104918074) (lf 13624500363) (lf 13624500363)) (node (lf 1433647) (lf 95665028186156) (lf 1433647) (lf 1433647)) (node (lf 12691792317210438565912) (lf 1098983322371915796) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3326221) (lf 828743700665794580) (lf 3326221) (lf 3326221))) (node (node (lf 86321931657349) (lf 7084234350616960499728) (lf 86321931657349) (lf 86321931657349)) (node (lf 9224227824150620029082) (lf 8043645202929371578414) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843877) (lf 1004421476508172344) (lf 843877) (lf 843877)) (node (lf 3195211) (lf 9002857874867945439268) (lf 3195211) (lf 3195211))) (node (node (lf 51131384569877) (lf 963849490866536464) (lf 51131384569877) (lf 51131384569877)) (node (lf 13893165191) (lf 864793391090106426) (lf 13893165191) (lf 13893165191)) (node (lf 9224480056519836713138) (lf 1062972122102333528) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3539321) (lf 7305793459875714990136) (lf 3539321) (lf 3539321)))) (node (node (node (lf 7231862348606289805445) (lf 113262784528428) (lf 1098989367538090058) (lf 7231862348606289805445)) (node (lf 10847144907794593103878) (lf 927827290380140572) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933972369429) (lf 909832137216704520) (lf 48933972369429) (lf 48933972369429)) (node (lf 2105583) (lf 6936804511016068513804) (lf 2105583) (lf 2105583))) (node (node (lf 1171471) (lf 963883583041880142) (lf 1171471) (lf 1171471)) (node (lf 4362444817) (lf 100061195714604) (lf 4362444817) (lf 4362444817)) (node (lf 8191345281055680184474) (lf 909832139095752740) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3227941) (lf 9002902902068126203924) (lf 3227941) (lf 3227941))) (node (node (lf 12282159251) (lf 819734300642869264) (lf 12282159251) (lf 12282159251)) (node (lf 139100906021021) (lf 105565330604086) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852564549) (lf 122608700489796) (lf 7852564549) (lf 7852564549)) (node (lf 3424597) (lf 8707809048879858073636) (lf 3424597) (lf 3424597))) (node (node (lf 121508719730837) (lf 6715317487938654404632) (lf 121508719730837) (lf 121508719730837)) (node (lf 12175328513094792527882) (lf 981890279399964736) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7986667575) (lf 666607517010395144) (lf 7986667575) (lf 7986667575)) (node (lf 89619861700624) (lf 1062950674377605176) (lf 89619861700624) (lf 89619861700624)))) (node (node (node (lf 7305658333200028598407) (lf 107214061568046) (lf 1099008059235991632) (lf 7305658333200028598407)) (node (lf 1400875) (lf 8043618171436002656284) (lf 1400875) (lf 1400875)) (node (lf 64327135043605) (lf 1099000913752653832) (lf 64327135043605) (lf 64327135043605)) (node (lf 8658067553) (lf 891789697402585100) (lf 8658067553) (lf 8658067553))) (node (node (lf 44531361882121) (lf 10939662420) (lf 44531361882121) (lf 44531361882121)) (node (lf 8929061901273685835922) (lf 105561169854508) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12839366271999406669852) (lf 882810541465698342) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3195187) (lf 6936723459416915230756) (lf 3195187) (lf 3195187))) (node (node (lf 84122774184073) (lf 783705507516235792) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362575929) (lf 117661569302606) (lf 4362575929) (lf 4362575929)) (node (lf 9224444023324234301610) (lf 990900776048754758) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3178845) (lf 891803991053746214) (lf 3178845) (lf 3178845))) (node (node (lf 1319055) (lf 83570400264216) (lf 1319055) (lf 1319055)) (node (lf 14832672909) (lf 9298122896727891165262) (lf 14832672909) (lf 14832672909)) (node (lf 8255135803) (lf 6789203534629336137736) (lf 8255135803) (lf 8255135803)) (node (lf 981891930814890000) (lf 909830484191166524) (lf 981891930814890000) (lf 981891930814890000))))) (node (node (node (node (lf 1597573) (lf 107212585173016) (lf 8117477227315245695044) (lf 1597573)) (node (lf 6509830161) (lf 7600923333064909127704) (lf 6509830161) (lf 6509830161)) (node (lf 8781650092016033906830) (lf 1135030259721961556) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139105067245805) (lf 9002956938666584981512) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1253513) (lf 837769597188259894) (lf 1253513) (lf 1253513)) (node (lf 59927477723179) (lf 8043744272225569259548) (lf 59927477723179) (lf 59927477723179)) (node (lf 1777753) (lf 882810540257738772) (lf 1777753) (lf 1777753)) (node (lf 3350935) (lf 9002749779680795328532) (lf 3350935) (lf 3350935))) (node (node (lf 14161207443) (lf 123158389522528) (lf 14161207443) (lf 14161207443)) (node (lf 12416639129) (lf 138546787516460) (lf 12416639129) (lf 12416639129)) (node (lf 1843297) (lf 1004410480989077554) (lf 1843297) (lf 1843297)) (node (lf 3195205) (lf 828752496758816804) (lf 3195205) (lf 3195205))) (node (node (lf 10537361555) (lf 8043645186436697161744) (lf 10537361555) (lf 10537361555)) (node (lf 11953940565910645915652) (lf 16912449648) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852679219) (lf 134148203995216) (lf 7852679219) (lf 7852679219)) (node (lf 3457393) (lf 8707836073776157229098) (lf 3457393) (lf 3457393)))) (node (node (node (lf 2483200005) (lf 1008913529384468508) (lf 9002920943954426413126) (lf 2483200005)) (node (lf 1351843) (lf 8265105198911463276568) (lf 1351843) (lf 1351843)) (node (lf 133605361377491) (lf 1004379691844468744) (lf 133605361377491) (lf 133605361377491)) (node (lf 9445872513900345000124) (lf 7969732107153134878732) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 9887580933094851559428) (lf 981886984287633466) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 131403384971407) (lf 12482723884) (lf 131403384971407) (lf 131403384971407)) (node (lf 15101272217) (lf 860280998322323492) (lf 15101272217) (lf 15101272217)) (node (lf 3424537) (lf 8707691946493453205524) (lf 3424537) (lf 3424537))) (node (node (lf 83572884127876) (lf 8264825971336519286800) (lf 83572884127876) (lf 83572884127876)) (node (lf 35738222026797) (lf 9298023799943902789678) (lf 35738222026797) (lf 35738222026797)) (node (lf 876647) (lf 891816086688284732) (lf 876647) (lf 876647)) (node (lf 3342667) (lf 8117450188125295378468) (lf 3342667) (lf 3342667))) (node (node (lf 85837127663781805736280084) (lf 79172890951696) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1630405) (lf 8043708263219759530048) (lf 1630405) (lf 1630405)) (node (lf 13724936103172250681444) (lf 1099000919389798492) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3391869) (lf 8117450199120411656248) (lf 3391869) (lf 3391869)))) (node (node (node (lf 4764803079) (lf 123156241842220) (lf 8117540281008563880010) (lf 4764803079)) (node (lf 12282290311) (lf 85769960390684) (lf 12282290311) (lf 12282290311)) (node (lf 64327135158341) (lf 122604673957896) (lf 64327135158341) (lf 64327135158341)) (node (lf 2056431) (lf 7969822179145682452492) (lf 2056431) (lf 2056431))) (node (node (lf 9731956875) (lf 1008919579315667022) (lf 9731956875) (lf 9731956875)) (node (lf 1369129474180087824) (lf 100063611633708) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 1810525) (lf 122606553006116) (lf 1810525) (lf 1810525)) (node (lf 3162407) (lf 972858889278717972) (lf 3162407) (lf 3162407))) (node (node (lf 14429905047) (lf 79170474704912) (lf 14429905047) (lf 14429905047)) (node (lf 1135012671898730652) (lf 12214796342) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7315742795) (lf 1004421477313478724) (lf 7315742795) (lf 7315742795)) (node (lf 3424599) (lf 9002983975657512042532) (lf 3424599) (lf 3424599))) (node (node (lf 8117414157133615939732) (lf 702645112269930520) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15772278987) (lf 105561170247744) (lf 15772278987) (lf 15772278987)) (node (lf 135805928128694) (lf 8707529810309797806088) (lf 135805928128694) (lf 135805928128694)) (node (lf 13087408144) (lf 8117540271112959230008) (lf 13087408144) (lf 13087408144)))) (node (node (node (lf 1188959098322862084) (lf 13087719478) (lf 9003074072938827055186) (lf 1188959098322862084)) (node (lf 129205167055019) (lf 864776895999770652) (lf 129205167055019) (lf 129205167055019)) (node (lf 1761367) (lf 860278797688422412) (lf 1761367) (lf 1761367)) (node (lf 8658034753) (lf 990868890010124300) (lf 8658034753) (lf 8658034753))) (node (node (lf 88520417976457) (lf 981902379597906006) (lf 88520417976457) (lf 88520417976457)) (node (lf 93696104730989123407757334) (lf 981897974504865836) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103322218715) (lf 972882534013272102) (lf 139103322218715) (lf 139103322218715)) (node (lf 3359031) (lf 6936741473815424745508) (lf 3359031) (lf 3359031))) (node (node (lf 101715631349909) (lf 113259361976336) (lf 101715631349909) (lf 101715631349909)) (node (lf 1153027620231151800) (lf 13825409102) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 13429788191944845590572) (lf 1099000917913403462) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3342685) (lf 8707836071577133973542) (lf 3342685) (lf 3342685))) (node (node (lf 1269903) (lf 7084333434206809341976) (lf 1269903) (lf 1269903)) (node (lf 120959836651660) (lf 9298140911126400680014) (lf 120959836651660) (lf 120959836651660)) (node (lf 16980598971) (lf 7969822176946659196936) (lf 16980598971) (lf 16980598971)) (node (lf 1134996725959720976) (lf 990895278289190972) (lf 1134996725959720976) (lf 1134996725959720976))))) (node (node (node (node (lf 1335435) (lf 13087506460) (lf 990899676335702084) (lf 1335435)) (node (lf 12953329821) (lf 8265006119719660945432) (lf 12953329821) (lf 12953329821)) (node (lf 62128917192721) (lf 981902374564741206) (lf 62128917192721) (lf 62128917192721)) (node (lf 141304224719085) (lf 6789068428839538032652) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 2885804043) (lf 107214598209590) (lf 2885804043) (lf 2885804043)) (node (lf 7315234853) (lf 9298140883638609985564) (lf 7315234853) (lf 7315234853)) (node (lf 66526963769431) (lf 1004413777510744084) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260681) (lf 9002758786880050085908) (lf 3260681) (lf 3260681))) (node (node (lf 7748434236364146507923) (lf 138549404860528) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33539064487979) (lf 123156980039726) (lf 33539064487979) (lf 33539064487979)) (node (lf 106390194929471084095537184) (lf 122607492530226) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3342661) (lf 7231970443788607258660) (lf 3342661) (lf 3342661))) (node (node (lf 12550627475) (lf 9298023783451228373008) (lf 12550627475) (lf 12550627475)) (node (lf 56630687948871) (lf 8043645207327418089526) (lf 56630687948871) (lf 56630687948871)) (node (lf 16846332147) (lf 990907373118521426) (lf 16846332147) (lf 16846332147)) (node (lf 3309941) (lf 882803388868755506) (lf 3309941) (lf 3309941)))) (node (node (node (lf 10000343173) (lf 1135014318951071772) (lf 7969939304621831503942) (lf 10000343173)) (node (lf 1351717) (lf 981868289167409176) (lf 1351717) (lf 1351717)) (node (lf 1089990970954113218) (lf 1004392885984198664) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1056887) (lf 6936723446222775697420) (lf 1056887) (lf 1056887))) (node (node (lf 86321394720907) (lf 107214866874426) (lf 86321394720907) (lf 86321394720907)) (node (lf 1071961176664227982) (lf 14362001452) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51133398212635) (lf 860288694903832612) (lf 51133398212635) (lf 51133398212635)) (node (lf 3440925) (lf 9002857866071852417044) (lf 3440925) (lf 3440925))) (node (node (lf 3691192343) (lf 7084252365015470014480) (lf 3691192343) (lf 3691192343)) (node (lf 68723570860077) (lf 95665565368366) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925315) (lf 1004423675799896124) (lf 1925315) (lf 1925315)) (node (lf 3211601) (lf 8707755005684329529380) (lf 3211601) (lf 3211601))) (node (node (lf 103914386186389) (lf 963849493148254224) (lf 103914386186389) (lf 103914386186389)) (node (lf 1777861) (lf 1008911876090396736) (lf 1777861) (lf 1777861)) (node (lf 16913441010) (lf 6936606350433440595976) (lf 16913441010) (lf 16913441010)) (node (lf 3539325) (lf 7969885253729721565240) (lf 3539325) (lf 3539325)))) (node (node (node (lf 10134560903) (lf 138549404860460) (lf 972892974139195472) (lf 10134560903)) (node (lf 12416508041) (lf 783712104586002460) (lf 12416508041) (lf 12416508041)) (node (lf 64327672078421) (lf 972882532000006152) (lf 64327672078421) (lf 64327672078421)) (node (lf 2023647) (lf 7305757406889440149516) (lf 2023647) (lf 2023647))) (node (node (lf 11745222795) (lf 1135020366734786638) (lf 11745222795) (lf 11745222795)) (node (lf 102816619585683) (lf 1008908577555300396) (lf 102816619585683) (lf 102816619585683)) (node (lf 68725718605909) (lf 1004423674189283364) (lf 68725718605909) (lf 68725718605909)) (node (lf 3309863) (lf 8117513229723985657876) (lf 3309863) (lf 3309863))) (node (node (lf 48929945329673) (lf 79172353753104) (lf 48929945329673) (lf 48929945329673)) (node (lf 516155) (lf 138550948364346) (lf 516155) (lf 516155)) (node (lf 16040960235) (lf 1098986069003329604) (lf 16040960235) (lf 16040960235)) (node (lf 3211609) (lf 6936741474914936373286) (lf 3211609) (lf 3211609))) (node (node (lf 270359) (lf 10200907800) (lf 270359) (lf 270359)) (node (lf 8634058124478159274122) (lf 1008919572671791182) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 113643749955258445950812216) (lf 6936714436824497684488) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 878304191582781456) (lf 9003074058645175894072) (lf 878304191582781456) (lf 878304191582781456)))) (node (node (node (lf 9731907719) (lf 1335380) (lf 9003074078436385194076) (lf 9731907719)) (node (lf 1053944579064422562) (lf 864776898415689756) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 103367511432038939215151126) (lf 76972189941772) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17249050849) (lf 9002956940865608237068) (lf 17249050849) (lf 17249050849))) (node (node (lf 87970662170764) (lf 117660831318102) (lf 87970662170764) (lf 87970662170764)) (node (lf 9076653869361651925142) (lf 119852807913516) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101304989) (lf 1098983323579875366) (lf 15101304989) (lf 15101304989)) (node (lf 3326265) (lf 765702101975515172) (lf 3326265) (lf 3326265))) (node (node (lf 119309428007061) (lf 123154966773776) (lf 119309428007061) (lf 119309428007061)) (node (lf 565315) (lf 917588) (lf 565315) (lf 565315)) (node (lf 7584211023) (lf 1004421477716131914) (lf 7584211023) (lf 7584211023)) (node (lf 3440993) (lf 7969822195638356869162) (lf 3440993) (lf 3440993))) (node (node (lf 1564823) (lf 783709905562746904) (lf 1564823) (lf 1564823)) (node (lf 1695823) (lf 113257751642190) (lf 1695823) (lf 1695823)) (node (lf 16846250171) (lf 7231970428395444469768) (lf 16846250171) (lf 16846250171)) (node (lf 107212584615960) (lf 9002956967253887303740) (lf 107212584615960) (lf 107212584615960)))))))
set_option maxRecDepth 524288 in
private def p28657 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xba2176c23d05d90a1611d828487670e241d94445871a1112246c5130919123e289848e86ef0d941bb437986ca0de21bac36506e914a6287852889ab144426a44d18a221342267c511099d134e28884d28a4f143c29345258a1e1492295c50f0a5546461c49190a2bf0e348af514b8476452a894c21f2251431e28990c6a1eb08f487a50d386d2434a8cec16923371dfc35bc7ab0d6d1d663c287588df31eac37c519981b6465e1118100a32b16e41cb871d0f3d3db60838f729d373a6c7b65193843e0dea8c8c06d0765463e07180df004d0e5e1bf83969ed3141c33e851e9d3b3a74226846708c63b1274ece9d08b6115c7634e9d9dba11bc8124443871a110a74dce9b1d3a11bc7b44e9b88b6115c74d518d832206da8c5c45b204d462633a850b230610ac3b287670f861ee43bd87552262077c23f51878cea12942739177041e46163c381b70d871c4c3615183832a17bc21584c6a303024c7a6c22303050cb62fb832c9e6f3d347998e8d08aa3cda291c5070a4545fe25484a5093628da8bec20f09ce45ee2838675226217748bcc77f0f531eac3d451778a0e083c273851ea2eb3b2c817844f205145ce774903308b241d2899c64d0caa18ca7b9c37f007204a48998396888716b42214f6d9d3e3dcc22c8f6c9d7f3afc7ff84591fd145c611384b7030d110e08e8442a2df064c21584c4a2db0e2c2b68546a2d7143c25b82270cfe14a2197c367065d45a60f581f50305459e0f98201030545960898444a2c3458466f51638a26143c25c516199b2112466e515f8a22144c21f42db846a0b6a8aec21b0305456e1668b34a2b30e340898442a2af17dc1974f4d9e9a3a3c2288e929e9b11ac22c8f4ca2ab1a041bc5153871a110a350c7790d414546111818aa023404480c840120450cc61b38330a29f0d9c2fb8330a29b066c0ec514b8ada02bc14142bf86d60afa8a4c365043e0dd28a3c2bb228b161c2a3439386fe0e4a8a1c233013609ca7bfcf7f02ca057c70f4f7f9cae0574711437d8d060df26f4c0f101e636f25abcde91d42057c7bf4a0f941e450c5a7830d16ad450e183830b16d1283e5078a03061228128a0c66d0c2144fe0a684908d270e0c2ae8693227144f601a8398a27707ac0fa8184a27308cc0508272849708dc12543998a960e6238ec7790e3944de0f581f503151ace3bc86b28497011412551358c5e1712899c71f0d6b1c1c35a5131894a147a897c6830a5544b6341822d06f544ae06d80fea2530d44893c68106f544963388370a247141c33c841f0a4144861bf854b0729447e04d90e2a15f1524857511d8712145428983b2a23708ac881452d8d0614b2376c0a104e1040e3d886ec81fb040c0f780fc8a5b143c116852ca233037407d5117a22e15442a69034a22f3ce42a48f3a831b0634810854f20dd06362a4854b204506260c481ed0319111e08e844685eb0d8417a5115805e0e5403a91138d361c5a888c02f0729443e1c4806701ce0eca171c027029e0b8c17f510d83e2080c07d510b8efa1af63dc86bca2130894883c14d031517ce255813a8be317cc2f88546a20b08a4881c0db020144061b2837ca1ff0e24114810100ce03741d944138a2a039c20950fd8e1e1e0e3c28782a1f708a408050f980861e6c01350f78296089418a818aa1eb16b408e82ea83bb16742a341db83b607ac0ee412b88de041c09550f38aaa016c1d450f1848a43be03b90ed8d9a1a6e3d9869aa1d7072c09c50e981da02e2873c78f0d9d43963038576a1c700a407780b8a1c31a2438a50df8a761e343d88788a1bb181c23685ba849308bc01982ab0491436e2ab8574a1b303340de81c3040d1e3e3d1878ea1af0ac47bf50d5835204ca347c68f0f3a16ea869c5d502ae0bfa396c72d0f621c52868c0ed1bed05d639687b10d9505be0ba816f040d433e2a7803908de0e62866c5ab0c020bb2865c45b021204aa864c5510491431e2ea81570921431610781e90a3e1b143e1877aa1871b44358c7950d6143060a085cb02d6178c85fc6b90f0a1eb285ec1ef03da0afc32e830082770d8409f85cd05ee178c37b87c30f4904d609d80130269371e85e829f053a371a85ecdbb054a379a85dc0a7019942e6287852ca16f155c2bb50b582ca176c49d479b821e0434103463d8dda1ec43cd44138b12104a15ec36b057918ee31d864b0c79425e11e90968dc3145420946978d2e1b82394c7790e511c863d8872c8d131a2439050b387e23d1a371c7b10dc542c6346872ea15f18242bb474d829a081a37fc6970dfd1c8e347874c8de71a3c379468d8d1a1c8a373c7310f461d2a349c3cf0d261b9a39ac5770e5a1ec43c646d98f661b6215cc36b05711bc61db8e6e8d271a4c39a46d78f621b5a372c6f10f461b92856c237049542ae0898138a15305440aa8026829f054c0a78026828f05240a3802686f70d941bd50a78a220f5420950a58696087c1bd50a382220baa850c07f0112009a724c29f053a0a1c724509f9eaa0a9471b509d9eba0a9471e509b894e28ee2528499147542664db89b3093e26ba84bc1110b460baa84ac1ed03ea0762849c21b0296062a848c1ef03ee0762122c22f0489423e329864b03360cba846c6530ca2422e0328069040d422616582d512e1421e0218138a10b0dfc2328392a10715142a18087011e009a840c21906e1) (ReplayFast.packedGroup 6 0x48748824041a3fa1efc020921b16d32da49168ac6973314f42e04a67850209f42b691de80832e6453387bf00822b1c1a48ff709d22e448968b69245b0b445ca404194ce47f43df8ac7069201041f98ff9053e092c792404181fa398c14e8f25008242b2915c2931f1148a68a583f4a44f1d9c3be522596d2260c16a8b94a44707bc1bd52218ea61dec291521f832e0664013521d84be0afa90dc229224d466e0ce81d8a29f066c8a7416da33605b23c9c6af0f2548662e88666a42f160c20345a78b4e199a90ac0492159484e32782bea4231c3c907c7830a45483601a80bca41717fc19852098d0e1b2c122520789d219bc2905205832217ac19052038aca09fa8ffc29d1c8d1d36289874ca3cf1e74385512b825e04b401345018cfe14023dfd12b0f7e13fc1108b9523f6260c06487b123ce2da28f6c68323e1448e27f82210f611efe5ca912b0f7e0d445c0cb6905a22b1a3dfc7bf22562d7606491dc8f7f2e645ca8b9113061efc895833506962b1c5ae85730bd62e04891517b8a46466c0b551238cf245ec891512b972a2b1c1688b6923fe47f4114910123da0d341638b2301b60404895825f0182480615c82bf0b0e0a0a8ffcac723da1a041688b68a38713f433f91c2a3fb260c8fdcb9505a62b1a8fcc55300760e4412391f78daa1c7a8fac1fd0305473e33f91cea3db0d6c56391ed172947ce30084d4a3e3089418c9100a3df02548ed51ed85a6260c1638b2323d7025488251e98122088c07c51e781fe036c1658b22a3c717ec8f151e581b204028f1c19f05ca0cca35fc6bf0d6e05a28f0c7650d75477e0d384d28f7f0b545b446c38d861efa8eec09501f9476e06e8100a3b306542f78320a3af07bc0fe8184a3ab052c18051d38126465a8e8c3bd0201473e11591a68a030884280852aa39b15c41fe51cb83ee03ea264c5e90991472638387bca38f0f5426951c58a9a0aac12490e70aed470e116852aa3830f5420951bf81ba46f606480fea377069c30084d2a3730eb420851b7824a06da8dac65d092546ce06d82bca363442c0dc51afa1fa14828d6c191037146ae2fa84d2a35308ac29551a789fa14aa8d2c6b90e1d468e0c985e90856131a8d0c5890579467e391871aa32b17a426351898f3a19228c1c1fd031545f628f917b8c2645d63ce877c86fb0d941be516f896e451e11390b8a263088427f852a8d8f1b243bd405f843e440202ec05d00be081a348c6910d8d44be1129100a24b07a43c5511f8a9e46525c0c4e5170144561d68492a22342ec06680df057143c608e85ad05d94396007801b0271437605980fca1b3010c86c42e386d20b8a862c507218943262e59188a18312948bd50bd86d6451a842c37f2229420601690f08f93128c86047c7894a45f23e2ce9d22e91f0e284916e8f8319d4898413b861604ea3dcc54921b91ede2a490e48be70c2c2f947b38a12460a349c0a10d251ec6287912e8f5708e42f847a386ba44921ccc37f07311e661bf91108ddb157437647858532447a3bcc1f121791dae01b90c8825700e40954241845e0902139c23304e509c6119827087a70e0c1e945218a0e14821d1c38107450ea61c083a885ef0d8417b425184620942127c231049d0f3e1c183ce848f08bc1234243845e090a16ec23505b91c4e1ae908086e30d741b8439586fe0e52218c03921090e461bf8390870b0e1421843a587020e921d3c381074d0eae1c083aa885b0e142164435870a10d2217c385085d131628484c48993142426444078a1a101a362c7130d891c4638987108e0b1c4c38241e98f0a07a23a8c7850ea11b063c286c08e7b1e1439e47078f0a1daa35cc7850d710036383800c8dab1c1c36a46af8e0e1aba351c7070d451a463bc86908eeb1de43ba47438ef21d0a356c7790d591e5e3cc87968e771e6439d474f8f561d3a3abc7ab0ead1e763dc87b68ecf1ee43b346c98f861b2234ac7c30d291d963e187648ea71f0c3a947398f861ce2380c7c30e011bde3e186f68f2b1e543ce47738f2a1dca3b0c7950ec11bf63ca86fc8ee31e8c3b847418f461d02398c7a30e611ba63d186e88d531e8c354475f8f661d7a39fc7b30e7d14ee3d8853a8d0f1ec434347478f621d1a324c7c50c911e2e3e486488f131f1c32446c98f82192229dc7890a751b1e3c5853a83d31b1c0f446c58d9207a234ac6c503d1003634a800c8d231a44006468b8d160032343c68700190c861af8320898f1424263447d8a1611f223fc50b08fd120628584808813143420443cd87060f321e8c38307a10f2e1c183ca88670e14219451f8a0e147a28dc5070a351476283851c9ed308647b4432d86ce0cb28aac36522a90df6116837ca27f144c89f516d847645b28abc36722ad45961c69164a247085c89151398aba44e2895c2292255111e2d68446a19f0dfc86742498a9a0922866c23d219943ce1c090f285770dac15d42c186d60b0220bc515082d09f611d827c850308ec140427f847609fa266c51109990f7e1c583dea14708f485144118a2a1042207c515081d105628a841485fb0da417e430186d20c02181c369060510fe1c6843e86670d9c199432b86ce0caa12dc23904b50a0e11d828285cf08f417342eb847a0baa220c38d0881125628984948927144c24944918a26124217fc36905fd42961b390a485df08f417742e9847a)) (q (ReplayFast.packedGroup 6 0x91c36986a100ee01e4694816501e6362a329c23f04c6317c1308c450bb64b0433282030ca607c420a810121722ffc6294c7382ca4a3261ec0bb047e0da41b5825b00360144007826104c6097496081ff0cca080c32981f1197e30f466283bf0316336c2ed8133082a334c080913117fd30f661e854f1b4e0e5438f86a300ee03cc66940bb86d208fc1b5826303e209840ff825b001e02ec1df818b25b502ee639823f06d20dac12d801b001e0984131825d198a312c0168d0504821b4c3568d2318960d9409c81a9017631ec0e58d3306de2ae205dc0ed1a8602ea639c23f04c609746d392b306d208fc1b5825d04c6369c12d805104c2080c0f88365187a32fc6728cb701f24bbc63980770d461c7c3cc854b19c21d0c661836f0542254a65bc369047e0dac12e90971976096c00d800f196e43ac6614cb7847e098c12e8c3d258233241308cbf06ce199410181f106ca0dbc20a8cd3020203cc4c78991063e100465b92d1199d369e01d802f1879341614392bd1a09324e1b3836919260bbc2d18da6a54b0da413181ff03e209840c192a4a5e3444c1cb4d438136027468292d11a854bbe0768c72a5db00bc1cb911300ed340e14392bd1a0534a60798d28a5d70c2c1868aca993701dc03e805702ba326a95ec36706d20dac95e827ca5d3050493692e7a17e05a2972c2d5059a2caa7b6c46f1ed94b8e02b8078a51700dc0ae928aa5c314f42df52df8b42456296ec00f25b7006c09b52d98c5a170a96bc05725ab057403c52d3813602e2968c36706d615b40578284a59f1d643c552cda5421ee2907c55d079d323e016802b191d1bee90786faa59712ac60e52c98e461c9a963d0ed00f1271e25184ab137526fe4df893b0942271a962d0ed04894b0e28680d503d124b64968309125d4b061b4836b257f01b412d4db19b62317c6548d2d19b6057494652bd8032096a95dc6cb0da61b3c39086ad0f1e0f3c05c841d0ae94ae62a992b5807633ba955c16500f133ae04e8cea87a302842ae83d099fb027405e4cefa556091235cc6fb0d7205a2675c6d30d5a02f2659c5a10b79324e1b38369023a16b417740058006001413986e505b931de577830715ad31061b3836b240508fe95a823f1966092c63b823f196633f411f8cb304d233bc6758c9303fe080c0f88c41030603e40ae892aa56f16cc02052b5847e48546594cff813602f267ec0ed04d2310267bc36f062133ce18f8559228533be11f8267196533b635486ce847f4ad467783bf047e0dac1b2865b96c22c741658b7e847f4ad4677823f04d63104016865b0da6091c12085510a9a0a6c67f8cfd19da1d0e31685c48cb733dc1358c410e86196c67e8cf30082163c07984a5084d4ad611f826b188200b4959c55325634aac12352af8b421702955c6d30e3a0e52886c62b0b8933e631585c28cb7310432d865303e207e41f683f107c633e463b8cf3221a14ac26980ef12fe25f426c8978a54f029c13e50c3806e04a48618246847f4a9c0ff81f1047e025c0c1423fa54e08fc955817d04d94ab62419158a55707fc0f892a9812e062a1c2c59b02160e12953cceb06d24a961b28a0ea547044c09b52a18f2a1b4293ec4a324f94a7e1af85eb0d914a7637b8708a53700ec1c891f704894a6611d8239057516ae21d84948b4f16ac2d352978bd6184a94ac03704814a4e0f786e0a42f035490b4185829a0612923c21701a6491c2915291819208740ec528f844a0dd2946c02d0aa24a2e03c90ed048d4a268898392a50f069c30084d0a47f19bc91f528581ae03640135283844e469e33f91a68f6308b43d85281844214a293fc22b21710bde2e7814505ed49f60a085cb08fd49ee2a98396a1f3029c11d90f8a4f3138c2708c16a363083c0c984dd2362147a93bc30b027e173417b5275854a0a7c71552739cb20a7478d509f894612a46024e81a13e0a7c14e8e80a4e315cc30a526f82ae12528bdc21522f5276e26d89da82d708540b5526d8b96177a568c13f02822b42935c19703a549a608d8117040d45062f484df2281499e1b3819b040d49960ce83db09a5498e5f1841b136d498606480fc97ff498461789c908362ffa930d261083e10745fd5261938e10644d5525f8b12039c20a5259a4b22c5291bc145246d497600890aca4b7029c92a52599622107c4b05257812a040292ac5650501453e1a7914ea4a7066c8ab52518b461702927c03d019948e62c49238a49b0ae40fe8302a49715ac14146bf8bd2184a0ddc6bf0375492632a85d30baa45642685247880e1cee39d8780a483139410a9240a48b055c2495243829a124a920c4a7247f147c8ba8610a47b463c15f523b871a0e2c267523981ce0afa91bc5cf05e948d600d8130a4670f54325864f09a648c60fb86e0a45f0c4c880864d0c9e2e42916c17f0269487602190baa3f71b0c30851e1808603328d0d1e103712e560fb84d29703094c15d82b90cba2e025c8c253057e2e060fe830096ef039c8d0498381721abc38f47bf8e3e0e52020cb95170247ec4c180410f7e08a4896837b1722193c20c8b7723a303748e88414a233032488c51fd875a105202ec03f00ba009a8efc3ad081d471e8ba851e96d307dc0804b238bea471a563c3af082105b610784a7024a05b48bb404196d247f4020821d0f7e0dd41bd8b950c9e2b1c1638b2301b6) (ReplayFast.packedGroup 6 0x4992903c20f240d2c8e27c8b22a27b0dfc89e46ed84661bb2389c67d0e254cd614d82871f114cce2a78396a663480413e532f8092073c09c532d8a8a150c85480270762124a995c79b02710f661ec80e1082149162ea924493b712944ed42f58b9a0bd2994c0a701460af2993c5210e761022992c465140d4c8e0ce84d0a6430884293531f8abe151a98ec4fb08894c6e0338206a633095c1805317a62e03cc0788dc2a62f383c0768e74a62b145406e8206a627084c0b4509b84720e242f8480f89ba147a406c80d101e151a612c7710e9529865308b61024a2812522d09b148a426c24e8c248b0b16142a3531189ea0f54919852b03d607bc26986570dc14c3e069841d0afe1022986c22d0d0614a2985c0a705054c2632786570c65446610e9118a60f087c1bc5303889e119c23293031ac1489e24c87b3244e1472910c675042a488493e530583964872981ccd31aa52a3e2d185be951b2a34547530182b2458a97fc7530f494bf633a91b0a5f72f84609841b13694be60e68134a5ef00041cb52f588c211546ce52d783a6141293dc02b25ad498e289851524f5305608881389467072c8f047698a1e14543b48c151466024c93152f3839604d2950d2a1048d459e28785130242459c25c52ef8a2a2db296dc043026d4b560538280a13f2f742728bf69413282484f8a0a9413127c2558a08a56300ec95852d18a22145405483dea59708140f98100a5871a2487951a582d246941b852c189d2302a95dc42b17bd4ace200915ea54b06a46a54d8b839e143c2888d8aa53715941414c0f85e633c2549cc0f182a1374549528b82fe458a93dccf12322350225fccdb1aa512f625f84bd224933ee67d91911ae11efe01a80bd0d5e1efa937c5650af5481614e8cd8a39713945c64ce1897610ca176c11105d91e262ee87a90f11301e3918da68ed3338428785130ed2301a670c50f0a2633828afc05b0aaa0e9a3b6c50f16f91da62508c148e0b144c2888441003644722dcc2150cea147c2ccd1790bc504ae0e78134801b165c35a854f06fe04ac08385bb0b7208240c9859905ba0b6c27184c7068204fc3b4876d0df21c143629277001a48128a1c50f0a26144425192caa1db1a6434e86890f1e0e9c29785768d1f1a3c38d47b78832303214cc2990f6d2a562878511152a304426e8c16a1d7144428a90e7815e15b41ef4db18222168c1764da78e360e4a6c5c62f0a09352e30185049a871ea42f144478a2614442234a4786060c6a520c111026d28f61bd831a93a7274c5238a3d09d22902523c4dd09c6291a699c5130a22136c2728c029813144c2888c0909b23082694c4af1a471d7c38b49af883626ba05bc075016e344e354869c9a0b4b1403e4d038562093a672c44b19b63212670c4ab213d336e2898511199d32362378459191a3214669c5a122bd333e0898440888f0e342234cc98cde1852546ca9509b62a322ccc5990bd60b724edc50709ca16cc3e091790bbd274e4e989db13a9331618b8300998707ac8e549c7938e26fa65fc05b049d1dae155876a8d6302742ab92ba8d571ac43554cbb854e091263dcc7b05b932de04e80b89953067426a4ca1813a155c1e74c9b8ab20a648a146358bee18d264bc5d524dd1cd604e85570e6a0f3a374c10b05ba31ec12246db8dd21b6a64ad19f072d324e01d927a991f19dc1b885330bbd31ee08186ca8867042c2194c798aa600ec1224c738aa64a6a219c59b086531ae961878a98cf057c03c4c5f80160b7262cc55300760e52629c5590aed2b8619d8ab88a671c443d7409f8a660e5a02cc34715c10036118809f00b20032627d11300f1312e34b871e988b1b5c1274c438e3a433a61ec05502ba01ca61cc5590aee0d0489c47b78ab21eda2bac24321ce15d23adc6c50eb649f261ac09d079d001618f80048d4f0b141678b328ca71a9c34d80768a6b1a9439083ce847f42c41e740bb859a0b544fb4051847e097413080bb00a24a9465f4051817608fc1b4836b04b60144130826304ba314c32985530a9a30d412086d30a6a1a8464b8c39192a0efc9558ca8986b08fc95e829d050e341463c83f11a2514d611f80bb06d20dac3298551187a15342a9853504ba098c629822f04b6006c02886cb0da631146218c4b18ce1a1c1f883e3186a02746274c458d424b5261ec26104c6311462c8c3d21da4a5262cc2611a05194e11f825d04c602ec6298653048d314e01b8c8f1871194e32980bb047e0da41b5825b0036098413192c103fe198436986b30e3a314c6228c3918d600dc1ca8c4b18860efc2498c5f02c204a42278c590b42454a621c1070212324c6214c53847e02ec36986a1187a0da41b5825d191e096c02892c12516326c0798ca0987b0da41b5825d191e096c028826118a5194e05d823f04ba194c64782470176194c369871d0f321a841b4823f06d60974647825b00a2098461e8c539a5201da61ecc3d0ca602ec11f836906d6096c028928b192d30f632980bb047e0da41b5825b00a20984131825d0b620efc6398db08ca702ec11f8263187200dc12386d30e3a433c62583bf0ca502ee11f826304ba02ec61e855118a631ec6258da7256131ee61e802d18a602ec2a8823f06d20dac12d8051048e1b4c350871d00ee1e640798d4a98a702ec61e8551047e0da41b5825b00a209841df8653005a))) (q (q (ReplayFast.packedGroup 6 0xb642d7463f895212944f645e5a83e4d7c8bb821509ca273489489f28bc3179431f85e08fa312c429647cf8fa21f3c2a353c7a8aa2cda9ded3c72779518e96a8281015647a2a30c4f909a54ce62e69338a857124ca15848ca8bf02ac140545389aa07d424a53c7853e514a7cbcf97278d51760928a58a8b7085409f851ca8b317a40c994578c221b0e36181b6a8ab2cd42d98b2aa8a73e4c1438f468c2b19ac30a85e4a8a316cc58e4f97850e0a7c7cb4e4995720c344ef4ded850e37b271dce491c75190e10a89db0b66190c920544f833a13ec26947a78f4e177a30ac7a70c294ce694f9338a89b4b9c2ef544b8956512633a85228a3b467428e51c782ae0c0a664d1c71991511e0a2847ea88b4e14900544394ca04945bf5441a6de292aa1fcb1106162b529b6c965274e2b124b2c96526d950f6784828b1c791bee56186fb156950eea1d8e2b050e390aa1dc29d05163bd2a1cc73b261d25c616382d312e12ab6a1c82d3059a2ab2a1cc96d058e2572a1bd395197d46f610e91bca86b24e41678a20a86713d42925431885611faa17c29b054238daa0ac419042a5052a16c4a926f950ae0a88444a8530fcc8d4468b8d361a2a8d6c20f067a46b2a13c4d3099a06848a951af8cfa46bc38951b19486275c8d88a3ea84b19d437d54238b961202a10d165227d1e9e3ce87a68df7085437d541f8cf2148a9afc6790a352bb627b84d28df749dc25586fa955f1a9c9af895f155e2bb2a0ed3e326c22b12a0dc9e313ba0b2c4f749f7a8360b1c16889f6a837288416189fea833031c0a754178b9a0c2c2f154158cf216442915413894e12ac582540d8a461dfc3bd86f90e721024a068afc9a0b00b46825411875a162a08cc119040d2a9e553830d13b90eae2aa83aa84e3026c29b8270a81f055c180540da4ee2b32a05c6730275502601d8246a80f1ea42ee4c45988a1b2a571cae305aa2552a02d359158915d62ab8574a6b716cc9ad4cbf8aaa32faa01c1ed092550060f690b8a7ff2b2c16a894e960f2c1c9cb53fd841a0d1c3d153fb80664b4c676cced048931ee2cb8c7aa75f4ebc26953f9a39e0d6a12cc6650cc6053c93382072402065c12c8026a7ef078c0db53f589d2481c8ba9270a21f464488782b8a7e700041ca4c29894230a29f8cb751302106c5c753e5a7d60b4c9f24ba798322f041848ba6a7df0b441698992a7af0b44169899ca133067c8504a45948a426416993d6a7db2d3416289c8a7d70104495830b12e54fa69ee93aca7cf4e9c4b2c2d3058e25929f2c04116aa0c2c50653e3a7524f8616882c716354f065e88bcf94fa4bf45e74e3ba78238ea353d3dd0d4d4f7e52293d6a7bb0b449edc2d312e94f66985834b21754f569ea8f38a7af4edc60c53d5854a38ba9e9cf47054a38d29e8c4f90c654f3e5118bd3094e2f0a348c1070d214f360d38332a797444c03e53c9895624e29e3cf55051a3c0a9e2c055269538ee783828b1c754e1606f9384a7870a346ed53c1854a0a3471453bf896e0c6a94ec67704264a729decf47051a3bfa299c3710a66178a9ddc141027e2ea29dcc4a513694ece9d993b7971e4ed62558a0ca76730bc52484a718314ec62e689daa71707dc9c582b8a75f069c0ce8358a74f4e9c4c053ad96ce0b3c4c053ab97a20b0c5a453a996ce2c861618b20a74f0b1459046a78d4e266c161896ea74b25cc495897f274701042e68679095608542cc53a18d3201da9cfc4ab25f94e762e6813f22494e6e33a82150956148a9ccc9ed093e27a2583c4ab09462c1a9cbc9f116221284584536780864d9a9cac6df0e5243ca36dc24f0db60b5a908c21924214e3e49382cd13b92bbe9c78aeea53b49dc94e8370a7270c244f05391a6ea02444f8538f85962ac29c6c689075137860158de0a7170c9c0569200a7130b2c554538781ba465a9c2c0a705714e0e8ce8522a703278c16a8926a6ff1e6c098537d92ae0b54572537b83fa03e2523c0db0f020404985832303da088c52350fd9ed243f438952118cfa48443895379845244029bbc05726954dd657782d512c14dce2f786c6a6e30b34558536f824a2af29b6caa5059a25329b5cac900824da62d98abca6cf072c0989365803a03329b1d221157d4d8655282cb157106ee10481baa6bf4d7c16682cb12a54d7e55382d512954d76064835aa6b72bc416a8962a6b32ae49abc2d5129916662cc8522a6ab055c1298300998b094c66253538d5a32da9a8c5cd0bc5350e3bf85cd1a854d2e017934aa69f03cc792534da1c21e6257dc41b15f54d2e03b91130f311e5e8bc85228f03036c15c45918f021e5c2c84c43863a0b7462186f4955f0b245575347a68e4d265eb82c316994d1e16882c716694d1615a858aa687036c10e8100a68308740e9533fa2960fe299ecc4b07294cee99d82a3054238ea99dce2d054a3cb299cc7a50bbd15d62a685748dd3166c37452e989464ba2171c54305c54cb62e8932ca44f13649135337806a0e524edc66b13b5491e20d9246a4e319b493852418cde4902864c49f219145fe2319332901f083c4074a45a2fe2912910c49f24414c6601b82468ed708bc3b54d33806a0e5a604cd33181142de2a590b699e70a5c679527989ba49e28d1c4e123451f0e27087c28f83141c3e045f38cea17ca0a9c153263133160a58cc48b5717442d5526589f6) (ReplayFast.packedGroup 6 0x18fc4278b0080a7014c9b0864f05ea014c9b080410fa2014c425853d0b1608a48df87d113c2473c3fe49e18fa208a44f0864f0a560dec89a8a4693c3193c3e8822906f60cd49bc884913c20c144f28b1293c30c144f049db842a276a4f0c9e11585212e425805326c1212e020884b0c9e1f443bc8a4e94af125c93f4a4f90961f448e785bf148f27a40ac9441026a291c9b48ac8948f3bac2c78eda93d3157c2bd49e594962b2425582150ce613a455a8d430a3d212e32787d104520dec19a9379060a212c2be89e52252429402086731586504c564850726d2190c567933915b9279632787d104520dec19a9379060a1ff45888b0514ae19e4a0984e7024a21623fecac32826292c32787d104520dec339833526f20c143fe8abc93c3190c55e42fd847208f417e49cd8ace4b524a9d1790bc12166104851f0efe1df435b86bd109b4fdc0b446498a16468c2f487670c91212e029864f0fa24d84424c31326f11ff610a936f233a139c8bb81e323091f4602989648f9f19ac2d985de80a7014c562478182ae1e0464b477989fe46a216cd0bf2625014e02982d90dd7025488d42d98dd6014c32782d9092e1de48a393808ef31bac9ba942d05b11bae02982d9092e14b216cc0530c9e0b64375916f27011bae32782f5a3e2277a16cd3570dd64d6402985890cae193c32e873906fa08b48968ad1060a010433987cf0ef214ac89a8ab526a21eb43d287590dee0bd416c85af085249f44ac841d15e91de6116864f157a1de48d385c48f9f161c42188410a8d1de60ac9131234e04d4a208edb0b662b22375c0530b1212c4375852d15c610744a946eb80a612c42c385890cba1de457186eb26ea254c3e786db27fe17343fe937d00a6193c3e847fd8ce616c42d085df091a1eb41ce873d261d1f46292906909fa4d6a3e7c25302ae431c3c0c5ad06051de63e880528df70954037405380a62b0a261c25306061e04170930a84b3010c099418f812a094c0ab878106060b8498580fc80a7096402986fb031e036c3bc84c30f9e27c49c891968f9f036c24f91d313d11de606d8589083202548cb89e48987161c0c784c30ef21f3c10c941f0efe036c33c80950ffa465c4f847fd8f52173418485df0b6227348cb89e88f9f063c06d80950f9e465c4f047cf8cba33144ef4779831e036c8e989e28987036c8e987fc831f161c2c4865d26ea2b8c9c086eb198a4ffc0c7849f15ce0b544ac418f8b9a106433c818f05aa08641848959283e1dfc3d489cd0b62177a0c7c361083219e428386570afa254c573821701a6491c0a2941f07921dfc3bd87570d921a5423f818f098610a426a8ae88df7096402985870cba1bec42480db28aa1de43e7884f13e121269ba84a526f91bee02982590df6036c32e858728aa1de44ef87cf812a088c99691e88ef31ff42a3814d071a0e2424a46fb8cf2161c2c4857d0cba4dd457193810dd6106425a8cc5248644fc9ff937d073a10dc37d8219283e1dfc3d494688df7254c574821701a6136499346eb8f9e0b54424884b0a8d17960f6810085af0e341c4848c84b3504c2c4805304b20b5c06d86db0cf202542f2841902022b3410e813f149e467457946dba5d631da2f2c041042a507c3bf87a900a6096433c85e528d22ad216bd37527fe0c2c16b45e58cf24d4456542d7842a19e49ba8ae327fe12ac20c8d43283d0966129815900a6197412c8b81281e1de415b8b0705ae0254136824b01f10b5e9ba81591c921b6a12cc25302b2014c2c385890cae197418285e5160e1b6c06d80950f02096420c810101fa21340f5930b148e519a12cc3050cf20b5c1298781012a515406d821d01f2029c062884304b10b5e10a8abf02820b5a36dc2150cf216249ba8ae308321b6c16a946512b11b6e10a941f0efe1ea433c8ae724424df22f2c2530b0e19740ab830305ee431c1dd8c9685ef08f41c685ad0a8d0b5ea20938280a72b0c2f285890df61ce432791f106da0abc2be85070cf2014c58489f115fa4e5c56b8141042a0d842e785230efe1dec3ab86f90d9211fc240842907420e7c16b89610db64de418282f685af141c32b857d01a6491c34a83c90986063c26a8b0c80a719e42f285890df61ce432791f106da0abc2be885901d64de416b83050dd61a844ef8b07042a2b448bd9383005601dc029805700aa503242cc6790bca162437d87390c9e47c442c85070cae15f44f289e1124e27a41b081450b9a085c069849f0a46491c3bf877b07921d5c364869508fe130c0c7842909aa27aa42cc6790bca162437d87390c9e47c458382150a461dfc3d4941715691ce6189922f04a61de22f2c0410b12179437dc6fb15f210748f5895c8df7106420f91eb12a9179656186fb0cba4d542c491eb0c9e47c4339884f0e7227944f389272872179239cc673042a148c3bf877b0f521ce4a0b894f261e2b3237dc477055e50dc37d484f8c7e504c4f346fb8cba4d5432791f113be19cc37d47fd8ffa1ffc2a3484d909a213c2a3485790ae21642a3535586264d52a34c30926a127362e781450cae19743ab86f913994cb6332865d096a44fc3a6818508760294021932ca8cf0b841975465a8961dfc3d484ab0b96178a8cec4a7042a04948ce9176a443129c0a0922124da116c9c15455847608e43c0535fa882277a91bd0a90925273623f92370852)) (q (ReplayFast.packedGroup 6 0x19e442c4b2183da4dea511ca4914460b2c50042e39486287c16589fc82a7054c1714b1f85ae48da427c1ed109d2c2650f820914f52bf65a282cb1799295e52b8b4095bb152c9a54aa1985e2f4c1658b4a94b32e3c1658b1e94af308c1658bc8931f029405182069093011c06641bb801e0044074418f9bda379a0b3c4b52485014e029818f02ce0b3c168898082cf014c327816723e2063c9ed80530c9e059c8f893ad031f059c327916f02ce02448cc818f00a60b44590418f82ce063c0489198831f063c0b380910c9e47c459893870c9e059c8f88b290b16157c02981671092193c8f88b33083206ea424c56728c51de625a9106831f193c0b391f100a60b1c15793a882cf014c0c7816713ea0b1c5064643893e27ea261c1eb16d106ee4cb93bc831f014c0b393e30376063c02041bb931e014c0dd81672752130c32180408987193c424877909852126020864f09864de4182884903762bf2527c1130261291e00e813293af4cd479282891dfd265e856824b011203f24c7d1cf098525960fb8332922312ac2548bbe918b0c2c56e484b83da212a448c5eb067e490228ec30d0a39130e44884c300a60b14495489182ce130c4fa451d8952291a239c4a709ce14720c7c64300a606ec0b38473171e193c9bc8305225229940c78b7e8d87141c9b9880e8c87190c0dd8b8e8c8706ec0b3864f08e608a49bc837b060a0cd45cb864316fd185626e8193218917961c69287121d161e743828d1d29130e0dd816708e74e9c029418f8cea063a0ddc16703764f8402941bb808206ec0b38965239e06ec0b3896524360cd4327912900a60b1c9bc830514b219cc58e8a15163d06ee020847300a60b1c0b382d10c9e25940dd8b3723521de426b84f516564f1c52d8b2f04120d24092914103261b0a239c1bb02ce25943278a57037644b419a864f02ce25949bc830500a60b1c8d484d7164a0b1c2b994510c2906ee0b3805327c6014c1638b1f12ca193c029822906f60cd49bc8305058e2c743218b24831f12ac10a84e7142a04948bb919d05421df40f186bd0369059e02985e50376059c0c78a2114860b3c3758938831f059c0dd85e500a60b441698a1f0dd624ba0b3c18f08e6473c2398167037617940298c2f17a20254186867728aa244c8a285870cba304c9db821301b60404261821d17562a8409f8343024a46923e7c01901c64802386cbd1059e27120c7c18f0dd611ce0b381bb1121063e0b381bb0bca161c029865d185e244c4888c3117a219ac8a28345059e0c3410989c506e21c343d4866b18264edc2d987cf24da1734611818f1755059e0b38473239e014c16881bb0bca2d92239c1bb27ba014a0b4d2e70bc5059e0b38169043a036c92b416980a606ec16882d302ce17944eb899882cf06ec23980530bca0b4437594550b0e19745e98a7b118a2f545df8209228a0d2425481250b6613ac93887bb0f7a1adc36081b703c605a40b3830b00e2130c5d0447380a60b4c16881bb0bca4f5c4cc899f127e4fbc1048349095204942d984eb24e21eec3de874f0d8211cc0db84290322064c4c7899709ea4a1a0ddc5e50376293c3758a0a949f06ec50681bb00a60b4c49541bb8082179452781bb13ae2e3a0ddc1bb0dd617945278b8e8377293c2f28053171e1ce40dd4afd96aa29945cb8b7f15bb19ac56e41bb86fa0c1489683350a5a1ec424b84b109ae4eec4c08a65288602d40dd4af9853e0a747124af39d2e0a7c7754add841212a409285b313c9293e8f5805305a617943278a4f226225fa527c5e515ba293a571c5e923112b7602982d3127a08b48d3805305a627a44c28573130a25e409a85c5024a16cc7754a4f80a628fe169897e93af193c89847fd86160c345d145e58ffa283402089d7012a1792515d27524e5179651f87fd13ae17942c3865d098603f418d824b04da09342f98b548ffb1ff40204a05853e0a1c75147fd8ffa28fc02982d1140928662528a188ffb28ac33c805305a2275c06d8589095628fc3fe841917360254185935102021eb410e878314ea45dc5d947fd947e28ac507805305a228ac51f87fc942b46740f18a148ffb1ff45a74a3fa3d6275a515c9d70bca161c32e80950987036c08080fd03da130a50ac125230d275e0208ae315ba17942c480530cae193c2be867515e62be449c8a1514560b3c2e68a2122020ddc0f5821f066a275c05a93b5149e491c97e877f079228fc3ab84d5085210dca238a3895f32bcc57180530a2e16249f28b5527e21ff2579cae300a61ce49d64ae986161ff2571cae900a64f945748ae300a52ba6029873927b92b760208ae913022ba456e8a0d0a2e16249f884ab042e19d4182944b0efe1ea49a88b5495d3014c56e830515c70b4c2c48ae315cf10644bb4ae385a6145c9d24add8e72014c9ee8891a75a014a2f2c891012a51548a280db0cba17941c383890a2e2b5e25c83c68bcb0e241c685e5092922460298ad7228a014c3ebc89105a61f5a56bc88f05a61f52568c23b047208f49264acd87660f1a565c239046e09b2527c2170836148a426c209109a0dc2523c12504260d1c27587a3109b1c3438786b70d8221324f2c13f0b9a51324f0c1a30501213e0fe8100909707f407f405380a62b123fec215289645e4255867526a11f460f5837a8c7f13aca2b42f585ea27c4a098b1085eb) (ReplayFast.packedGroup 6 0xaa485740038e4a1a243988715079a000c1ca53558a1a14249aa535b839a4782210c7170e7e163c21053578a12141c9ab53598352293a612c5090a16165421644ed8a12142c2ca845309da309421644ed8a12141c303845309d9467e284850b08ae16548cf8398a6af181c276519fa33e10b26bac6890749357e285850702be113c25793390e8e1d72673c50d0a12155c1e5474580ee1a8c3a24c6da6ae31b4286850719ce1c943a080f30845339e9ab8c6d19ce357c286850b1ae94d5e67383c31abd4d5604e83cca68b06b427753398a12142c084842ea66b1c843b74d75876e35d295ac113004d4ac62588be69aeb35d4680c0570749339e6808ce70aa614342838c5925621c5c39f842305a64ad2996c7410d9d4ac6286850725614c9e2cd84349a0334041348c6c9a0300bc079932700ee015412e8d00a64f1434283869d0e82108a16dc59b05b54c4e3408376a5d700a403b404d809a42b2973c269242a099c0c45189876e4622972c41f083a2dca8d7c219235d47be11491eea497089c2934e4ba87a0a741438e4aa117422c12d43298652492a174c5a705d14b1644a92b7110116a62d485a50ccd4b0e2e886670b521252749c46908de3a4a958cc5908421c663a087188b3f167c2ce8666a4eb082c1a480b5037134be2fb833296df17fc2b683308c1f17a426f860e96db144c288851516de2dc42158b6c9a5b34bc6968206a4e7172c25185e2a4e30eb488a926d83fa10527c4c1410946508a03ec67900f925a61d6925e80fb085c20f852280f701f4000807a89e73e2427942c9859225a2932c56307bd44ee89d81d4a4a704bc096836b231e081c0cc912a8df74a64013918f00c20afa160c2390581020e04186faa1270c5c849524d89be10ac83a52478296060a921d2e10af549061c583870a7e15ec1fa523f8b4210fa91bc4ff264148be27f8221244312dc2934ae1956e2b845645201a616480414152178ac215ea907cb7f16c20b544bc5201815a07628fbc1f503fa02c253cc4e709b229e254ec4e709b22a7261ec02b1879432626c90c8a3d3159c9a250a5839a4292599c571166524fe108893e979319cc5e44aed8bea2bb23c0c5d50f0145fe017917ea37f1754a0745ab82a216aa8dbc5fd24c946961a79252897b142425e4c39852e30e2583d397160e4e628ccd1f7049146261f08bcca30f23fc485842b11e146163e28e9d08ca112c770517b8832285a8bcc4ed1f131dc438c429185223e228add2c30e293d462a992b09d1f3a3c7a88e969d1f115c2378e8e8b2319e42c8852094ab325c25c484d824a2132239c20f024a11ca50cca5514314506050920ea23f15448445107889e118483a50ef88ce117c2268ede949b0c7c5264fd591de232420c88e89e9b051c7a64fb39d523ae422b8eb09ee7042422c8f729c17122426a4e079c0e11bc22c8fd49c0f3eec22d8fb29b9b381c6e68dd108ae3762703ce0708de116470b4e079c16116c7034f5188b23d422ddc5970b7542960218a4e9e7716542dd4f338e5a0f3a746cf331d1a116c79d50998856049476a508980aa3dba7bdce9102ba3c627b7c02d21de091a751c147031538963cc802f2795045611e81149bdb00e4237911e998b153c9a54bad8aa64dda511c5ad14452cce2a591169433286453d4b0980ae01547b74aeba7a60a7c73c829d27a527564ea8b0893c71b6c4f1473b8e76485a50ccbad067a2baa4f8c6db272627c24ecc30b13c9046608c89d892234f3c4888a1896132ccc5844adfa4d2110208cc30d023129c676f84571d91286650c8a1e94ab2b7c538833714a931de1ea841095bf0d0c19c8ade98530304a0c49e185224fea196c32d13c2455a611c389070e0f1a4eacb33042608344ea4a6b8bd2064c27184c693b329ac18389d897ab044c2d74bd183ea07f40588146968b025c1364b438b661294272923e968339540768df484a3016c1284b2589d646da57ec3ad09292a861d8849485934b941648bc0927f084c104893e94af50dc7bd42c985922cf208ac115004d166633a85cb093e1662511c11d0889271e0208975061a24aa4dfc97500820c244b946058d9218142ee499da80642e249dc5cd061214ca1d5c05b075524b649d892d131b0c3418589869277267449d8307131926f64c28347127926560f5852a926719dc339899a8c874f7c49982cd1446295c3218aa09267271c4df8a57093e24ca4b5c9bd132a25aa4dec9bd059a0b245e549bd965a0b545a1496992d2264c16589b4932b265416589bc947328e457e8bd705922d3257ed08922b528e651c89c89543292450082cd127524e69628078817724e405d892f059624a252cca5917a226641668b309273288449c82c913fd295e4fe8a43059a24da51cd0891339288e5118b4b09422d12511c4ab09462d024e3c159138d0ebe1d7806e939f383c5928fcc8ccb195c32e94528233274418489ce822b199433181150231286e0d190988cf719ec1b849fb8cee0dc2171c9fb1436295c171849f1471286e4fd8aa11852288a4fdcafd14ae0b8c24f8a1b059627ea52bc4ab0946295a57ecaa11446128457e4bcd81ba1042349c31f0d252f2633a867717a114ce33b8532975703640374ba9805a43bc1204b698a964dda5a7c5cb0b9a2ea2599c21916652cde5e8929d17552cce107821513a12c960ae8ed690b3)))) (q (q (q (ReplayFast.packedGroup 6 0x36d2320c29b1a7d13de084810709ed18fe2cb859509ef34842238da0881b19bc664440ba08e115c81f42d9988a09120f3c4df0f6507968d2819b229a075c0218a4083c31d9c3aa41a58452495a0b4c50d02d20b6428481e5034a142c958416983ca125c0d282d902d216c4323850d03c2079c320850b09ea1ec425884b717b62ed45f68a25061a102ca2685df150a04843d78221033a075c3888beb066a19ea0f2c1a50a5a0b640b485b10c8a143428481e503c2190428584f717ce2edc4d284d714262fdc5fa8bdd09fe2a1c1a3840d0c7e23a45138121060a05348b84a1389fa06924d2c50d05b214240d2852d176e149c11589a505aa2fca27bc1a509ee17140b444f78cfe13dc29249bb809604e2310c03f02710696283850d05b22dca0d0c1a50341102e09284a928990b6620582d902d248cc31085c4923308a41ba440b8a12141c5c482d90cfe102c2de816891cb08ac29345fd8bfa0c341848a128bfb28741858b9e8817102c2fe88e491d318448f389fa91cb142c2848b848bfb0b640b485a10c9e19341d685fc881705a42d082d90c9e192c1ea840f08161b822fec5fd082910de1d6891487bb17e42a383dd09a50b6616c84370a12142c9888b84887b069c300832e886f0b64472440d868e10da16cc40d26fa0b640f784b12171103620683d523bd103632e82d903fa103424a81690b4207dc59185be85b30b641d68c76886f13ac8fd8b2485b34e940b482d923fa10dc2d083ad07ad10de32e83ad28550b66853865705b207d41ea8e0b08210b6632e911482d30b640b4843d286623a421e816905b231b4286864d0c960b5c4dd8c1f0a4e07ac0f684d309a2124c21b8aed076e2462576c8c915d9307e0b484f508792fbe327864d24e123a621e81690a1a142c474931117d923a621e816905b231b4286850b11d2307c2d98c210a4a42e427b81ef214e2fba610cc6d183e16cc21e81690a1a142c33f9386983f14342858bdb137710f4988816891d310f40b482d90c9e50ca472c50b0a0e2e1a21ec50b0a0e4e5c21e83ad170d10f69cb8c6d05b205a421e88e51232142c283840f082219740fe9115170d23969cb850b0a0e26ec472939705b2142c2838c1e91cb4e5c0b4850b0a0e0e3447293970a16141c4dd443da72e05a42858507087a30844dd83870a16141c472cc05086e23a44724c218a16141c16c9397087a0edc60fc3d7180926ee1d68c04887b10f41e189ba887b0b640b4939707aa0edc20784110cba07f407080e5222a4e5c1c381690a16141c47c8585087a0e6c01349bb98da0b640b4939707aa142c283923107de307c610844d1376316a610d39705b2142c2838c6113770edc8c480ef07ae26ea60fcc83089a321a0d0c1a1004d2bb61ed854692332464231845f089a35642658d509233355422b84691b36132c6d5490587b613e42bc83f491cb161420783dd0a8d102e0fb840b09a905a616c850d0a12142c283890502d230745f8936f07af123c24681fd0cba10520b4c5090a16420c0b48c1f184105a684182d918da0f5c0b483ad15d90f5e1eb82d9120a12348418c6d075a24621ebc2d90a1a1424326865d217207bc1eb86e117b90f5e16c89050c9a42e40f6848f071217448418c6d0a12246447283d6a1070b644ca490585b214242858905210649b44ca8c20a4db142c2849083183f31b460f85b31805420e16c890518da14342848169075a2dc24cac67f09fa14920b4c52d0a1a14244ca81ed03de089c11084930cba10545ee8bb717ea289c5438125095205a24cad0b90c9a193c33f849324da2466286850915da2f72482c2d90a0e14242868bf126de142c60e8905071a0f6448c8117215211141cd9083078d246688a865d0ba2103c1ebc3d70a8d0b662848507132a0b645c44915881e104432e85fd83fa125216cc2d9274e17f41dd840f0822195c0fb84d48bfb4e9c16c83bb081e0b649d383bb172a13e49d385fd132a31b42858507170e0e3421b8585122a16cc48c4b95881e104432b8b94a4631334267865724611ac63588248a3e7069c8f953a7932a4e5e283850d16e5199627c84cc8bfb265416c93970a1a14242838bdf11d2302c47583ad0bfa199421b8584a72f2654285850718094e1e9888bee932b12c4284850b170a12c416c8c6d132a4c44286850b274d265633f899495db14342849386932b13dc4ca8aec8bfb103c370848303ee13542fcc5f90bfa151a16cc2d907aa142c9d6850d272e141c5f487b1176a125c6368bed096e0efc5ed8a25275205a61868168a75b0b641ea850d0a0e12c45b953a988de11b46ac42d9a72e4e9416c41698c8e07840f3864102d14df6284850717112f1e06e841485b3142c2848507183a1ec45e3849718da307c9be85090a0e142c60e864703ce19042d98c212506140451a8a97024a0c3416c85e2a72f31b4284850b0a0e4e5c9d48c1d09fa300c61085b3183d4ea6286850b0a0e13d41ea8be8a74f2f6c5f685b317dd4b2696483a4a72f4e5c9d2c5090a0e12c45c453998a1a14245ee53978a1a141c27a83d516e54e4e00a80230265291e0088a46a72317442a3538797ea16cc5fb537d8a12142c60140038a1a1424001537b8ee613ba9bac03526aa1cb41ca53738a1a1424050855d07a54dbe28685090a16141c60e83ad17e14da633f927ea66b339c99a9356a6c3) (ReplayFast.packedGroup 6 0x205c9448812902f12a49a94591922e4a5c40c45218712125c16b865d07160e3424781fd082e07d432a84d511520d842e38ce109ae48ec936859121ae205c48b890d11ba248c48e88710a0e17a420c878b0f06148240bc20907120e2c20b836109560c2c48388d71226246c28481930afe17a49ce86c901aa1c24430886c8b230e1c1c588131012083c1fc8571102e10642bf8590a47713f424b8ce12476204c9448818a47748ec9a9cdab11d54bb62528818a5a30e1c1c492d0a5930b5416692c8907713fc41d52d1812e0f1a950c3870712202c95087e6a5931f5c43552b59cca21a2958c819093a23ca955c88109322232950c093078d4a5e2538daaa51312944055271892e0b5c3268ce124e213fc3fd5271895244c4416526d892e0b5c3268389071a500424749fb8b02236a430c7d727fa27ec1a188609153125c1c4838d19c2325c40288a90952227a91dc4a9094e13f448b41b7841a064c0db52338bd219c43084ce187120e347b6487790ee325c4424c958076154c64a8ce0a463154ca0446d985e61b6416d46ef802e42b2372c7d710d11b6637786d904a10b76085831f05ba1b9489c468f8d1e0e4290cc50b0a1210d28fec33523f948261178033013a4822900c025002e04e28fec36f251e21f22bac29f0ae941462a792ec90e316042bf88dd1cca21c280ac38707160e3480a845720a10f4625d83d084a315541284c4b997e312c62c51fb870e0e3474e902f23cf3b9c22c9072a3bf22ac64b8902a38f199401083870a0603243d74e0d9c1a421480d518987120e2c5e65185892e4612259c14d09651f5e3eb91eb10f940fe18a8d5b06460dd2806d00d207e20fa6cdc34b1b35356e11283150296356c17f48439e662212259c389071a12cc24747d78fae210a408c81123e6201a8b8c8a3192e23ea3edc7db192e1faa88ac6752736146c3e5849f1e661faa86bd0d7122e19e448e50d78ce619d448950a7843e0d448aa503fa07e246a841c41b083e236a411c823192e20ba81fc4dd121d1f46340834d0fa2455a806d00d09c613a4483500d906e136c4194fb39f6613ac27488ea9f6720b427288369edb05342474f3387120e340a684b5091d3b5e1a092968ccb0e2c1c685f50cc93b2627d8dac9ccb16241c4838b01ce105a705c1f503da075a6dbc387071a36d6838902b08ae41ea6d6c19d247536ae25588f29b430e241c6813f0282364a6cdd08f2325364e44f8c9711c527962d984a913c9177e2e5830d24fa4bfc2ef4d818436499a5a1c33b1685186631286190ccd35c680e906908de3b5a2afc55f0ac2199a0b5c4ab027e0c2c0b54c6598ca0dea6adc64d220135668a285470aca0af26aad443141934fe32585ae9a63157c2b291b29a433ca414e8e64961f07349904afb92be2bec5874d1186520dcc3334cfb97ee047608e90c699e707bc32782bc96ab2d54506830716cd33be00e813699bf3c5c14f8fce99934ca49274cbb8952483a31ac6810c6932b6765845f1d91322e2b683f4990f072c12c4c8393d20afa62dc56518b531b62a78f6c98cb07bc15f49c5a7922712630d0d71ec510ee1c481510875317e2cb82dc8877124421d854684e70c7c62f827298b74a6c13f80ab057d311606d82be8a43083c26e8520988715949854c21842e512260fc33505364cea5fbc5d5238d2fd62658a2297e717fc1994bed82ca4b8a5f3c05525552f6e02b8479259210ba5dbc5a1099611125dac253057d2e7e113814b062e4aa25c2c49b0bc52c9618c928e964706441a081b895eb025c04a892a95db09ac7e64a8588d234ca513ccf30dc61b2c1244a258a26486250ec1570baa094c1814a138aa232ea4f8d0952122086c933920093c7154c69949e1807e4ad24d2c9a508da11847ab49a59eb6119c7a946b18a9a1ac24c1ce071f6523a65118c968f6710ac93e42db82160b6a3d7c3f724ca0ff233dc67b13c51ac601982ab0d61102e205900c858308ec1604767896e1c4604b81888d574d4c369467b86da27c2329d2d107e902e61028d930ca607cc07f8c8b01e202e466f82010ca2197c12e8267060234c488089be8ca702e41258cde8c7f4a2403b44f78d5604a205cc63f1ab60edc6b8863f1ab602e46c983e51b0213dc289851508022bd405c863f1ab60f946c08d930802143c28a865317f20efc6d6849917c1194e6c986530b1e36d2329c63f1ab60fc405c463f8aa600ec27b8cee8173322c01984f70c7e31946c9867b1ab6154c32983970e3e1abc07880b925a6027468890eb1b0119ee31f83c318c9194e3298db719a6368422583c51b59194e2378457195a336c6d0464593061e6231fcc8b006613dc07686451b02027405c863f0ca519168758d1113c2154c2a68d5b07c636d231fc5130a2a015402b8cfa89ef18fc322867b09ee31943888d5b0aa6198c10285130a2a496c15f91911ae2015c9a580f31b2513de27b83bd1ae113de3888d5b09ee0a746458d93053e36d41f58d810802316438a8721228234442b2829b1a7e1d56316857a8e2319141f8863e89ef13dc33dc2871a2119067998c5889ef13dc31fc29d191513de27b829f07e236d227bc0a70c82356c27b8d2106464a6c32244f78cf636dc27b863f0c8a310c94d467b8c82198c10281f3195a191414e8c8b014e072c92d91e1057e098c08046478aa24a8479d4645853e)) (q (ReplayFast.packedGroup 6 0x146e16b891b103622ac33a821513b112062a185bd05ae009400b838b071a12042908469202a115c237833b0a363b42290c4810a8616f416b8025002e0e2c1c6905520b2114422c833b1da6146e17785048903150c2de81950082009400b838b071a47cc46188270b6613ac82d905509ea116445d8ed3041e04cc79988b50b96430219dc38707160e3480b905308ae416a190c6750a350bbe25b8132850b150c01282eb234908661c4838d116a325c44c41958a42065442e87f5103d06563fa881f111a06544408dad0082179c2a185210b7a0c7401280210a7e0e1c1c5838d0b66139410c917306421f5c17782851f4a3e6418f900703960fda0f3c30b13b5065626b80410bce19ac2f5835f05ae13ec190819506761f4c475889f0a0e079c48e87d7119621a42c1878b0f06147c10a8f33140d0cee26b84fb032a0c8402085e707120e342d9888d0676171c2e68495029a2274448884686770cec28385b30cd617ac1af82d70f110cee10c87d707120e2c1c689151b5627ec43342198bd608645a141e786760c2487e41958642179c02082d7032a120447d8865120e228c0f0c6c503c2079a240c321122e065641d80410bce19ac2f5835f05ae1f4c47588e711c6227c48e819511961204387878b0b0621a43eb833b10dd0c8602085e70cd617ac1af82d707120e3464b883b10c21f4c47588e711c6065448e88cb09021c0c387878b0b0621a43eb833b0e260c84182826f170112063c187590e0e147c28d84c903be1004240491d85ae39948c488690fce23c403e85810d8d21861c4838d192e20ec02085e70cd617ac1af891d11f6219448381e70e0e1e2c4308912923b0e241c68c97122f221402090c91111179e29087f5107e179c46dc91b10bb13fc92045e78a421fd441f85e7008214a447a835f0a0e19d448b890f09b2432448185ef0ef61b2446d88e11cca217248bc5210fea3b2441f48db8afe2482437c3090e25217642e88728bdf1f0410a8f331035179e1c5838d0bce17bc654890e8feb14843fa889490bb160449047f58fea2202426c2d707120e2c1c690c511d64c4448a840f107615f48924839919646243f347f58a8614842de8041068216cc0d4831d070e0e343fa83591d7d1fd60d492008a43199429047db8cee0c3442647d380820e241c687d28f0f39ac48e8e728a431484361c387071613f448b83f68a4301041c4838b071a435c29088f11226242c86484d911fe325c45386c30f0e1f5c4378583122a236a3c3c2d7061243f419b885c8d870e241c690c911fe325c45385cd0bde141c26c835f05ae0e2c36186c910721dec3e08217122a471c3fa45219112148444646c58856511a290d0d700820b5c29086c523121e1c2bf85811196219c86484d90fae20641848d431ed11e1e3c388808fa7172c2e68d928f0f435c29086c50f0e10642f7850906be010416b84d90a361dec43b86c88f0f46241af804105ae232c86488190b9a1b0c8e388288d8b17bc284835f00820e241c5838d0fce432426c87eb0fb6173436286c90ef6445420c89150fc51b162bf85810fc639943e94521832a17bc284835f00820b5c10b841f00fa1dec29085cb244e1b12290c52100811b16364857f0b024ad446545218a124b2416b807d0f0e1dec10b8389071a3b0476686c90b8e125409e86c501a2034c2904ecd8afe1604290c8191cca1482760c2d700fa1dec2e686c90afe160476082d50fad3b061c4838b071a24544334dab8afe160c4374c6b880231aa691c387071a406c237906299c33b6c22b8ec298d70e1c1c48ecf08ae3b02491c38907160e347688ed508023b3248ec4571cf5245e01080170a02473c066490d8d0247c2480c215270523de029840e862b150c012853f069a0cb48aa831505d523ce33a880e91bb0c1498948a98d024de2294c389071a172c294487787120e342e585cd10ed22762a1853f07120e342e585cd101a325c402487181b62ed2435c64d23a921961c4838d0b9617348b8483b8a16142447b481187160e3440848238682463240cc389071a227464b88ce8fb70e241c687da902f47cc461459187120e340a0813f23bd14a62e691de8a430e241c68865192e21aa266c389071a172c2e688228933160c63542d7892e126467082d711ba0b5c24b849919c2247216bc49707120e3424c848f03da148416b864d0a5233844098817122d126626684990936220224cc4cd10321644012801711e604e424c44cd91c6206441785910a42125c2a1838b071a21c447d930d044e14a443e86690c9619fc1068901099a240c2de88f7068e13ac2d9910728b120662c8883b1031126624c85210a860e1c1c6849b230a245c8b585bc907712642908dad0a860e342e0883b0936245c486916b12464b14926483ba45e23aa40cc591115248bc47d45918a8614fc40c880d120212a447145218b2222149558591110a148405984d7092e348c41d84f50a5a13f4486887d124623cc0c9820d23460d1c8d04d238b22221424b849b094614b443e88f105aa4a822c8cd23092e338427f85909a47125c1c4852100420e1c00b83c7012a033248ec4a725d923766d5880a8933126424f88f29153238c438c4a5120121b6691839290c315fc2c088d71cca21b2290c521092e4b4440cd2b10936128c4054521892e221467085210b2249c441d45918b22) (ReplayFast.packedGroup 6 0x1084240883f0642246c20288810302150c2de8025070e005c259881b02660494670892289030c8446d8421910201042d981810a8616f416b8421067612c48344421911a0c8616b80410302220444a84e506421dfc3d492c50cea177443b8040881710ac23f81e32329101620288810302150c2de819500820b5c1c3838b071a102c811906308a211648368ce1084219ac29488af11ae47cc19088d30a0a1df40e6879d07f215c4307442187120e2c1c688c311c247cc48a890f0856240a205c881008216cc4708e65231221cc3fc82cd1241101644080410676217428d433b881622040c081950082009400b838b071a0cec2d988c31206206c8f9885d121e04cc84c883e867722040c085430b7a00941c38017071a408c831845908a2338483684ff02650bbe1ae83630dc906060ca804107160e340b481810fa622cc47a91f30cd6239c2f482ef11d6101419d88ca880b399448e836310d10cee20c88f085df060447a816910ba20b41c6838b032a22cc8f988e70326138c2f480410cd61f4c16b840b1016368410482ef11960cec43487d7068e0c34299433b86c61262177c2091b420e241c58e65082221a40678363109906062a185bd00820cec2408181080a148421084c109ea0bbc200851b111210ac442440b896e4b42177c45905ae00941c3801707120e3420582ef1d9d1306240842108b2148420281810676150c2de81950082009400b838907160e3428291f3104e22ec2f388af08023b3c0998f33116a172c3e344218a4210140c0833b0a8616f40ca838907160e348218401084214148f988bb115e2f342c144218082130424083890a42150c2de838d20860cec20082d720e60604202851b096e0e34012801702663b8401c8517008219ac1c490430802369426b819509ea16442f484cd098e1d943da860f084244822c8c833024a2042266c66b02d20e241c581930bd220a43fd84cd105e103c93e857d259d13061c485210a8616f41c69043067610042028181032a01041c588c3107e47cc282890f03261302290c181008216cc41f838d0716065446191f3121e064c2028505090211bc22b833b0a8616f416b8025070e005c1c484c10802248c177840a898320fc0b483890716146c47089031cca2f34208840f10e61fe4067864f06c6082c8b7881b0b221d6a202d2c5030212042a185bd0a4213041c6840520e913060ca838b071a40347d98816880b12040c0833b0a8616f426084010a420654020838b071a14a445791f3080914a61c4838b11ed14862a185bd05ae00941c38017071a148429484511b6e0bbc8b9452985ae009400b838d20ea41cc23582ef1dc114862a185bd05ae009400b838d08d2115c2378db705de3b7a260c389071a13042348457208113061c4838d20861144824418183024902202c6c50856234a0c0d2c509fe120419d85430b7a010416b838907160e342609073208610042028181097211dc48a881911c2235c0f38808830300e4090838d05ae41cc0d4853f070e0e2c0ac85211c2e06044c185290af60fe2294c38d03a247f47ff452187120e3482180570a4239fc1f990770a9603cc8424521813a02de07780b6880b12041c485430b7a0e3426090431b4a0b5c83981a909f613fc26b833b070e0e2c77081cd1cfe0fe404e80350ae210140ac817d1c2e03bc02b80b6898313ec27f84810676150c2de804108b213042f2842b0a41130627f84d7070e0e241c584011ae63b3c0e683f90ae213044838419121513062018169098210ac38185291236240c33a86c70bdd1c0e0b48389071a19ac30787b50d921734432841911fe325c45344818902490427d92c50a8616f41c3838d20521204920838b071240442f2842b09fe148602085210d8b238440c88cf11ae079c79988088a430e241c5838d231224543f5852111f517961c4838b071a234c27f9189122a241c3f78521883e461a240c33b0a8616f4020838707120e2c1c684810a421b1438185b3107e17942709027201e10ac2008903122a2382381c387071a40cc81484bb106613ac2f246c58a8616f40ca8041070e230c45c85b309be40ca290c5430b7a0654020838707120e2c1c691f3172a230c45785b3202112062a185bd032a010416b8025070e005c1c5838d090240a481285b3118620fc8f98505096e04cc40d81251d8912062a185bd032a0e1c1c4838b071a120480885210a0a47cc45788bb0bcf46242c1c7df083e22fa290c2d7070e150c2de8481205e0e2c1c49011032a0104012801709ea146c2c1842b106612dc09985211021160e16b8387205e150c012853f002e20bc25b8133101a14860928eca8a370e241c5838d08ee2454259881911c220a4462880889030cec2a185bd032a0104012801707120e2c1c685b308b6230c8f9890f0a0a10ac4818915096623840998c6a8677150c2de838707160cec96290188677150c2de838b071a1204962905508a20cec27d85430b7a0e341c592c520aa114419d848109fe150c2de838b258a12041c6905508a20cec22c8ed3039e3fcc0e68389206e360c16b9059070e0fe42b8840502fe47f47e4440582d201041c4838b071a12e464b89150a3619ac2908865120e101446b4521808219ac29088051142085430791750f811486020866b02d206542e681e710122044202c40515c6183a0f3c5cd03cd))) (q (q (ReplayFast.packedGroup 6 0x7722f8c0170be1053e00b814e828f005c0a3467d802e42a2336c0172141009e00b80268a8f005c2a34665844e4882324c97127d91906320828723fd190677f828b1c6917b62f6909c8c2b282402045ef853a0a7c73645ed853a0a7c74245eb8a9642122f3c4d10f5d0c861a38320832b117c0ca45e588a232522e7c225207d020e071808282a715140a94315833e0c522dec4b7173d16d62fa94608b2300cc50945838a9e2a122bfc0a7065115f60b48ca28ab705a46a6454382d2315229fc1691b2114a60b48cf48a4305a468e451b82d234aa266c1691a1913160b48cd4898305a463f44bd82d23652259c1691af112660b48d86890305a46cb447d82d2359a23dc1691b1911c600b82af003e463a006c509001910863fe8b3682330db408c41538ba6054a204c6751429101e2bf9414880b0d249fa43af88ce441a1c6c0e5075d0c1e183929c87172ddc887438981ba1b821c3c01f05860b1c463436182d234e2002c59b000a1ba21afc841111e0b1c00f41e9911e1f54166801e83c3087c8cd4145844a4552069c64f2445033e15c864f03de440200fc863003e034ca2a81e9019e106c3f940d390c6034ca2a87d481a7218c94c865d15a221d4431801f01a621ec94c823b04720ae40f7864f220247c4182888f27462002069c01f10c60d7c16a831d06da033c0f080d3042e08dc11c823b25320ae432e857d0cae07dc0fe8ad1114a0514182830704da025c40a41458cfa0d7438991af24221c3c26b84970e7a1024203839d0792124c26988fd1212173c0a284bc86bf218c16a823d047208ec94c82b90cae259445e40cf819e236200fc01f11150b06697835283d3007c43180cf058207a43f842c1803e218c067841f083a23520f4c4190fc1078642d88c7066e22f2067c0e70b120b0200fc8632532193c8988863253208e411d82b903de193c295886328aa4a6411c923904760ae406781ef0cba2b4411e81f70cae0ccc327857d003e005426b90b9092e469c27a84b106be078406681e883c31fdc3ec87dd0fda1f940f087e886bf237c44d88c9119a22b40f088d083d3220c0f48821104a20c441581e1107907a60f488b7112e22c445e88c106c2173c336864883d30e1c2b881e9114a242448f81e111dd07a6449819106be082c28685eb0cda3b5c3de87b50e7a07a4364847b261d0e1e11b823b1c76215442f884510a207862e781e086cf0edc1fa42918522398a19dce2d05163bda195c287053a3912190c4e324650c5616f8332861b154c84442ef8a9e00bc179933d04a10b5e197832b0ad64b52142d27325fe3e2210cca0d0ae628420f1cb7d083e25e20efce9d0f8a46148f341b5851e1a4a0d9c81d11161374443419588c61134813418188be1174224902882db138427584e71859050e7318ff7035a3aea099c7212281034632b8636804b1a5435d81b2804319bc28f401781a2207c440814302664694010815903020b5c2a18025002e0e241c685c1026e0bac52a91fa8287065443c40d18082077c33a80210266065416b80d1116645dc332877f11721d5c0a1919d06161ecc10c41438042065409f8141043103461c6838b23e6010401080d1061a05b40208021061a077c16b88e709ba43f41a1885281a30e341c591f30082077c33a802105ae1f5c0a1816d05de239c6d088690c2a034406a883882db01040ef8675004205640c082d707120e348bb877f0f5246740b6813d00e2308c25c84950b8e178a0a1c13310fa0d3446e4021830204cc0108143036a204c0f189130a8614fc1688856836b200c4408f33036a22120f1c2230fae0c5443e41b5808204cc33280212312471c33a81e3036a22220f1c2d722ee207a0dac42b0082172c09980212312471c16b8025002e1dfc3ab87a908fe178c09e8305027246020a1c021026646248e380eb0cca06040ca804105ae0e1c1c688b31176209c45c880703c622bc33a91771e66024c3bf877b116a1d5c3b285cb08fa1f0c3e383a1080216d47064021832a21e40c0888d0266050c28180210a7e453c14087d7036a0a143e582cf0ffd0a1605c80210a7e04cc8a7828103360d3c2fb836711020b5c2a1821b050a27c40eb814b0b8243646db8637056605fc43541b58266220433284d91111050e09986650302050c0da88e7105a137447541b5836a13642738832836b20dc2708906828704cc3328041028606d40ef82d70cea1f048bb82170f9906d60c0804105ae239c41688f311d5050e4408321028610ac0da43219086200a0f1c1330cca065445988b9100e10ac79988b48287200c421814303bf06044464143828606d609986651111050e190833b0efe0b5c3ab80410b9611fc0f1877b0eca1314263855b080a11bc2da86750286077c09e847d08ee1df435e87a9084206d45c2442185ae008400b838d0dde417c7a58401019a190404e8e7c836b060425c83c5060a009400b813907120e2c1c68ed5124637440c1908503de03bc20881b5105110162d880410cea0b5c3ab85cb08fe04f423e84770f521d3c0c0838707120e2c1c6902508e212e40908d230802178c18283c5030607bc20890830fc50cee3bd876505ae1dfc3ab80410b9611fc0f184c70bda0e1c1c687e70676406c20f88f0867704cc301854f0d1d0c8616b877f0082172c33a940683031b0c099c42102660c8419d891a8267) (ReplayFast.packedGroup 6 0x1f4c90a8111065e0a0c2158d351a8e331c68b8d090b360b72215c3b7077e35fc6c784011ad90cc622a845101fe0d442708331076e26ec6528c9f08023272198c45508a203fc38280b50c5a0d442888d351a8e326425d9215198e0cc48438c7c86630a9c0d88a5281ff1c1405a862d06a219640fd90eb07d60f8c1988d091a6a326463e8db1052a06c45268d16816b1c1426b86590ca2144c28885150c6610ac93283e3003a110405a80ff1b5211446b040ff88a61ef205ac6510cb2135c382863308560fac10281f30a2202d457f8c0d05a603fc4d840b586a2194432c84d70e0a18cc215851507d61db4102850f03e613745ef8b01016a1f7c3db40b5840a143c0f98c81016a1ede07f89b28edb08140f98a9114a20b4c07f89428e0b0d4438287ed15291c16287851102da1c1426c84df15451c16288850f02da2a7c2728a9a88570d441b3842b0eda1c14270c7b709c21fba3b6cd8508a61db23f7c50f0a22145454384e717e11c16200870508a611242288d771b660ed46b0476d9afa336c3b647058e0a117c234876d19b636746b583b51aa51c166d487051aed1ede28785110a2a2a2426c8a86885710ac6c48cdb1b321db623687b68857114c6cc436786a2143c2888b7d16f6137453143518a1e14443f7835109ca13ca1a8c4d703f607cc3b681d5019210ac1b3850f0fe21fcc5c9850f06a22d923f9c50f059e25fa3f8c7ef09ae07ec0f9876d03aa032428884d912fa10ac16784d906ce14445c6835116c51fbe3f684d703f607cc3b681d5019210ac1b387ef16c20d445c147ef859e25e23f6c50f16fa14443f3c4db16f51ede3f387b68fa7112422887d319551fae10081f322c60f140c147e7996211a43e9c3bf19311ede22f8caa8edb1f9c3e9842b06ce072c90a87b70ed91f9e2158367039648543b687eb0f6f1f9c875820503e603fc3db86408fcf0d9c21592150eda30240e58cdb09ae08143f391bd07ee1edc1df83b71b1e11e46b447eb86ce0d440e5820503e603fc907476d8a1e1db45be47e7a40a32123b6c76d0fa7336c1b381cb0856135c3f3844908a611443f583bf0fa635823f5cc891b6618b490a8daf055645823f3ccdb06ce072c2158c850fca367422f8da90c5a48546d182ab19b11f9666d84d7077e354c2348da90fa718b41fe476d8a1e1db45c947bd88d2354a3b6c50f0a2213ce26f8b88885710ac2878ac288572af428884d915810d9e27983670856139426c8511171910ae27983670856136c5c1442b8a222dea1b3c4f306ce10ac28787bd09be2df21b3c36709ae07cc0fd81d719b636221b3c4f309ae07cc0fd81d719b60764948850f0f6e1db469e87bd06ce2df23dec50f0a222e221b3c50f0a2a137c5fe8b130f7a35f42008d6b06ce0fc46a9845d07761f921b3c4d706cd1ef687583eb1a1e0a5c6d1476d83f6135c94884f30f6e143c28985110a2a1db45f892bb17d11db627981fb09ae4a443db876d0f6e10ac287851109be270420e8c2a8857143c2898511184e30b42158c168f6f14543db84d909b62f9420d89b88f6f144428a87b70836427a3dbc9b109ca270a279c4d703e607ec0eb8cdb03b24a440d486590ca2180c31c83eb07e2485427987d30fd21edc6a38d57077635042008b6c8f6f135c0f981fb03ae196432881d90c720fc490a81a92522336c30183eb09e6145428787bd0fa61fa422887b70fca12ec3f383bb078a3594628855300ae4d2c9728b7e8f6f144428a87b717b91f4e2888d3b1af6353c6c48cd70976114414d8afe8f7b07ec26b81f303b21964328863907e20fac0eb8cdb0a1e14443de8d7b1a9e362425d845118151ef60d481fb09ae4a440f981d719b6180c0ec86590ca218e41f583f1242a13cc3f487d31aae11443de47d389ae07cc0fd81d703b24a4428780c306be144c94583bb078a455425c86c30fa6095452c42dd851e0b723f4ccdb0a1e144c6a98d9d19b2154c01d839507760f1438f8d6b09723174351805702b201e2279c4d7092e13cc28c87bd089211746a947bd8ca2143c28a8c130f7a10745ef44f39af6353c6c48cd70aa600ec22e84bb09e60e5a3f3ccd1097633623f2cd7f097636723f1c5950b2e1f866a984471a2d1ef64d9928112851eee25291768eaf084c49d440b8f7a1c1c3dd875708151f7e20d841d18251f765768e0e894f129c4fc84ab167d129e25284a714011f6625484a717f51f5e01c8392825304a40a8848e8beb17d49e847d597ee0c6a3e9c201040a01ba035c06b2635069e0d38601250e110c19747cd815e15b414047cb843645a40e947c581ca009a355c29d01da00b435582488253123492285d105d50006000800902511f0e53489d114f62ba453f47c1974a24ec5fd47b58ca2193c1268051040e42340a581472652096a3d9d28707d247ca010c5e909b61b243bd80208f5f030407d43dd8b42120c0369191247e06841ee47ab80964a8a128d39504a11e2e0158c66802f005c6ac4789802e48f23b2c01713c10f7600b83dc8bf3005c2fc475b802e4e420d0c01703411bee00b86fa8e9f005c90f473d802e494a389c0171d451c0e00b8f4c822b005c08a46ef802e30a2374c01717a11b9600b8a1a8b0b005c2c246c7802e4c7a362c01725091b0e00b912a8d77005c87c4695802e451202ec01700b91a4e00b90bc8d1f005c3d541dd802e)) (q (ReplayFast.packedGroup 6 0x12fc97784011a8e0f9c6ae85490fbe31f48758d090136156411980750a1e144c0bd8c99012600c407d89af180903ee6a08705013235843f18479073e0e8434887e08133334c05b8d5300ea143c28980bd1aae026464c83bd1a821854928817b05b61bd413187290b7633c204cc0b7017a355c981851319a6354c03a83bd0132350205ec3c500e902de1e18074813311e45bc4075816e02646318075060a08040f982dc813302dc1df8c4d1ea2026205bc0991ea203ec6a780991ea203ec05e8d610aa2048c05a80b901de02dc1f98c7c82473dbc844805724c502de03a80991ea203ec01680bd1ac2154412386cf0f1e1b4c35686a1016e02d405c8d5d02461f7c6a3855707764d846a08d3525c649ec0e88159026a3262091cd5d18fa1e141fc40fb877e02de04c80b5017202dc7a88d5707de0fb41f08126817b026405e812301f63d446ab40fb81f602d488680b881f7026405e80fb024602d405c8d8b0a1e14440fd87df039a1414301802d0a1e144c1dd84b902b23d4469a8d5d1a8e35046a785570552100402b90ed25c507ee04c80bd01f6048c05a80b91b1649441fc90eb1ea2342469a8d5d18fa289c68b4123816a02e41f683e107de0efc09340fb817a026405a80b901f60fbc1f683e10246049e6d78d7f19121ac46c7412380ea0c143f540fb81323d4405e8075060a1fac6ab40bd892e02de03a8165060a08040f9818b0f6d026603a83050ca208040f98c3f0132062c3de8cdc8133194461f80b501720eec666838100ae02dc64887d322c60efc0ac8cc719ae02f46749251197a08d408580990a9644346714099805e02d405c80fb18ea0fcc67185eb072a03ac38a868701324d6a05ec02f016a02e4287851108ae153c99980fb0e3631d43ca81cd1a963cea05bc075060a459a03ac65100ea1db405b83bf198d02de31c865100ea31d461f876d0cbe02d405c850f03e607ec288928b0776333402b81230a96153c6718ce9226a18ac96b40758eda197c3f68075016e4a2c2a983bb017a015c091d16302b203ec3f48ca481f703bc84240bda3f2327423784591aee334c6b540b78c72197c3b68075251631c464691f880eb1db432f8075077e4a2c64c40758c721db43f680bd0eaa31f428a80b501720f9c6a3809d070600b4117820503e6353c07d80ef077635048b18057080205644d080b700ea048c34540bd817a0efc63e40bd817a0efc6ae40bd805a143c289824905561b4c35986ad052606a405e800b024e056425c4293877e02d405c850f0a22352c1494785a1d634243c28d4e85270924367878f0a9a0a4c8e28d090aae43ac6a347ed8c7202d405c8c370fda31341f08c510eaa31a43588c568fdb1fbc31c8c370fda278c38f86d5053a31e23f7c76d0cbe4a2c61d47ed88de11646378cd318b918e63b686390cbe194466b80b501720fbc6a785532516329498087e99ee6362466984471b3231b468f46398c721f7c3288cd1016a02e41f787df1ea2351a3efc0b507d202e231cc76d016a02e41f7865107761f7c6268cc71a82015c0798ba9053e18e46ae47df8ca21f7c7a88c3e8fbf19443b692cb01e60eec24b80b50172143c28985151ea2333402b84011346269c4d583f30b9619d42f18ce30f5a17ac3c182150a3d1db63ef87e91aae363c3288cdd016a02e43b68c890fda0f846bf47ed816a02e435883ed1b5d1db63f4876d1aad1fa63288f5119b91f7e02087df0fcb143c28984a509362e1a3efc50f0a262df424f8b788fa7336466d8c908edb02d41f780b8897f4c0c25f8d611962112c66d8da8897f4c0c231844d097e3262250c50f0a262df45bc84a10f6d198e24f80408cbf19446608c49005a0814100850f0a2607cc0fd876d1a5a12e40ac83bf1a4a0eec69392e30d361b34918465184ce198c102865103e6097488082bf0cbe08148cb8aae8cbf19440f982672202197c100825d0602143c28984b9141e099c10282010a1e144c0f981fb0316185469647bd82ca1ede2878513140e28ec505476d840207cc24b82dd83160b7205bc0b501720f9c6a3809d016e353a3aac0b507da02e2382c37f0702350232cc0ed1295194e00792348c7302d41f980b885b7349468b8263181e0b6a149c29318a50bce17982da863f03245574005863e00122ddc47921e5138665a8ce3199a331c63a8cd919ba44f423c915a89bb15943aa442b95822b0c26d8ac886cf15442dd43318b2a165c1988cd886a3155c2ac8cd121d632e2198c44719790b7628785130c2903fe3ef8bde816b0d9c05a835109c20b7422a844901fe0efc1db85110a2a32ac6b689bb003a363c2e084010a7a0f7c6bf40ff81fe02d426b85c10a7a194c1fe42dd8cb21c1432884d701fe18e405a8cd305ba354c235845d194e36743f2824b0fd10b7605a8cd306a2138416e8ca7009604e400e833119a636242888515080235f45cc83de85bb02d41a884e119a64bd41e08c5d1b120b7464283e51afa10041da8d6a85bb081428781f30a2202cc0d680ef01f6251c26c894481ff0d4427080b519a603fc16e8d5307c635f46c4840106630edc6b542dd8e0a02d43168cd301fe34f41a886590ca207cc0fd846b08ba329c6ce928b06f20b74928832e85bb143c2888a1909b2139c53c8a53066e29ba07fc7050af202d4316835109c219640fd84550892114407f8331003a) (ReplayFast.packedGroup 6 0x3e344eb8deb1ebe00b402a80770d321a8c344871f18b23e0c1f183b71f0e4acc7c2421984d603f45574133858a09ec09982190d62477492d8f2d1bbe1f3479180eb1e4a213c2c7836f07760efc7908f1f005e0262358c09504310b1610c813304f61ac404a91dd24b60a7c70180eb109e0b141dd83bf1fda2eb47f342c59c0624648a88705200509467308e5f0802398a10cc13304f61ac412882c51bbe1a9c9479149262649bc99d8f2d014e4784745815d04310b161288133011e1a9c8a49313217649bc99d4251826609ec14f829d0d4e4524989926f1cd242ec0238f511fcd04ce1288095058a09ec6ef80eb1dee0a2c716828d1e5a3c94427836f07763c8402b83eb1e461004099873b877e3c7a099c02f00ee04cc34c436f84f6377c48c86b10e763ca2128c2c504f63bdc1458e2d051a3cb435886a700a619241be928f22920dd41bb931303d607bc32583f307e20fac3708f251e56134c78f8f2313a60c2c1288ddf01e600bc0b28f2907763c842008099058e259a128c263078a0ef47778f2904a23c82162c28704f60a7c7c6832b07e23d447c1427b858a2464144829b04f60a8471482a31e0e1ac41b78053012a3bfc427873d07763bec5e383eb1dfa100459482c717751cf66ed8f030e774544382c16513ed0b161508289053609ec71482a31e0e1ac4353837d251e45241ba8377262607ac32583f307d6192478284d313a60c2c1628ddb02ba3a1c372ca4723c10b161de8263078a3bec7768f0304a3128c128427b858a09ec223d25b23b9105e59a82c717ad0b1613d85650d4e4c4c2bd427b983e029c13e89cd0d620a6c15187cd06de0b14075891904f609b46f38417001e010c12d8e9505e20574223441785460a6c7a08c1f06de1b9406c825700da105c79f810104463d1c2008bbd17360c2c50b46e586be009c12d819f05be0b5a13dc0a704fa4b541af803d012201fc37282d704f6283a162c7050d620dbc4ba82c516351c1660f80a705460a6c358928f229247849278e951bce057449582c513e91ac6358829b05120a8c1508ef51e36496c71546f5a85e348235dc74f01711ace08880268d633c44143829f053a3df47d6925b1c9d1a464bc892b024a24f2347c7c11771046608c8a748d17419c14f8f4284f70b7c13d80268d0f2ad455c83090081199e0d084d08c1b0b3c1698b668c171834305906e8c73154498c4535853a14d22f5ce3b0bd6452a124c58f01e2092499684268a6b18e429885348cbf15342a88eea8c8f181c323463981e200cc67686388a6b03c404e85350c7115d62c785748ca319f42474639806632da30cc0c1004d17ae94390e68b53080417545698ad20f7a2d3c5f909a513de2ab83830a92165486f90da806300c427b8cb68347068c0cf80268b3f0574712455f805243a229dc73b240d14560f791f48a270da40a580b88a2308740fd450fa2da15941fc44e18d7e47248ca44bf864643c2250c45d095d019603480650171111e03d830f0dfa1a7a102c205079f06f405c4151892244fc0a8813687430e841e78ee108d23b121e7c45108a63b2a1d0ca711dd10e7e2558675282e42fc0b540ad815a02e21c0c68f242d01ae035838102ca057c74443819bba05846e4406b9ef63792006c00d00d50ba600682e886ff00342af4351801a3602198c00d0c310b760068d1085b7003456f4293801a4b0a11ac00d0e7908ce006898e846300342d4422f801a167a103c00d21150816006932a82df00340b74201801a169a0fdc00d24cd05ee00686ba824f0034934405d801a0172091c00d21b103ee006879a817b003433340b9801a081a05bc41b23822faa05ac1250952276204dc00d037a4dfa04cc40100ae1d1421240758472018e2bc8546801b01d404c838f001a048c05983bd01f6026c2b880631922336c05e8127016d026e07d807502f602f407d8075001a048c1de8099013600d405a80b907ce018c0938ccd19ba1f4c668839308f2027420087150d121c841d181f38a6e0f3a0bdc26919c5048e0068099024605ec6388ce5017a32220bdc09902f63d4400681fb00e905ee03a817b02fa03ec031812682f702d497c80b8824f003404c87d308963372091c127024602640bd854b03e507ee1348c9083e701d413480b501720fcc671417b80ea098c03a83bd03e605ec0318ccc83e7018c65a417b8fbe018c04d809919a20e4487092b2824f01d4091826918e9048e8fc8098816f098c270400d801a026401c83930862433c22c80bd1b66334c6ce400d801a01d413487150d1203ec03a8ce919a6336405b83c519b902de03a83bd199a16ec05b406384d201d2006c07504d203ec031800d0132153c38a837f00ea0cc40938ce306a2098c65a82310245049e07d8689013601d405a80b907ce334495980b784c632d2031c07500c64472006c0bd18660264237854f0e361e5438f86b50e2a040c01c8d6d016e35ac2238d1b0b2e31b400691431bd9026e04d80bd1b1d03ee7a88098816f02642378039016a02e4287851121964a9479d409b816e026c23c8d89013602646698cdb088e366468f8ca50b2e31b42518dec816f01d41de8d688137144c02087e516f1026605b807501320f146ab40999a9e01d41de8099097e03ec04d84a08247155429d40fb813212fc6b080751a4a176c3b4409b8132358405a80b91a82))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4cc15783bd1e420fac791821904c63bba10cd2b30e561a5c65f4123a3ba026410c82a11c6a4cec19d85650266048c71783c3076e0efc6dd8e3124be03cc71b8e3507c615ec71983ed132a10041958e388247026410c82a11c6a048c6dd80f3005e026410c82a102660abc29b8e2700aa192229bc09926760cec2b2857b04320a84099835f05660ad42118e3d04a609842a78e251c564c4c4c692248247026410c82a102660ef4718925f013208641508e3526760cec09982631c4e0abc65f94370dbe11dc39492b3024638ca211c36b002e15ac2bd4219813238b479280f104323bbc99d8133055e108c6ef80550e7a4bac78f8699076e0f8c3448f210d62457a211c09926760cec09982191e4a3bbc91c82af077a3c8402d8555197e1b7c3948422843302641318ddf043202647928e2d005203b499d833b02663c8492f805700ee1a6435186890e421c7c21185370a5e4cdc78f83e31e461ac461a44239e420ea41d3847702461ac210cc0991e4a38b41318ddf005203b499d833b02660ad415983b707763c7c794821907fe1b8414d83e71e550a6e28c845d08461c641c9421981320eec794933b067615941af854702660ad41b591910af61bd42b58261244a3cbc2ed8f10824702bc932914b07ce069a04cc13306be0a6c143829f053a08647348f8d0eaa036c04c82bf02461a523b4c115065d048e06d82bf0cae029c9988f6501d6048c7f383c30986380c19785a3223e4022091cf6501d60abc2a9876d278a380a04cc1330eaa03ac14f829b050e08647c6829d1cd2048c7f38ff90786380c88d9105005a0f942098ff107de40141db83bf1fda400c20080990a321bee1688bb88247048c701855301d61bec9bb8fec8df70eec80180eb1c4a05941308fac82470ad406d80a706d600f403080f70df605ec0938ebd02463ff23aac29f05360a1c10c8f8d053a39a4099876924723fe43cd8fe7008e0f0c1f290bb1c063fc41f780f30ea91e6e7b282af0aa61db470180550f0b03cc9a5476d877a312c7f6476984c6380c7fc80f31ea23f9c02390bb07ca0fbc2098ff10eab40147fc83b7077e3fb48018307a6421004195412388b247e2034c0a70246070c034817a858b0c1c4c5425186be00f492782c50f110866099825101b61cec12882190aca04cc1af857b012a477412a84c31886029c8ab8745818e009c17285468e77014c15f47058d02014c63246f58af6426c2a386811449094610c8565053604cc1b5835f04a2310c1f8857b07e617dc7a88fe11fca1bd40298547057e15ac0fb86371fd2455c34082f71fc6114c90746f58aca15ec09982631bfe098412980f3262626fc7d4456b8c3e08ba1b7c6810b890b1608881d684a308642b2857b053a0a6c0998e63058a39741db83c3077e0f8c1f6925f1b7e1bd44ca82511cce03cc195c519134d0b1614e829b02660abc2a98c590e2a1c7c36b86a3058a36fc079934b00f6015c02a8e5f1c7e0eec37a816504c2393a162c29d05360ef472f8263197e38fa13fc51917f109ee02991b284330a6c195828707e23e0c4eb828705360cac1f58f870aa6316438a8689043237ac079827b2696389402b8f8507763e2c0b282611ef90866143829b077a3e1495982631ebd04ce13f8705043204cc162933b06de0a241518f070f9a4b54053827d1e8214f4130856a86df0864162933b02660dbc13f87051bbe3cb41468ef70f9a4b54053827d1e4614f413083131dde01546ef80eb09863c9416b858f21462b747458f1f00560edc04c8f2086df09fc3828219026609848ee82c506de0a241518f070f9a4b54053827d1e8214f42b5cde71de601541af8f47109e130c16b873b1e72011c1db83bf1e7e2eac7aa92b3004e1cac08886a30f163a521b7c219058a3cb41468ef704fe477496a856b0f9a029c3828ddf02660984777805500a603ac79283890b1e2b7418f8f1f076e0efc1f786b114ce3cac4728be1153a2fe2162c21904fe477492d8705058a0a246ed80eb02660dbc130925b1dda015401780770d461c7c1f9934b07263c142a784511e124abc78042c5843209fc8ee925b0266098407587051bbe3bbc77b82b1058a1cf602a802f0c9301dc34c86a30dae1c7c127852f0f3109fe5578705043204cc130831304fe4cec32482890546379c7838ef325aa029c13e80550a7a1cf479c8f470e7703cc39d473d808e42ec10f8d9b03360fbc85181d68e774d2c2a785c11eb9192613f8649155e2c940998261225a1c1410c8ddf1dde3cb402a8f2501e6163c4e28add0e763ca213fc64900a604cc5578b2504c244b41b2870504320d7c13f833b13ae1cf41448eed1bb6015407987450d0217c41f985790c6e08bc2a34745867615ec1f892e10b523314784473d9bbe3bbc77b80f3056225bc4b68929083212ac4b38f2907d60eec207470584d604ca358cf2308023c8219dc33b05120a8471445a99e3e0a2477c436f87e23be2162c3f11e3d0866099826104d608641b7829f053609ec3e6925b1fe23fe47018f65005a03cc162427b850e0a6c4eb8deb01e609ea1b7c29d053e0a6c1958e6904ff49542b2801d04fe49bc189805306ca1a042d487d084330a7c14d8133043209ac13086a701d609ec3e6925b1fe2380c7fc8f65005a0b1602a80770d321a8c344871f25663fb41db8c591fcd09ee14f82870536) (ReplayFast.packedGroup 6 0x16a42cf83a08b5341dc81a905d1f4e179483f459f88de11b4818411598b60aea044c5650a8d01fe62286570cba01fc04480db055e007c1b5938501ee19b408a81270b5d0a762cf838522520bec09a8e89053a387a2cfce5b053a3c7229bc98705a62e8a250c97f05a62e3a212c2d31331108e2e293e5070a108a20dc42516ea106c4c0442585a62b9a211cf1d050e3e02162c03d066a0b3c16882c487bb07f40fb832b0736047c23843d1a4860e1472543a9817a0ccc10085d6870b0e141c9c97905a62dfa1c2d2b7172e0b4c4c2432b855e007c1b586270af208c42a34307807a0cd416782d10eae262a17dc69105a63552151c61b0c4e02f2150c0cb06b10a2e1858a1e850307c4101810084ff0b0c52f4099813227da099c37506ee048e0f79212807b00f409182a122920bec0998269155e4854140413385f6048c1509149051600f4134921503b60a043e5827f054604ca17dc24b00790bde0798adc85d73adc6fd815f1fb10a86133803c84ff09fc2818c828537047c24285d68503330c9a04123851600f414d8b2504ce24641ba837700a607ac0f681ef0c9a192c15f8301049642b4008801305024f940914281a6620a04197853d05d50a6e145803d04d2099c029829b155e0dac14682bf057607dc0f781fd242a060c15182a102650a8e30689c685434854026805306be15949378c5b0a8e455c170856b0b5a283c4c1920e8537265c01e428d808a4442144c2891cc509f605382d704f90a2e12e803c851303c40768e0084ff07dc0f7921503a504ce09982a305423962091c12305120a84721421984320b44a1a425182ca05747724219925e0b4c51041e596aa0b4c49641a7849a014410082fb06fe151a099ce4f054a3eb2091ce4f05163df204ccb5505a2105c163830b164d00f60998123034e00f41f28099055e07947778f231e4a08641db8f2083cb0fc415782a31de63d048598219076e3cfa01ec1a703ca00f404c8133055e09441518ddf1e3e3bbc02a934f15b9094679c8de71de61cf40798f4683cb048c1f98133034e09fc04c85370aca310c39d81f703ca49bc382915705ee09420f2c73b01c607bc621827f270a0d7c8f086c303ca49ba13fc0db0e75069e09981a7007a048c04c911b220a0a341f883e507de104c1db83bf05360a8c7928f2b1e521ac42c7827e85373d1c7a08f591e7e3d5420085190df62fe2146c1a7007a03ac04c8393051a0c1c14d8ddf06563cb214dc03d01d602641518de71e720a6c2188f54853704cc04c82a301d600f46f380db23a6446c1d4428d872604cc0d380db23a600f488d81230182032406380eb01320d7c14d8ddf1e4a3cb478f802f22420a342c787150e2e3bdc3a3873f084a0ffc1e883c71e5201b48c8802708ee044c0888f271e16112c1c243d187fe0eec3588a4f06750a6e1518de71e7200bc14d83d1078e3d540369191004e11dc08981111e9e3c3c2258c0707090f4615183a987763cfc02b802f269601dc29786990d120ea423b84b88727069c099803d01b6048c2618d3100a60af462180c106be0e0419782550e890c1e04c8e9505463a2a034c0a700d247820d3c1a7007a048c04c813307a20f7414482a31e8e3c1c6f390bb01e60e4c1f283ef08263d047ac83b7077e3cfc1838f54872700f40d3809907ba0a8c6f3813306d6048c1448f0705660f4485d80691d2a00ac7a380f31e7210c47aa83bb1e7e015c9a580770a5e1a6435186890e3e0e9c1c9840108d63d041f48f5885373d1c1ff841324be0fa41dd8f5905363d521eec3d1034e00f4091809902660dac1af8ddf1e4a3cb4079828d0b1e3bdc15990bb00d23a2c21183e507de26d42098f2b08da11844d484551e5e3ca435883dd1e4d108e04c803d1bbe04cc1b58123034e3cb41468ef7056601a47458f2501e60cae1958f1e87a3069c01e8123013204cc021804701960f4414482a31e8e3c1c6f38e951e7203cc21182d108623d541dd8f3f00ae4d2c2a784a124be3d7419d85a122d912867a384131e8210044a0899104c20d2498989ac8863057c218911300f5108e4a483430692266c4e5826126250f466ef8f251e3e3a2c79680f30657152c2cf82611e21069e09181a707e6159409982b300a60d7c1c0926f084618dc34093e884a33cdc90741e383c62dfa0d3c1230266014c99483f1007a02644eb82bd0b520fac0fb81ef034e033423883f303ae044c267832b05123bf46ed8f0504a23c02195cddf1e463cac793825181e6114425d89b0834f04cc0918b7701320fc42d4803d0086069c1448ddb01e6010c74380cb07e63c140d7846b1285069e1f58ddf1dee3a2c0d383f31e55069e791846b0fae1c5438d87210ec245041e886b11e4e464423b84831e52057c28c84a0807b048c01e813306be098c9c28649024604cc131938524720cac1518099055e14dc1288f471de60ef479f9437043211dc7a0856d22960f7c1f481a684a304cc0918263270a14dc9278c4307e61cec0cd81ef056e09448ab926e8a6f014c15d432b824602641958f2d051a3bdc053803d02660d7c13185370c93036c07b8081288a0afc013819f0cae1da229bc09904c63bbc091832b1e5a0a3477b80a702660abc92783c3077a0f1478f8f211e52152c1358cbf286e452436f92250e3a126c1c8433b814e15b48a587b307bd0cae04c8f250246)) (q (ReplayFast.packedGroup 6 0x17fc2a3827b803e0b1c401422f845e16fa0c7c497007a02cc02983650afe029c16e92d5254e1f3419183270a7a0d342df85d7077e121426a850501b23cdc14f85a881b300f419a881a80ff014c04c8261188a099c03f92a701b23e5a083c1df140d036604c826704d6063c2c3815f00a6098462293b3058e129c4fe407f807a01b41a68099062609ac13380530452130c080807f031e161c7cb815f018e036436291e30fca151c87a83250ade0fa41f285bf0b3e281a06cc01f058e205203fc06d04520264135810101b20d944278233098600f41a6831d00a60984622831304ce08ec16e92d5064614f497085d70b5a047c21c8505020e01fc9d9411d8eaa3ba204cc06d23d60254064803d00da08a4125826d06ca130c4278101040e031c40f407f858e129c59d89fd09522d2a036d1dd00da09840298c4527c501b60368223012201fc125826d049a01449f1825501b605ec13d407f80da024428a919680db477404c8387007a01b406d8d310af618b400b811d04c601fa08ec387013200f40368d310af6189c1b5861b0c620fac06d80172352104c1f88053188a28948c88ad680db025404c806d092e0fac26180b3070e00f41f980c90b4e04748e7935c823b20a49a3803d066a204440e82c3179d01b601e8099268e014c12589f7070e0cd41f983eb018e032406083f107120f1c472827f105201b41828409101101b6136806d23224afc08e802682a701ac14f825105d5026604c91dc82330ad41364099812a032401e93f90132046425c40998192031c0598119070e014c12582d1013231141298255049a09840a983e507de185438687450f71054e12680b3078e464420991c107d21ee430a87448133046402982d10496030406480c7016600f419a89f704fe0b8c414828b1f2e0c1404c857f0f9a09b40a9838923220f1c1f7942710224d2440685e5153a1f6a168c22b11ca474408083ef01b22b32145c27f13ee02cc01e833505c620a47cb857f25aa1f3429e828b07de509c418428b905200f419a83c707ea0e7426b90fd082e2f241428bcb058e2cb208ccb5d23ba02541c380c7018202cc01e83350876125c25883bb077e014c14089d5178e092c9f18c452366094c12a824d04c215fc01386850b56151c8b68277120a0fd43dc84d70c5e1f2c242811919be1a5470382d121fa0a2c8bd8a2085a31084347858f08023f1a145d0fd1002106442c8a748233275401e833516aa0b4414586790a3e1df435e85fd0f86106408c483190224d2420485e4905f0b94013443b807a4fe406380c1087609844179245063520be1c383b1004e33ec18d443b84960a0406384c3018202cc1c3826d049a10ec9228b1f078e19541f283ef09a61ee44178745807a0cd4345883105a2163c83c8fd90e8a0a2a418cb5508422a747eb443b80a60e1c06380c1007a0edc1d88027023a096c8d9857f0d0a10ec3ad827706a520be9d982d112211ee601e83350bca0b445df8bc3140e17cc5ce443b88761f2c645468586ae1a1413b875a823b0474869463d8cc207fc24941078dee18f483e8f551f4618e40838c7a8c7b0a7c7868f571ea6041c2cb87b90c7a317a2fec5fd235a2eba416c3150d8920ae1bf857a90534eac16882c71661180630093cc904f15e439f45418a8215ea412c23d004d208624284b8903f4de4326868105fa0bfc1ac82df0d8920765a48a5f168e2d349cf89fe903717941638b3b14ba2cfc97e8b3890330b1c2f2481789860192408c03d066a0b441638811082e2cc497e8b2e8d0b014c34280bc902719541928302901320245e082c3167909fe408827f14f9204616882c714b5203601e83352782105a0c7c18f053e4f0a3e5c61d0f95202e95e81ef040d202616882c716550f4651983d0900f1cfc05e48058a0a0fd2401ca0d0fc2010238bc7170e0920065e78bd682d703cc0b54129a1ea04a23ffc46b08de3e623fec46b08de3d6a3fdc46b07411fe61d0846f22e5167e2c38f37050e0a7c2cf8f9a8fef15842fd85468feb28942a347f3842e10323f8c46f1d050c2618489928fdf373407980ed0f0d0c264db830913110a2e5d0828b17a51fb60208b51284a2df23f5c041142249dc5ac47e9a366193c9bc47e5a3c60ccc2ff854686df0dbc8f847bda7ca0bec3de47e3a3e2089439d868106b11f865328b8f273e2e2a3efc9a1083226ca3ebc0ed00f509461288dd702c238623e9cf7f1b7205846e147d1874237340ae8982824f049c8a94697843248940f282c50d2e14da3e5c62901791f063e082a505d51f067bf8dbc8f7b387c1528eb68bfb4bf42fe47b783a242ea3d9d25f21cd1ac60e88cc8859f1ac416782d113951a5e21284ab0d2d1e6e3cd846b08da3eea3cdcfb708de3f723b6c4691d691da692e926f069a4a6a3abc46f08da40aa3aac46508ce1184819474594f20b4454e473f8ba6151a39dc2af003e0dac13a8327028e02e2394ca5720951c667bc9437208d1c5e89485ed8b8a0e142f6470d8bf20684269470585f604d430646fb94860b4c49b4587940a161a37bcee5053e3a4237accbb1d011b7e11785c08d63267c1698bd88d2f49dc37b87a517924d42212c70d05a2109234acfc1053e3c52324cfd9053e3c622f7c5ef27a9183657c8e1d054a3a522f2cc19152228c4609939f181910865218421185d16b606380268b53) (ReplayFast.packedGroup 6 0xa941b5801f007a4ca4519824b008a1a0c11686df0f6207448d382fb070a2bca022c04f00a60a9400f81e9007a011413082bf057607f418d825106a614041aa4045803e086491282a5008a0f14125849704da093412982c503ca14dc13d813b19be03cc4994045807a007c02982a5265228cc0278045016e03d413082bf03de14b400f92250432007c01e90b90a4e18a4167920f226a12a42d98f57053e41f207ac01f06fa054c10c40b799921ac4990404584ba011414682bb0f6e4c82027c01f016e041c00f82a5016e098491c826701ea09ac6e38053057e07f402783b7077e3a045758a4517fe03cc24789c50f5618340af8387064d013e00f82a5016e098491c826701ea014c15d82bf03fa013c5758bff027a4cfc01e834b0269013e00f82a5016e098491c826701ea014c15f80df03fa0aec01e938b04d60dac0f4804f0f1208bc5758bff027a1ce41b982dd04ee0a0c174853d053509de01e80b7003e099c07a834b0e0904f600f82a5247207a401e842504320fe45e4914b04a204f2117c0b704ce03d4135860d0bde371c740815f264903d605b80f5003e041e18c93e881eb00f41528053016e098415f80df01660aec194938b060a0dac168873906e60b742e38107092e1b7c117930b229614f402085d7090a135413b91290c6603d426b85b904fd09de00f81e9054a02dc1308053057e07f401e82d106e60dac39c822f05d24e2c06f8a33020e0aec16e930b0a7a175c242811f05421e22117c03d054a0dac16880b700a6098415d82bf01be0b74083801f03d209dc3ad84b8820f0a941b5803d016e014c13082bb057e037c16882dd06e61ce400f8a33055e041c1db804707de42ec9ec91290a7a175c23b822f05b509fe193801f007a0cd451f87e0845f02dc130826700a60a941b582af003e08bc1c293b30e520b4c14f8979134a3a5a083c28b054a0b4439c836b007a02dc029826105760afc06f82dd003e28cc13f930b0a7a175c13583c7090e170408381df008212ac5be428b854a0b4439c836b007a02dc029826105760afc06f82dd003e28cc13f930b0a7a0a2c2eb42db80a6007c11783850e310a2e05b826b04ce007c1e3868b090e17040ef81e284ff0a941b5803d016e014c13082bb057e037c16e8267003e07a413b834b0eb6291417d86f684a309dc19181838e7e0c0a09ec4ab003e0c1c29b9417073e1eb43c1939b01e6264420c899a816f0a2c05b82d1003e04f48f886810bd904f614580b7054a28ac1688739003e4f9205bc251012e0b4412891f10d02089401e801f00a60a949948a33051607a4136851522d21ed4150801f04a200f402982a5265228cc0c482d123e21a0439c8515057a08940c1916903d20e142e283bb027a0dac3a684970c961934334834b04ee0c8c2a385af08520b6c02084a1054a497c13f82d3169e17743d687830eb2308423f80b684ff007c13f801f083624f4202898484ff2d3c4a487c7136909461688053054a007c01e825104c60f0c66486b105760d2c9144251803e0a94168873905164f9413d838907760efc66f869504a203cc02b802f00ee1a8c38f912118b23c6a07ac01f007a0cd413f82d301e90e26145801f054a0b4439c93e5007a014c9948a3302a619240208327094a281a1c3c41912610c9e00f86fa85d7007c12682530d2d0a2e02982a5007a09a412e82bf0576037c168828b064e0d2c1754327809a0a0c192c53d0a1d0bae00f82a504d20974168828b0e72485402982bf0a2a1ef2168c01f27d10b1e8b49247040d0b0e112836521ee44dc10342a5803e4f9a145c24b04d909fe49a892525fa24da13dcddd053e37ea128cfb9053e3c4a03fc07f0f8107fe2b78546812307c40ff81828103081c136406d8102479200fd1dd003e01b401e804303960944048831901b61f8c3f44091803e010c036825106320244565824b04da08a41b2919709861b1410381111ab5094601e92f3003d03d652191b10cea292206cc6750cd630c204cc0f501f619b203fc7d3054a094200fd1dd00da007c04883191596031c0608702803f01b401e809906e6007ca1480c900fe007c0368053013209846228313007a099c1b280c101b2161c16e92d50a7a12c42eb40d99aaa0b1c58e945d13e901fe00f852d00d9007e064807f00da014c01e809904d60fac1308c4506260dcc133827b09860efc92d80b300a60d9401e83f304fe0d64316861b0af216d405e8497097203643ad84850742007c1638d5484ff0efc1dd849700a60d9401e834d237608bc2bd921706fe0ea4242847701b20e8479b8e9b1aaa0a1c16387ff286e3e3a13dc03d00da02641b9805306ca01fc13d83590c3602f4316863104d60fac059833507e215e426183c709a643fc243875b03be206400f427b80fe01b4029803d013209ac1f58261188a496c189837301660d9419a834d045e485c26183f307e24ebc19990f503be03642f282c7094e2cea03fc0c900fd063e2a7855316663d7203fc03d00da0d94029809906e60c4c03f818f06b21b7c114826b0202213c26182e90166031c036805306ca00f419a85f504f617c436280bd1042047a0c7c06d0132099c189805304c2311403f818f007a0dcc1358365069a08bc26183bf092e02cc029803d04fe08f487a83250402151c2b783e907b6167c06c427f807a0cd430083330bf6))) (q (q (ReplayFast.packedGroup 6 0x1c16832906908a6417a381c67f228d1a4e0708414817728e434980ba8343068426a429f948e293c14f466f8cde3d0a37dc1ef21711bde33f91a88d1f1a3c0ed46f58a5e4e3434c42b983de14aa069c2b901a60aea377c4b90f020c6a0d7c1af0362388235cc31b05821a12358c471057108465058211027e2d4a353c7ed140d19161af864505b9084602086970d4e2df45a98a0b04222e4a353c2171202281c50893b114051a5e0208979130a25cc49581e712fd1a5673b80ed1c211a4e251896a8d1f04dc08781d885fb001c17e42d38b4e333a032c06505f20b4a345c17f14810c5e18b86858faa12e232bc2bb06720ae432e865708e204445ea467988e20af233bc011026e053c088830281c303843e2466f98e64072068c64f01a119b63078490802300446774669932626e41a389428cc702c433e4195829e0c0a0c0c18103290e0e866932285d71f9c5c1418183020e0c23482ea870706041c1902e89b313648e54629843618a2324c64d0c9119868638614832b36d40ca9033089641d232ad06120da115c80f44df9546137c54d46498caa19743fa464583b20664361462983b645341764619963a2dfc16689788c1f195432e86610fe90bae22990248423084417545f980822b0c55a8ae913bd13562fc84d48c1b3ec422b8fca86870d0c30745dd8cea1e5c33a85dc8c0303b470a4289851203c40798dbe815b02ac05645ff80264d922d7c3fd0b5e0fe22fec1730bf708cc8f045f7a1a2395a2f7c5ef01da374c2378e1a8bdf1fc471145ed937a25d22f3c79b1d521db475c45e5924e25844ae8ae9129d177e01385ab0971171e2fb83528b731e942ee45b59f623d4478b434181e60d022d7c3d50a0916a624991f7163d167e07e83ef11c9161e6fa815f1d5d122e33f86310a49049e24581268aff012c389455d83de460a29bc01f2809147e00f82508a23031c30c450f9bd22d02268c5d70179129e01780391b951286899849288ff015c828444181b6517a21dc585081d051e0b684e5028d047608e82d0886314f42bd44259d1e3a3209ed01f25723d1208ac13d022a0aac1568f24874317e426842c191d212e214ec29d074211b416044238cfe1712210c8270c2e014c05e441b81f604da20bd2b71591102e7d892b91e2d1016316931287bf18b465943dd899611021edd02325723d221e8c82706610ec69f892e512ee10644bf433180a60cc21d4cafb073f4b944a64153a36a054a1c4c369100d0e1e7fb8e7703563b621c2c43d07bd0e0e228907286930b4495c8e930ffa3a5a161d01d25723d0a104c263058501a695e8068816b082405a434389be102a175c66b05d5005e1838016846b086c11a4341803e2ea219ec4670ead0ace159880a81af035c3d742e98cee0ba219cc3070d25036633980d8864f19d43dd40838292020a183d45503d1021e0478087012a07a401342fd805e191217dc38324110bae18589e485d3128c2ef42dd843644ea16dc01f157902867ca90451eea4194050905685a703a405c411d88ba0472168c2d10eaa32b2168d02b205e11b4763411d88c60472167cfb11d5e11bc7e842978b460a5a162c2ff05fa053a160c4550ff640a2152cf1718e63ec2150cf1918e63ed214fc67d09210a768b987f923160e8214dce49008101867da92b91e310146126805100c2205a14bc5a1023d0a4e3048e14818b02fc0628026851b2b0c020936313bd0a2e1ad851106a90a1e00f82f484ff0d0456d40598672016213dc2c106b509de10a840c84a32b0c3318abe847f0ec4386422f8342133a10cc66f22f908063778b2082a70a4c2a3414789b22a7a09ece791e8e0a9c7fc41159c6a0aa473140f79f260a3c7fc40f59dfe0a5c79240df895616e2050c55d0142100411f92b28133051c01380fb030d013e027809914da0cfc5404099866e0d14539404f86860d2419e8bb0808b441418d403d81ee026200fc045003e00f402782a504c64e2c91c83c303d2014c15d811524de1fdc13a834f0c620cac66485e6809f011400f803d01ea0a9416891f10632193c340804f24de0af406f83d10a2903d6022803d00a603d4152813d04c20aec08a834d24dd04f607a82a50e7204f40298153057a07bc8808681003e108a0f2c0f30861054e022801f007a49bc26e834d18864f9414e40f580a604f4022801f007a1a9c10c922502a60af415d81ef01be093413082eb04a60b140f2853728760fcc51980f5092e04ec334852a82a7007c353836b00a601140f4803d0aca49bc313861b017a1cfc18d801f03d201142b286a706d600f4937861b00a6189c05e873f03ca18c426e9225043204f4136824d05d60b148988537132a483c49f813f24ee125c1df879b0d7104f600f825d027a014c15d93e6827b011401e921504ba099c00f81e91882159493784dd0ed2189c31886a70432151c029832b057e08041ee87d1241d041e3e683f681eb2d5c143806a80ff07f413082be809f09a412e92150a2a0afa022c01f009e01148f693e8808b007c02281070e2e01140838e3b00fe013c152813d04c248e407a413d808a041c03f82a5003e28ac0f28253078a09b2083c07f008a013c02982a504ba48e415d80f5877e02de1fc83fd09ea439a03fc045009e01fc1be930d04ce007c27e85ec80ff011400f922504321bd41338269242a01fa022c04f00a6) (ReplayFast.packedGroup 6 0x9fc5784317803e024ca0d4301803e014c5728b03188a4e2217cc5f50ad218ca140c4870b4a175a103c31b06a60d6c40986328127024c10342238892117c8314207a4c2024c07e822305f204041409103098614540219215182a09b41038d5b28390be6111910306325072163c04115862b0497e8a4a831f063c88b42c18c66171c31d42b38eb6125214acabb158610645624291862a0d620cdcfb118da3e720c2c551210100167ca90011f4241e47a990710ab2001206fc94f12c21734493895d01be2582094d2450251032e13581e90196490c316861f033609840c285c124a214f42ce85a117ee19b489f81ed1479061606592430c3e185c0f481852486185c30f836506260a4436384d08337032c921861f221a07a40cd87b10a564efc0f884208337032c92186170c3e07a40cd84b50b82494429e859d0b420acc18d8295143a50441c442b38196170492183650523014c2b5419b85f2032c921861f0c2e06162e0859d0565032e148819b058e032c1608703228e492c11384310c9a13d4a108184858f122c296923706b50b060cd82910a5a0f1c065870324de0e2c557419b852212c425b80d305824efc0cd867f0c6214ac0f781f980a62ed4557419b852212c425b80d305820d6c1aa819b09fe15ec937856317e607e4221829d241d0b063d886830c620b02148c537058e0c04133831901a644a409a863105210c0629b82c7063244a406982f9245a0816318836500a6081416d42f9863212e2175c43124de0ce455742c788620984937833926d908461088960858310c41b283130bae20aa15bc5790fe90ace0298aaf06d602f214ac6ef09720c6c17c84948523007c1a482da8423007c9b88b14840b0a7424282a2837f06fc09841f9a6ce04ac1fb41e1853a0b6a09ed2b91d5103c6078869480f304f424740098d42002403c41db97c626dc20e8c188287050c26c84f31725026e0fc809a800b0a3c002411d892e0472072c0e5158d07661a6863483af07dc15941c78ace0ada0e0c23d0d65022611d8088837719ac30240218a120082048c091058d069e11e81a68303010c102409b83d6026a0a3ca8d028e137a0a1c2eb16f9034e069804d0197034c0dd80cb0a6e14b400f82f502860994125921505b60b442f7894c8287007c9898375028610c4937857b242e07ac0e0856309a610fc0c0895716060b345544143a6260dd41bb84310af6485c0f581ed0c9a158c24884d3088a004c85640d381a6071c1f881bb0196050c0e9c52d132a149c21881ef002e2aba0a1c135003e050a069c1c707e206ec1cd81e903b604dc00d80d3043e14da0e3c0cb0a6e14b4143801f038d03fe97d80ff0fbd050e525873f028506ee06583e703a6097413385370a5a0ddc1ba81bb0c9a07b4180801f075217e20e9c01f019614dc29683ed05ea14b40e3c73f058507061bb8cf306e906ee1bb83750c9e4a4a0a7c01f1566258c1668b16827b07d40fe866281ff107c07f40fb8862005a065c0cb225a14da069c74f03b1032e1df80cb026a034c894853681a7032c069922d027903665648a4b09d22b0a069c13d060a10c40658121092e07a40dd83f3008606f406181c3038e010406c814f06ca0c4c25c813725461a5c33e801b01f607041d683b101d2084410b852301a61dfc12686f90d4e1fac2728654829f07a418d8369029e074c25c868b2546175438c8316838f010c92d81d30626428c0e341d38636094c3458684837704f421880cb0a6e0c4c851801109721d540e38431242a0f9c27d916503a60a440dd41c79b364a6a0e0c495033319348c9413d819604d40659215027a010c1f584b9026e4a8c08890d32292283c0e985b4827b066421880cb242a0fdc2b184b90022070414a813c8383452c3e686e912d2428c1c2413d8522102c09e829b03c210aa0ccc431019648541f381cd038e13ec25c801122ca066485181c103a710dc1d841c183760a4494d908f06f2283c2da41bb95922af495b83da833312e41b490d3022204d425c81370382071c27d86e902ae02e416081ba81970efc0f485370332032c0cec6810be218da065c1990a6e075c18981e9086212e402080d90196007c05ac0411592277c5258abd156a4adc05a40cb83b6032c705821f033a464a0ccc53706ca07a425c81990af21894307833083330fcc26b853703ae0c4c1828497086206640e98295803e1cfa0e9c01f052a277a0ccc21f03a649ac34b8199263a021c00f87ef1579075e29b81e90e8a12e40eb931306ee0dd4218864b03d61d541f585ff09a6111414e839315791d561fb83878ac615ea0ebc1db214e032c705821f260e10c40cec1d70c9a065c0ce874f088a2a820a1c143070d1d1629b83e709721d141d8936d0e72007c2fc4745a3720eb40f7840f0c9e0de239fcac5129a107c5614729a4de0a42078c0f301e23712196c565065a480a38bc05305762aba322c16102ca373a1a8c02b24f611bc8899332852b510438b4291852a191414842b7856e517a176c2ed2146052c1a8471995fa019238bc9df1586516c55a46e984a646fa322c2a7051e391a14ace351dfe0a54792460d854a18347e842c189720eb416042b98dd2062a0d7c40f0822193c15c4143835e050a22dcee320f6116c83842d3999e067416946018c0239ea037c645212201ba386c1130ca1048e29281230a4d)) (q (ReplayFast.packedGroup 6 0xdc31c90c300121b4a196c44d1e750a160ae807a807b07c401e418183e20602101c20305090c0e0f88302856b00bc5f3409b83ee026a0bdc1f102f5035e04a80d6819b010c06681c303e20f3a037c21b00dd01961b48064853f4e4c14f4015802a19da0a9c63d02a50a2e0f885fa84770da41e841b39c564ae472840db809642aa060c095065a310406080a1088e08ec620847f0aca110406d90fb020207b414582b5056e09548ee83f107d606cc566447fa4de0cb42b284411882030411d80a1020207ac22382550112477462180a7018e20bc8ab4447932e09b206dc0db0dd6111a06dc44701b6014c15f809501fa029c0498565047609541dd8547018e177a21fc3f323b90cb692d80fc8183025493780c109ba159411d8c410a8e15ac2d1832d23ba092c08c40c1a4de137490d80930aca08ec130854723ba168c2ce80c1018e065418d43498be21fd210cc3af08b5016e1a4843f1d96016c775854b072a1c7c35182191bb2122c74b847f1dce0d2412e8267090d122e00f843f25723b2a243ce9f17ce3ae21a4c43f1d9600bc1a4447f8776016c775843f1d963b6c2a58ecf04323764017879900ae1c7c351847e887f122c24382191bb20edc76780571db603cc1338e97005a0cc403b852f0d321a2421f448b890e0edc7678edb0432376424582671d2d122e02b865f066110fe1d38401087d121e1df8ee70432376475c816503123b6c00f848701fa0fc4775858f13dd121e76d82191bb203cc00f83bf1dce3ae40b28189124d121604e802901de05e49d0447980ae3dba21fc3e31da510460b281de8693376410cc21904d23a5a10cc3c31ea23b2a02dcedb00b63a7c131825d04c2376474b8eb904323b9c1dd83bf1d9e3b2c02b834880b710fc1df83b708220f0c7738ecf0e56376410c805b0d463ae41338e9701e600b403b443f9d9610fc767805b08f21a6436584851bb209a49188e96890b00bc23fc0f300ed11e62aa805b0d121b5c9598cbf1da60abc3e68d031d4910fe65783bd0776376477382191d7202840654219860a01c424b81650312007c10c441187c60edc76992b31d9d086610c8e971db601c407989271a0a03f42a983f11d95086676d807104ba3a7c00f805301e6249c07e8c4524b627741588ea483e717a426d821882f31c843448057080207cc1d34131808617fc0f8817902610dae00f829a86cb2ddc04b8779076507c61b2820303e2495a171c2e3012629644b5849f14710d961b58365155d0cfe1f880ca866f0cfc5b58ac9066e2d7a19fc60315c20cfc1a28b5a850b02ac142428d87c20a3202ec09303d2017438941c7881e071c208442198e6377478a847f1e3906fe08781be86f31a041148378881b1084514438589220eca010c0411586008455f4373841e13a424f840c86c7192424643558aa2091e01682468693154c3c24331803e03cc840417d807e05f4527432988f2015c84086f500ed05e60bc80930bf90c8e35690e2862b497c1d44303a6ce072c0bb81710bf50be61e180ca85db027485b879324190b862d182ed14810a3620786e107720ed48eb4287a73612ac4a941e1806633ac0f042858652071c05e421599fe1e4c629402193be085456280210b32107c20c894d157603742e584ab042a19d43e482850bc601c41ce87ad223231dc3c18a4b101e2b02010cac50536008420f8419129a47bc55d4021958a0a6c4ef830b156a1ce4552858106c60c142e584770956085433a85170a0e4e6c146877b08520b344a6822906ea22a4564929f00422adc560834b23e6292c1e4853b07aa2aea093c12701710a0614084b1075a2fbc37d841485030eb4327865d0962267213dc3650b8a0282011c043007e03f200ac015004604da11ec5510aa63eea103d43f13d90816338861283ff3ed47a88f18830f0624113857e822f454c8ac8117030d0786019824483bf00b449c41b3a4de18c40d98589139a0fda0d9c4130aca517c370418f8c9a34fa05ac0c9016902868ee80c9014202d60498134814347740508261012603240c78313243602d20c7c053188a5072050d1dd03fe08f41a691cf06e60c4c1308267012647bc88292a7014218c430e83e907de063c1e3843f21fe06cc30e858b0f961fd414081df1fa9063e30e8631012612e40c781b380a615ba0c7c631031e1874075858b0f961fd4242838481430d3488292a7109e130c050857907e2162c15181b3078e0a040f041b3a39e024c10284b88143030489491cf06e6024c2fa82f90c660cc42f883bf076e081c0d980a0847b47740ff83130192024c05ac01f008202d43358ac883ff098413381ff23ba130c06483f307d60fc41ad91ab047a007c1a48300847b473c04983bb0d7107fe8ee809326ba473c14381fe840f125c1f783b7094218520ffc84f26ba098413381ff06aa4d7442781ff239e032406380c104c2024c1dd820709f21ae2103c84f1756130c049930907ea31145e387cd05f2192c18d835304f60c5441241ff8192098404983e507de44cc984831b040e0d4c181864b05c208f419181fe86ab03ac0c78354887f4ef417a8392870b0e1443f44378456476a212c01f158910863ec8bde872735c433743859d36373402a84251ede373215bc6270c360ada1aac3551ea23dac8448e0886ab3cd477893c51bc90cc6114837304664c5417c83f484ff) (ReplayFast.packedGroup 6 0x42c90c417d8e62339a0bac15f10da12ba081c0a9014e100a019c03305fa120425e84c1020606cc13284990532156c231846f08f615f40e6817d0a8648541f484c50966339c0ba8354853300cc26083ef0205099622b81c68367040c01984c10366071e1f7855a8367040c24082fd097a152401984c1038e131401d81b3072d071e01984c10206120417e84bd242a15f486781b38e2a1c8467383e90965040e24082fd097a14fc08181b30ab64d5c3b9871b065106ce01984c10a7e040c17e84bd09020f9499a84b282071204234845f084e156a019c48105fa12f4019853f0c0e0d9c2ad8103009a1312081c1b308f6181c1b3855b020610f20d9c41b0932117c9ab87770ee61dd436a87910f3e164414c81b306c2133425f85208207181c1b3855b0a1a142c1df847b08be4d5c3b783c30d1234042a1403389020bf425e8103098a0aac01992b90ab500ce1f080330965040e24082fd097a071c23d810304ca0efc2ad42658836126405985090a16141c1c7846f0662132c60193990502302a081c48105fa12f420d8499038e11ec2a4850d0afa044c1d58361055a182439a84b317ea0f742908483020609cc26641c78a92071c2ad803508c60e5c38d876108a609942624453838e156c23180350a9246641cb426588c6142c28384ad0bb6099c28d41c788361264286850b0a0e0f84259855719421ccc39087610f1a00cc26281c706c20eac2be8467095a12bc2ed815f0a3609942a143ab82264cba019c50d19421cdc36a86af0836126401982ab0ed633f41d5857c8837106c2ad8453096613b41f0853e88a7106c2ad850d19421ccc3918c25089a109e1df847a883700d48cf43ab8352036a1bfc50d0a160eaa17ec48105fa0dfc2ad854f09824dd4259856307ce14fc1b386030af50dfe1df82fd090214242858507098211ec1f183ed073612cc29f935508be1ccc39187610ee63094257837f09de12640ac93590af9100e68393731a890fee286850b0e5e1c84346871525ee0e921bfc5090a0e4d121b8c71b035a4dea198c4c10966156c2a7846f06610d9e28485070b0611a48bc4331a6aa1cb469942fd89020bf41f583f307e21334259855b0a7e4dcc23487210e2a0ca68678c930afa0c8e90a84c486030fac25942fd803e496c286850907d6104c57b8c4307e646ea124c50d0a1634020d9c60708be0d9a084ca2b01fa143c0d983b7077e042478b8f191bba3c547158f1b0b1e015c01489c9136a01dc252869d0e82109a084c1091bf637dc6fa8dbd0492163c9dc89c882130bf47ec8fc100ae04240c28fd3255e3f7a17ec02d0a9a3dbc122800700ae1b4c7de83231ca506ce0d9825106020eec0ff82fd25723ee47d8854d0b1e092468284ab13910bf67898f1b0a960bf456e432780ae0cc2180c3011e263c545b48f1a86034ae47dc8faf0a9a11e2128cdf3257237720b3c167163a024c3758251049a094c00f89e716022b3c2f98b0484a30db41804167963a47ac5b0406f8786056c1db806f003e03f42d8830502ce4c5c4ab89610bc21ea44ae877f064d059e0b3864d0cba0c82037c01f00de0f0c07e81e90be249441db815b1496140c8d280fd03d24abc5cc81dd06524c8c0b3931712ae25844ac895b21922542037c3c301fa07a413083b704ce056c037862d0c5e4abc5cc81dd07f6094407e895d02ce4c5a128ce3b036e17aa037c0fd003e292c4ae8503212a4c5c03782f482cf0bd40b3825086d3014c15e8aae86c73f447e483691f8508661b1821921de016a1b1c21908b6016c2298edc82b713f433f83bf0a4900960ad815d00490d2627287f283e307c41a4435d83e2106a02ec1f100b9049e0f88126815b07c4056432983e20d8a15bc1f1056d02060f88080864307c436f42a383e20a8a04cc1f101310c260f8856a801b07c400642df83e20dfa119c1f1046508c60f8823084ff07c43a6416f83e205ba05ec1f1017902e60f880b882db419482b90790aea3d4a0a3c14724f205b49608c1082d313a4107920722162c8a02cc46b02d1013e0278a4b00b209fa164c645139d03a60f892dd01d2106a162c1f104361aea045c1f10312022c04c420580260b7c16241db88c6119402d41c7855a42ba0dccc150c5229020dbd25f0f9a071a0b4c46900b504260168328814307c40504031a3da00c4917810915220b5453b410980624a0c0848bc505aa306a084c031041604240b48c19178219ac1a383710b7a2e9a0b4c03105aa2d82084c031059204240b4841d036e4c445bd41b7836e2f720b4c1b718190426385879d0e1e1c1c3608709012605a40c985e909c6132453592750792104c0ed866b021223b45e08be106ba0d1c19084030d7e1b242e484f68213107416a8bb280634a0c917809302b2250c4dc89b5036e26c48f689930cd200c404989b9128619a408441b789ea1992084c093132608343d185bd061100c627185e903260834387870b0d821c1c3ce81b7037213242638205021215cc01842c9812647b41644423884614aa23fc631262500262a88008882315342084447941e024c4df44418fae344c2af443d876a11f21e8c0f312bd0ebe87383fa843308641d7846d08aa41ca19ec2d1067a0474235907a879f1d7c2574273a2961f3421e87b2820718242a4855918a61e3437181030b2e09ca07bc0f71e8d0da602b84848013)))) (q (q (q (ReplayFast.packedGroup 6 0x296021825702ae434c11981c0813f089c2894019892e1982007c00f0032006c02e92dc804b05c411a40038006009204dc0030375019e00f868680b344a45ae85368077052c1624035823a0b4419e80591dc500ce00f894d006604940ac81a9060a007c01a803b05ea0cd4561812509ce102442c8b14806b00d40298871283900ee00f921b026a171420b805a806b0c1400f8033006a11cc09f8ab4806b007c5614033803e0034049894c801b007c4ef400b82e205dc0c04007803e157a001c00308f60eec00540038006099c00684c48007001c090809f092e062400184650066311c0b08a068067001c00184650072142c2838174800312bc3b186b50d4600043c5400d813e150c003800308ca057c0be4003800611f42ad8007006a142c28383ef0a7e11841dc854302be12bc3ae83f107ca1c8425e8ce70965001e2be8035000e070c006801d210e00d2006c035038604d401a81ef03da024c0664007800e002c24b80350076024c0f4803300ce06f400686c280cf001c033855b055614fa033c1c7006900ce01a8033014602a4052851304fe425c96f806707de040c6a881b11a29019e284850b0a0e133c2938c1c8077002c01a8043092e00ec527855b07de0f94293936f06be194c117403b801600d402181bd039a4a8c2ad803500660f9421184cf26dd002e001847c800f000c01a8033000e16842be804322b200ec033800b0466026c0a684891a6e072c527400b806a010c01985a122b2002c0f481130356009a04dc035006616848ac92150086000c28680a30152029c06e82330912332c68c8d0b036a358a033c2270442293a01dc0350226019c01d81c3210d019e01a80330b42456400581e90226010c00180a3004e019c23e403b806a00ec0fa8180807700d401985a122b2485402184970006141c05c812704fe0554244829f214a05ec6658d6f0396342c22e8d37051e2c02005c1130086024c527835f037a070c06286c502aa02e2003c57d092e0c8c01d8159000e324c38a87470016000c01a85090a16126423e842f03664be4082852111ca09641c1936e80170c8c0038c930e2a1d1c39080330076056401a80430a1a142428581e9093210bc21681b30016041429c85930a42026c64383d30a8e36c45b784b2800f00ec0ac80350896001a04fc003077a11f201dc3230076027c24c417d8a16141c6948c92813f142c283844b095e1424285875d0ec21d1c38d809f0859001e22e92f91b3d000e00181b902fa00d42ad847b097a152c11f821509660fa429f845d07221c54344837f04c614a2001c1b902fa00d428685090a160fcc1f5855b08f614fc259845d000614c429783cb21620e8a001c50d0a12142c00183fb074a001c1e6423f82fa156c2a1854b269a092210ac50d0a16152c67380030e420e9438a93f283730f140be855b0a8600bc12487250d121cc438a80350a1a14241ca85310a960f2c18084bc82fb0f0c01a854304920fc41f28725097a05f425941b18dce06ca0d5d0e5245e4b720d0cdb10b4630540dc834f0b8903761708c14806b00cc01a92510a4100d626081ab097a068401980dd0a9600d4082810b09322edc11f4035898206ac25e803301ba00d4284850b0b82164c2d08499086a1c8c38d9120835700cc88681a1834215f406e80330a12142c0d584bd042a06c41b0862d242a0f7c262849919261c543a3842d0b26170a0d8c2150a7e03740d0857d0982142428381b109de1dcc38d8c93064508560d584bd0a7e037401984510932168496c853f01ba114424c845d08f606842be80330b424ab423e84c106c206c490a84c501ba1304286850b0aa60a9c62c87bf0e2a001c6ba41ab81ba0e3c8e641a18982037401a85090a0e099425e81a10a7e11ac1b88398834300cc0d084990982037413284bd0a96168401a8cb30c0618bc1af83610a8e06ac156821505da13342b684b284cb00cc0d084990b4233e426080dd006a1424283853f08d606b427787731b4d08fe9ba84b28343130406e845926721d2c39187310ee21c6c89e84bd0a12141c9aa84b307ce4d1429f40dd853213042ad857d04ca037429f81ad0a1a1424285850707360684544883515362a641ea823f1729068629f80330a1a142c0ad8cb3093211545418281151503762be850d0a0e0b745b983e1006606848dc83ad01ba103c48a81e90b4216120d0c3e101ca0e6c019857d0a12142c2838c05183a2a6447c81a1024a168451b858505190b7601985090a1613d416e8281180648fc54b8499024a113c51a84b708f50b76286850916e109960d4857d05ba11ec17e853f0782150c132876f0d12092421e42658066142428384f109de180c22a826485fb00cc1f084fb0a060ed465984ff0a1a1424285850717e2245460e42dd8afa00cc24b82dd0a7e0bf42a18d5f0932140c65942fd80661434284850b0a0e0ee491b84fb0a062fc460e8cb307ad0b7616e83c30a850b7624b84d7264215f4230850700e2057c16e8a2e8533130414c83b70ab50aae285850701b60aac09a84990e92056422483ce853311f414c855a8557012c284850b01b6305409c84990a4204149934299809614241df83c308f6150c12487270e4a1c8c3b9873126aa12cc1f0853f053206a406d8c15093214842248432853300cc284850709de13c4224860304cb32cc24c41b38b36) (ReplayFast.packedGroup 6 0x3efc02b80e51e3242042a6806a81cb092c03ac0e500ea3f62072c01f01ca3c6472b80ef07c63f348ee8fc50a6a0ffc0bd83a881df07fc072cfcd009a3ed472b80ef00ea3f6411b825d1ec64f1439e854f18c2014c7ed926f0aca060203acfcd23ba0392035c3f11fb100de04a90dc803701dc12e826300ea01ac00d80371bba3c4c07c83bb1e2a042402b80f30c7d03e612e8075003601ac78982631bba01dc78c81e50211006e00d825d04c6096c157807500d6059c00f8c731f62040c079895680d701ac957806b076e006c12d925f04c6004c1df818900ea0abc00e82390ca2059c07c815b0b8903e630a813c80d701d4131825d00d603e4084801f021a03cc081c1031bb9043600f84211be63c4c7d7823d064d042600f82a4820731cc6f940f984ba098c03a806b0776007c150818900ee281c0af825080d7006c12d826304ba0efc1db818924be007c03580fd0212143c4af817b073e1792035c25d04c60edc1df818900ea03e40868a0707de01dc035815f1bfa05846fc859703560fc46fd40f9831204a4503810d0082128c5bc407580ea006c12e826304b603e408180770236381c08c8189096a0eec0cd411b87ca0efc1f883ef02da119c7ee4119803601d412d811d01f201dc70385e7023604640e486911aaa06d416783e9083e10741be841316e504662f3807700d202e407382cf07620df427f81b481f3046408e801b04b6098c12e824d0472151c0848565002e50ec28a8ab500822b1407c940b13bd046629e801b04b6098c12e801d00d204241c0843100b204ec08c8283033e0b94197832b023d04ee03b943b00a60af428a935e80eb006c131825d00ee00740098069047204ec03a853d052e065c0d19169050650ec9af40758276098c12e810900ea16fa09dc11d00d217fc02c8197052e16fa08ec0930036096c1319103043a01dc00f935e820701dc26b8103077e179a05dc64306fa02ea080c01f0a1e253207cc01f0a6e0df417a406984ba098c080826100d207b400f80f9076e043408e82f4821b37dc78c8fbf1f9a015c1a040f9803e098c080826101f201dc034884f03fe102c12880f302be249a080c3c5077601a413081ed020206dc42791e9003e2b1455d894d05aa107455c910106fa4db43268b910bf10406080884f26d904060fe8053057903e6086806904c208e412e8263003e040407c804b076e213c09d81090a1e014c2b8817b12be249c4b0895d0d2612ac203895481f303e409dc10d00d24b6a07cc101003e098c12e806904c207f40f680f9021205ec09d82f50bed04ee0bd892712c2257425580608203007c131825d021a01a413081fd03da093424b83bb02024b6c084850f00a6249c4af89610ae2105433989550276101c4a7895d06fa07e208ec17b0a4e0fbc0844069837205cc130825d03ea07b4131814b0102053404981fd00a60af4034801f055e04240bd850f12be25644ae8961093e04720dcc1b904c209740fa81ed04c6052c040809303120eec0dd801f0ece0efc18a860c8377098c1308189077606e412e81f503da052c040814d033701dc04981590ece0efc221925f0762066c7e841b981260dbc29b41b58d22298416a8d54806f00e401b8de08367024c55741b1a71e27ba0d7caa7156105866f781611be106ae966863882f705ec21f88e482f7074c1f680cb132a48dc29681ab02f6025c2ae41ab932a49bc296836882fb025c89b40d981960fb406c87b102f9036600f80cb07da03649b680cb07e2007c0d5895705f203c20d5c0cb07c6104c00f8a4b05f203c41d4803282fb032c1f6866502f7490c1ad80d2800b41e483d8549000905e61119061089a41b209ec0ff1f99042e3038ff681cb007c2c783d080ef3abc03b8ea9027a387c07283e51d59039603b8ea9027a387c02383c902f23ad41f883c3077e3adc6e581891d660edc28c8eab08020394206899502f6181c02d8a8f19663a9c758810b097611245ed417b97ca28b42548c0081cb2f3407283d9081e06bc0f480270b0a16ac30a417980ee3aa409e83ef1c3d04f609e8dcb00ee05f209ec0771d5204f41f18eb70b1e03bc00f80b323ba257a09ec01f1d5a02742af86a500ee3aa41db81791d5501de09e824b02f6372c70f80ef04ba3a6403b93c50a9e016a09ec38f027a3a220c0c3090a8d05ee0bd817d87863aa20bdc01f04d24ae4744407784d2372c12e8e9900aa01dc75b817d1d660efc0bd8ea880ef01541258e1f005203b403b86990dc61b5c0c08ea124de022402983088303007c68182b104e105f61348dcb04ba3a6402a817d1d52129c890871f0d4601dc0798eae82fb09a46e5825d1d3201541db92af1d5e3aac75880f30b761cac351824b25d6387a09ec01f027905ee17b8eae82eb04d402d415788ce281a0a0c0590b8904fe835860920d9049e0a09430823b007c08e8fd9024e04fc13483c300c104fe7b18df700aa04fc34c86a30dae1c7c65f824f1f7e14bc1db87991f6904fe03b92eb005e395c1f88fb4824f04747ec825d04c63c646fb802d024e01dc02b8fbf076e07fa093c02d003e1a6434d86890d9a31e41228fb50a5e0edc7df8fcd00ae0e9c20083e31f8904762c78fcc820711842368fda81bb110c8df90f4819b03048d940c58092170c02c81388153012c2d18c150a06170a051c0a104d9002e051800b0021)) (q (ReplayFast.packedGroup 6 0x1de01a805f940e078c042405b959614b41f880fd0736016c2bc8681215a44048f8826d076e151c0f681530c2a018498b93eb00a6174c0d382fe80b701341cd83f101fa0fb41f18acb0a5a09b41db8381248610c4937808701a64ebc02d805f0c9a50ac00f802080b703f409a814701e21a4403b8dd51dc642d402d4087844a0ae203cc087220207bc03c4087819a1c4401281e900ce14b4326857b04d20ef404380c303fa124c068408787ce193c370864d011e00940f480cd019614b41f9806f0af609a41de83250b5203fc30a8641072501e604783e7004a07a4033852d07e60ddc880805f03d615ec1de84310ac20c9416f80b1010e01e414885d680f301e421c810281a3007c1d48b070585033629683e7017e0332065c0bf0a5a032c1f380cd80ce03340e79148819b141409a928f044a0d6421891f30226045c3109108819702fc065852d0c620cd41f384d70ae2490c00f8ac50e22009417a8d71073e496420981b1029e2ab42d98276819702fc0338919251e047a037c025248601bc202853680df01bc05f40c7800a4872061c53d0ac610ea060c00523c101be1df924307e201ba05fc0250195027e00f858f158901262d985e90b9a03ca012c0250e86027a012c35f0092024c04f85c524a2486c18d8049012a15e41008024813f012404a80a08093012404f843f017e03441bc80cd283902fe04f861f0107014c1904049a3ba027c024834d087e18b4041809501820fac1f891bb098634bc511829d01ea0abc32d4049813e0124454809f813e02fc5ae8358817f027c4f48095242e03342a089970182130c07e80c9018e0d6c11481a5105a020204fc9e9019a2464a0e4083a3ba024c979406982aa212c06b85ac80cb0d7c0ce4043a26e157404f403d812605dc0b8828a804b09840c1401580c64db2005c1790e09001600780432546010c0078a41002a2c3c0e5835f039a06f40e1802506ba002c18d9215003200f402c8005099e49240ca825307aa019201ec00b06be00f40a080a0804b072c021800f00160d7c0e68069004a0424325919280d30d7c01e805904f500960078015161e010c52080250c2a072c0e1835d242a07340de8059000b17140a1906507620cfc073827d000900960e580430332054200ac025001e12e402191310c9a1a0c18d801504a60c7a012c0e506be009405f803d0141009625881cb008601a40e1802501860dec326800f06be19f49518afd01d100960e581bd00861a2c034800f003e0b5c02c835f039a070c06192a325ba009407483d5045d01a6258806280bb0074386403b9cb60d8c6fe4025866e17149b5842b200d003e04b8083212604b4097821b012607a402c85c5001e0c645929101221244dc02e81cf0696193c90a82e7010219e413c80af0a8e0b4c0c7400f812e020c849812d025e086c04981e9001e0384012913700ba00ec5bb8589015e1b8201dd2150101009604b817104c204f2007c097010604b4097821b036611c40129137001e1de4566801f009a020c04b821b031644dc007812f012607a45a2803b00d10096096812f08e2086c04981e9004a05c413081fb0f9d020e04981730776020c5578059077e2c940e781cb0eaa0ff209ec12d025e024c0f480e1071a0b12041c09303d2020c11a403b8d0e00ec14d413ba3860b02094c02f072d037e07b80de824f1274093411d803e4a5208dc01d040903de013831681eb0a740b3407580ea44da05ec0a71091012602c8352807f03dc07a82a92455008e2a8854d20dd004e01185370026010c025803f003e02f418c8225025e47b402491f10d022c941ac936b0b8a046c04983db0b5e0ea208dc4310af61de42b1915323e6040a05ec11d007e012405e826d04a6046a08fd24301a502f601f8049023a09b4126837d0179047608d8063225a1a0c116812b0a55046e011936c8233007c108410d83ee330c1b44109a646194c33340b982e205dc05c410387ee0fe4033850482034d7c0ba406381de018c18c8313003e2af45648ac3003e2ad402081e713bd03be013853681bf007c9c089ee80c7009c29b826100c502f600f89df156a01042f98ac280c71a041898053008a018c0ec831900b20c14013801f18ca0aec15f8203015644cc14184d704d6037c05e8325077e03ba05ec335016617d417a82c680c71a0418380530be202f40318319003e1744010404580a61a04190402780a6024c4388c45004e097c02240278126007c01388a900b201aa013d1eb00a621c4049831b012a007c07c805310e21b6c62282552366033418386eb268603f499480c7004e04041df80fd09860eec00d8bc702260cec26a88048203024c17a806081f3024c00640f38cd61e9c30840a981520682046c08d22fd031608985a1018903960bf81410269023638f86a3056902164e782c90b0d01d6042808d0345004603a926f00220c641308716802301d40f480cb009603cc09a83e3002210c421d926f01ca03e40e280e904c20ce207cc68f2122087c1b440f380ea0edc06540ef85ea4c5a072c33f00eb02d48ee406786be08ec31880e5028a019c03a40e58c6210fc31580d280eb01d41e2843f07e6040203ac05302f60184312835f0af207c428f406b826a4d7c14d807680c301ac6fb806107863ed2030c01f071e018403582691bed01ae07281ff003e01d47e680f3076e) (ReplayFast.packedGroup 6 0x413a01dc6031cc618242e28e7a800f0f841f783ed0c06018c2e28267013a00a4038839d0076019c0038bec80cf3fd4304906880773eac304803a800f1a74354800680b7077c02d82fa80c7045404e91dd0d5603b42208f4312ae12a44b0405d877e000202dc159020a435201fc011007e031c08a40238c1604fa00ec001004600741df825d1e8601a400f83bf0786383c1db903900ae41a4946818502b24bcc98b401d80b6007424b805f076e3db200ec05b001e012c09c810f003a125c11c805d017205bc0c3851e80bb016c24b83c304c2157202dc3b70472012c24b8137026a016c24b805d0c29016e0e79320804700041e18023009642b4136402380be0efc182801104ce005402d87dd1e863dc4834906720be00b4011812b0016191c8324023860a0efc3ee80150022099c7a18023048e1b4c3508055005a0f0c050815900e60c0c98b405b80be0efc1db805b001e3db418c835b0e06147a02dc05f076e00541e180a103d2012c0df812b07424db4008865724be4c141d740339c260a4c700400d8986440c0404003817a14da000c00104ba3cc403190210a9a00cc7c882631c0a016c367878f003e314c3018003203e181c2e29022800700340018aaf00663e44000825d1e6209841318e0500b61b4c356802d003e019c0d4914919fe0744735406789ae007c5628003001a00041308aaf06fa2ab412e8f3100c640842a68fb104c6381402d86cf0f1e00cc7c88c530b1a1b2c3718d491496083c903877f0ef61df43d486bd00ce4a3c1049135092e046481185d90135019e00f8a4b271e381403c815d1046326c3728e6a8007000412e8f3100c640842a682611f62098c702805b0d9e1e3c00f80331f22314c30186d30d5a1b2c39086e3005a3524075809323ba03249698a4b00ce0fa480991410dda30e489c80d51fc20c740c8816906ae0df44f681630005019e049901f0c0e13a48118045203a23940b289ec80c70034012936c806700340008261006649bc03380ac806700343e6800104c609841fc80a707ea00cc0498aaf26b608940484033801a1f341fc80a700664be4075800104ba3cc41308fb104c6381402d86d30d420a147614033801a00041308fb1003e2b14131935b00f24e3a006c00104c23ec400f8253001a00ca02dc24706aa1534811806f204100360ac800104c63814006900b00ae0974798802d003e4b1c120400d80b6003411280ee801b00041318e0504c23ec400681650776407202dc00104a6095413182611f6208e402d83bb00c6014c15e801f082602bc019809900260622031c00104a6098c1308fb1003e46443bc803280b70004129825504c23ec400f81d706ca00ca000c053003e3d9c0598f31014602fc157923905760afc0f781fd01c602ac0478011002a09ac031818d1c0a145c05b8055005a030416c8ec30aaa402c1dd83b3203a016c23b8000811f0abc05181e91e623d9c7d8826d077a402c65f86dd0dae1bcc365811d1d86004c04787651f3e0bcc80d40bf81664db4051c0950146005413640b3803e099c13480c3049602cc7358325204215ec02c80671496407c0d680be818738147b380531f220aec158824b003e39ac8ee8658816709a4702825d049639ac05980bfa42a3b0a059c12101da007c059807101fa00a47b380bf1f6201e461e89270d3a014c28a86a9057e32dc3e69012817f03b400f8f6700aa099c798854d210100060af8000817b009ca0e40ada4b6041a047c111038202b4358405b9ae2016c81184671d85020e12e8267123204cc9b6407f87620eec92f406d819e0aea019ca0f06fa17e2010c02f0a964bc200ac0150033024c18c8536802b007c135801500d244b400c8141060a011406f82610042167c1c78a4b0b622abc38b9225024602f42f084d7262e1eb44ab8751024a11d2010c06904c2014c1358015225a01140108aaf057e01fc0f780e3247242e4566864d0cfe32cc2484021a6d210dc93f822b078e213c3268cb300da0e1200ac01900220114133801f158a0984010826b002a03ac019858f1c3240b47aa830d1eed00ce0a080450032099c00f8021002a03ac52580330cdd00861db8045003e2b1418285b1255e010456189df00420a1c1eb841915750066034835f008a17042e28b9903ba16844ca80190c2a0c6c24881ed224d01a62e286230105011603480450b8901a629b85c5239e0eec04985c1173212e42a285a10b560acc0f6806880f338140ae8ec280eb003c8ae4011804a004400a405f8f56003c06d405b83b635c2008c025017e056c1f687b124de0fc4008817b0782016c110810d03a9016e05f815b01b100d601a852d004a005201ac05f08620094921807500b6098c1e1926f067201e401a861880eb023c880805f0862192c1ba802503d2030c007835900ea032c93783328197428c04b90f68187023c1ba805f004a4d9c02d8135039e0f0c3aa408f80de089410f805f00ef007c058405f804a07a402c8579080a4c4c340861b2202089409a805305460adc1c485d7004a07a42bc861b0d02019c29682b7071208c410c8615140e2d44020830b00c1016e02d852d004a023c03783870186034c02f83f726ce01da02fc02500b6023c061852d0196033402f40c3831208942ae913721ee485407d808081634dac080408f80b6016403384050d0247c409a803505b5))) (q (q (ReplayFast.packedGroup 6 0xc8a5826f092e47c4325928f066a00341be801f158a0d640108ab7158601f43bd870123b2513c5604015841e082c00e4011883e2b12005c01100160df4001400d8d0244ba005c01f158a0b6c005800d002a01645258ac3083e139c00d80df26be005a00dc01f158a016452584e7083e0494001801780b2004423f81351db1005600f8ac5001a0b3400582db006a125c2b88015085612e49218039066a005c01f8aab1566085c0f940178862022400f8ac5002215c43748339049a005c5898b111616081c0248ad4802f007c03e82170efe1adc00b801b00662b4c0f98ad880372c340f98b18802f27cc0f989ea802b10c400a91b7003e002c92180b0801b007c010400b85b6007c5628035092e15c425a80170036007400586730b9600dc2bd80230b66011c8db83430019011e00f85711496000c1b98335164900de4868002802f000c00f803505b62c948f8868124864dac9378431066a007c56284970ae2005c01b8349007d005e0088097096a007c00b838b24be07f428a829500ea011c3004035806a000a000c00100fd011e0008130807f0004556403d86be022a01dc00126d900e600080d2806f00040a7402f800217b2016c001138d00ae0008978805300044c24027800225ea012c0011255008e0008962804300044a6401d8002257200dc00112c100561af8546801b00044ad400b80022562003c001127900164be8001800a001c4cb8095000208a4454937901fa2b2c5ae80a3001a0144326851102360d62003c91900030004049836a80030004026809504da000407e80471596130c427800b01260edc1df80610c2a124c922848f0ba2003410e83e507de169c2228a4f003500060128997003e2b1400080072572163c78d4007800e0002005d1dd003e0df404980c900d500262d985cb0936323a003c09f1f7100060008005812a008a000c01500160014004801f000e05941618007004a007c00a8005000203ac02283bb031a4ae49a580571e790056012800b000a000400480eb04ba001c0b2802926962b740c6804520cd002e004809501d603dc07e836d0452001c03d824b0d3e003437e82f1061d001607c8005001202541df82c8800b00dc05a80048013025407e824b1e2e00242a685511f9e01bc7e84009812a37d478b802d01d600247b0801f1a0a420412280570da63ef438e800b01fa08a487f800d014a0eec042400b884a009c1dd83b70076018400a8000801309340514007812a008c0048df500160e3c212809301fa007c01380f7077e0edc70780850cf606bc00383ef248a0b2c57886f705c5002e049801f077e383c29682f48013007c0008095132e4ae46f14005803e002471a92b900090026133825d00163884720801d1cf6002400280451cea119401c80550f161a8c38f83970a9601bc73c401d9c8200240028e55001638840468e7506a20eec737400b9caa00141c782691b82007473a80451cf6002c3c383bb1cde097472082ef01ba3932005c25d000a09a46e0802f0016390402a8c4f1caa09a4002801d1cea011473d854f0252370200ec2691b82001400e8e7b04ba03147208e7300de0ad422580211cf100761348dc1000a023412e8e408017007490a800a803b388400582671caa057400440158952324a005ce351ea20012004c2691b810016735803f1cea0014710800902be00f2004c0151c6a00fc73a80051c42002c73d84671cd60f0c0048dc0802b39ac1e18dc1000a38840058e7b007e39d4133818902be055a005ce6b00160f0c6e080051c4200ac01f8e75002a39540c491dd0de22fb434c86890dae097472090f3197e11dc15780ba801739ac0028e21005600fc73a8e35002a395408e86d30d420f0c6e08bed0de10016735801d000e001473c804b0016013c71a81150a9a090c367878f0aee314c2ab8e471ce20edc139404f9cd6012c0058e4d018a39cc00a825d0de2395436c8e408097001c735801d000a39e4731803f1cea39ec2a4804f1caa176c1e18dc102ca012c2db87a10dfe33da025c5950095013e0038e6b003a001473c8549007e39d41338e35022a090c3688795065a012e02f8e72807f0efc735402b805600f61e18dc08077007c577403382d65092014c05516120eec7b84023802a0282005c04b015100161f68025001600140328536800b0f8c002800b004a00441af804b07e20efc1e180d30af649bc007817d2416021c027400ba486009400893130a6d001600283ed1fee00447d5802506be0efc7fa817b07c601bc7fd80d30bb6117c007817d0b4e2a4a002c3c30046002c2e29215014200fc4b18289000a00f4372400b80163eaa011cff9078638041db8feb00163eac00a82671ff618ec792854907de0a2423c400b9ff20f0c70083b71fd6015c1df8ff5003e104490a8f24800f00041df80070c060074000800b00521714011810b1ff5002e301924300660fc402f800b0e522af2019c603004a097404182ea80533fe401d8022800f0074000805d07da001c014803b076e3fac304903c80530edc81d400787da180c025800720ce0f0c1f783e11c26413401485c520dd00a673c802900ae3fe401982671f9e05945f685db0d3e1a7437e86a906220d1c1a28cfc806739e47a381150aa2016c0f0400787da001c01d83c3006500ee30185c4800f180c1f783e10076001c7f786090b8a) (ReplayFast.packedGroup 3 0x13d43268005227e064c214858f09c1005e00b800d803e003200bc2d5002b004c007912323da171403b801389fa002c4ca8501008a19fc09d40118cd6172c09387530b71003e00f8ab8801b2b0c008802080030064001800125ce00341048b44801b00540098003251e0004006805303fa0afc131800f0311004e0008003044a4a3c029801503fa052415e82750e76004c01e40158002000c11292a88003000c8f8864b001a4a3c0298001007601b415e826303ee07f428a807500260d6460a8332800300ec001837d003e4a3c00b834b149600542e7800d092e007c0208ab5158600042e6936b0bb9003e0078358802f)) (q (ReplayFast.packedGroup 2 0x84c17492e90b1e115483f4007802e0064013800d002600a491b852d000e00bc007820d003614740048025060a111c57a804280370034296800f002e48dc003820d002600bc00c80270b9600c4012802d094614ca00cc00d0962005c0068013005200ac33992370a5a001c017800f09d61474012924b228e) (q (ReplayFast.packedGroup 1 0x1ce401d400185e21094002801f000217e2002c041002e0064013800d002600a43398007092e12dc01585c5004a4adc008800509ea002c3d8800f005a) (ReplayFast.packedGroup 0 0x8015084a007c16a80208003000400f8ab50006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28657 : (runProg 6 (evenMask 217) (s28657,get4 s28657 0) p28657).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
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
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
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
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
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
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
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
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h84 h86 h88 h90 h100 h102 h104 h106 h116
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u115 := (R u116 (R u100 (R u84 Z2683 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2689 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2692 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2693 84) 100) 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28657 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4066 u26 26) u90 90),Z7723,(R u1 Z3 1)⟩,⟨(R u79 Z753 79),(R Z4964 u124 124),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1978,(R Z5837 u124 124),Z1978,Z1978⟩,⟨(R u127 Z3166 127),(R Z6832 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u100 Z174 100),(R (R (R Z4396 u26 26) u90 90) u106 106),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R Z1072 u86 86),Z5147,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2214,(R Z6076 u104 104),Z2214,Z2214⟩,⟨(R u127 Z3294 127),Z7029,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4688 u124 124),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1392,(R (R Z5399 u86 86) u106 106),Z1392,Z1392⟩,⟨Z2390,Z6291,Z2390,Z2390⟩,⟨Z3589,Z7196,Z3589,Z3589⟩⟩,⟨⟨Z611,(R (R (R Z4823 u26 26) u90 90) u120 120),Z611,Z611⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R (R Z5570 u26 26) u90 90) u106 106) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2815 63),Z6616,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3761,Z7433,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4138,(R Z7752 u104 104),(R u65 Z30 65)⟩,⟨(R u79 Z788 79),(R Z5009 u120 120),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z2051 u36 36) u38 38),Z5856,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z3215,(R Z6894 u104 104),Z3215,Z3215⟩⟩,⟨⟨(R u1 Z213 1),Z4452,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1090 24),(R Z5187 u120 120),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2249,(R Z6142 u104 104),Z2249,Z2249⟩,⟨Z3357,Z7070,Z3357,Z3357⟩⟩,⟨⟨Z459,(R Z4728 u120 120),Z459,Z459⟩,⟨Z1471,(R (R (R Z5428 u26 26) u90 90) u120 120),Z1471,Z1471⟩,⟨Z2478,Z6436,Z2478,Z2478⟩,⟨Z3642,Z7239,Z3642,Z3642⟩⟩,⟨⟨(R u79 Z657 79),(R Z4876 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1783,Z5604,Z1783,Z1783⟩,⟨(R u113 Z2946 113),Z6660,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3849,Z7623,Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4258 u26 26) u86 86) u90 90),Z7783,(R u65 Z64 65)⟩,⟨(R (R Z885 u20 20) u26 26),Z5050,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R Z2131 u106 106),Z5966,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3235 63),(R Z6925 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u102 Z277 102),Z4510,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1181,(R (R (R Z5335 u26 26) u86 86) u90 90),Z1181,Z1181⟩,⟨Z2312,Z6188,Z2312,Z2312⟩,⟨Z3456,Z7128,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z519 15),Z4760,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1510,Z5495,Z1510,Z1510⟩,⟨(R u113 Z2536 113),Z6536,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3691,Z7270,Z3691,Z3691⟩⟩,⟨⟨Z704,Z4894,Z704,Z704⟩,⟨(R u100 Z1859 100),(R (R Z5735 u106 106) u120 120),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R (R (R Z3015 u90 90) u106 106) u114 114) u124 124),(R Z6724 u104 104),(R (R (R (R Z3015 u90 90) u106 106) u114 114) u124 124),(R (R (R (R Z3015 u90 90) u106 106) u114 114) u124 124)⟩,⟨Z3880,Z7658,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4312 u86 86),(R Z7819 u104 104),(R u65 Z117 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5104 u26 26) u90 90),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z2149,Z6011,Z2149,Z2149⟩,⟨(R u127 Z3259 127),Z6984,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4648,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1274,(R Z5362 u86 86),Z1274,Z1274⟩,⟨Z2355,Z6226,Z2355,Z2355⟩,⟨Z3506,Z7162,Z3506,Z3506⟩⟩,⟨⟨Z581,(R (R Z4797 u86 86) u124 124),Z581,Z581⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5535 u26 26) u90 90) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2731 113),Z6568,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3729,(R Z7336 u104 104),Z3729,Z3729⟩⟩,⟨⟨(R u15 Z730 15),(R Z4939 u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1955 102),(R (R Z5820 u106 106) u120 120),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z3095 u52 52),Z6754,(R Z3095 u52 52),(R Z3095 u52 52)⟩,⟨Z4018,(R Z7690 u104 104),Z4018,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4092,Z7732,(R u1 Z9 1)⟩,⟨(R u15 Z759 15),(R (R Z4973 u26 26) u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2002,(R Z5842 u106 106),Z2002,Z2002⟩,⟨Z3195,Z6843,Z3195,Z3195⟩⟩,⟨⟨(R u84 Z179 84),(R (R Z4404 u26 26) u90 90),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u24 Z1078 24),Z5168,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2230,Z6084,Z2230,Z2230⟩,⟨Z3318,Z7041,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z415 1),(R Z4698 u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1401,(R (R Z5406 u86 86) u124 124),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6312,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3614,Z7201,Z3614,Z3614⟩⟩,⟨⟨Z615,(R Z4831 u106 106),Z615,Z615⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5577 u26 26) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2852 127),(R Z6632 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3765,(R Z7437 u104 104),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4160,Z7758,(R u1 Z36 1)⟩,⟨(R u79 Z792 79),Z5032,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2083,(R (R Z5860 u120 120) u124 124),Z2083,Z2083⟩,⟨Z3219,Z6902,Z3219,Z3219⟩⟩,⟨⟨(R u65 Z227 65),(R Z4464 u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1094,(R (R Z5320 u86 86) u106 106),Z1094,Z1094⟩,⟨Z2258,Z6150,Z2258,Z2258⟩,⟨Z3375,Z7108,Z3375,Z3375⟩⟩,⟨⟨(R Z483 u26 26),Z4736,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1482,Z5456,Z1482,Z1482⟩,⟨Z2503,(R Z6466 u104 104),Z2503,Z2503⟩,⟨Z3649,Z7243,Z3649,Z3649⟩⟩,⟨⟨Z671,(R Z4880 u120 120),Z671,Z671⟩,⟨(R Z1789 u36 36),(R Z5640 u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2955 113),Z6672,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3860,Z7633,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4270 u86 86),Z7793,(R u65 Z69 65)⟩,⟨(R Z889 u26 26),(R (R Z5054 u120 120) u124 124),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2137,Z5984,Z2137,Z2137⟩,⟨(R u63 Z3247 63),Z6944,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4622 u106 106),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u24 Z1190 24),(R (R (R Z5339 u26 26) u86 86) u90 90),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2319,Z6198,Z2319,Z2319⟩,⟨Z3467,Z7133,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z543 79),(R Z4765 u120 120),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1520,(R Z5503 u120 120),Z1520,Z1520⟩,⟨(R u49 Z2546 49),(R Z6541 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3699,(R Z7277 u104 104),Z3699,Z3699⟩⟩,⟨⟨Z712,(R (R Z4901 u120 120) u124 124),Z712,Z712⟩,⟨Z1871,Z5739,Z1871,Z1871⟩,⟨(R u63 Z3023 63),Z6731,(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨Z3885,Z7666,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4344 u106 106),(R Z7826 u104 104),(R u65 Z128 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5116,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z2153,Z6024,Z2153,Z2153⟩,⟨Z3264,Z6990,Z3264,Z3264⟩⟩,⟨⟨Z349,(R Z4658 u106 106),Z349,Z349⟩,⟨(R Z1283 u90 90),(R Z5368 u86 86),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2364,Z6232,Z2364,Z2364⟩,⟨Z3547,Z7169,Z3547,Z3547⟩⟩,⟨⟨Z588,(R Z4806 u106 106),Z588,Z588⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5540 u26 26) u90 90) u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2743 113),(R Z6576 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3737,Z7356,Z3737,Z3737⟩⟩,⟨⟨(R u15 Z741 15),(R Z4946 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1959 102),Z5824,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z3127 63),Z6781,(R u63 Z3127 63),(R u63 Z3127 63)⟩,⟨Z4026,Z7696,Z4026,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4104,Z7740,(R u65 Z20 65)⟩,⟨(R u15 Z763 15),(R (R Z4978 u26 26) u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2025 u104 104),(R Z5846 u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3200,(R Z6865 u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u84 Z184 84),(R (R (R Z4412 u26 26) u90 90) u120 120),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1082,(R (R Z5175 u106 106) u120 120),Z1082,Z1082⟩,⟨Z2238,Z6104,Z2238,Z2238⟩,⟨Z3325,Z7048,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z440 65),(R Z4710 u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R Z5413 u86 86) u124 124),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6336,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3619,Z7227,Z3619,Z3619⟩⟩,⟨⟨(R u15 Z621 15),Z4851,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R (R Z5582 u26 26) u90 90) u124 124),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2880 u52 52),(R Z6639 u104 104),(R Z2880 u52 52),(R Z2880 u52 52)⟩,⟨Z3814,(R Z7446 u104 104),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4170,Z7764,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5039 u106 106) u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2107,(R Z5870 u120 120),Z2107,Z2107⟩,⟨Z3223,Z6908,Z3223,Z3223⟩⟩,⟨⟨Z244,(R Z4486 u106 106),Z244,Z244⟩,⟨(R u24 Z1130 24),(R (R Z5325 u86 86) u124 124),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u100 Z2273 100),Z6168,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3417,Z7112,Z3417,Z3417⟩⟩,⟨⟨(R Z506 u90 90),Z4743,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1497,Z5460,Z1497,Z1497⟩,⟨(R u49 Z2510 49),Z6480,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3665,(R Z7250 u104 104),Z3665,Z3665⟩⟩,⟨⟨Z691,(R Z4884 u106 106),Z691,Z691⟩,⟨(R u100 Z1800 100),Z5662,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2965,Z6686,Z2965,Z2965⟩,⟨Z3866,(R Z7645 u104 104),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4286 u86 86) u106 106),Z7803,Z88⟩,⟨(R Z941 u20 20),(R (R Z5081 u86 86) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2141,Z6000,Z2141,Z2141⟩,⟨(R u127 Z3251 127),Z6972,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4630,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u24 Z1197 24),(R Z5346 u86 86),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2344,Z6204,Z2344,Z2344⟩,⟨Z3493,Z7146,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z551 79),(R Z4787 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1542,(R (R (R Z5514 u26 26) u90 90) u106 106),Z1542,Z1542⟩,⟨(R u49 Z2550 49),Z6547,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3713,Z7282,Z3713,Z3713⟩⟩,⟨⟨Z717,Z4910,Z717,Z717⟩,⟨(R Z1896 u38 38),(R Z5747 u120 120),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z3056 127),Z6742,(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨(R Z3988 u86 86),(R Z7672 u104 104),(R Z3988 u86 86),(R Z3988 u86 86)⟩⟩⟩,⟨⟨⟨Z141,(R Z4364 u124 124),Z7833,Z141⟩,⟨Z1046,Z5134,Z1046,Z1046⟩,⟨Z2158,Z6032,Z2158,Z2158⟩,⟨(R u63 Z3268 63),(R Z7009 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4664 u106 106) u120 120),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1341,(R Z5372 u86 86),Z1341,Z1341⟩,⟨(R Z2372 u38 38),Z6256,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3557,Z7183,Z3557,Z3557⟩⟩,⟨⟨Z594,(R Z4811 u124 124),Z594,Z594⟩,⟨Z1629,(R (R Z5561 u26 26) u90 90),Z1629,Z1629⟩,⟨Z2753,Z6588,Z2753,Z2753⟩,⟨Z3745,(R Z7378 u104 104),Z3745,Z3745⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4950 u86 86) u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1969 102),Z5828,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z3151 127),Z6813,(R u127 Z3151 127),(R u127 Z3151 127)⟩,⟨Z4034,Z7710,Z4034,Z4034⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4116 u124 124),Z7747,(R u65 Z24 65)⟩,⟨(R u15 Z768 15),(R Z5005 u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2038,(R (R (R Z5850 u106 106) u120 120) u124 124),Z2038,Z2038⟩,⟨Z3211,Z6876,Z3211,Z3211⟩⟩,⟨⟨Z194,Z4424,Z194,Z194⟩,⟨Z1086,Z5179,Z1086,Z1086⟩,⟨Z2243,Z6132,Z2243,Z2243⟩,⟨Z3351,Z7056,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z449 65),Z4718,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u84 Z1437 84),(R (R Z5417 u86 86) u124 124),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2465,Z6415,Z2465,Z2465⟩,⟨Z3635,Z7233,Z3635,Z3635⟩⟩,⟨⟨(R u79 Z646 79),Z4855,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1737 u38 38),(R (R (R Z5586 u26 26) u90 90) u124 124),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2930 49),(R Z6652 u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3830,Z7485,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4180 u120 120),(R Z7777 u104 104),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5044 u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2122,Z5958,Z2122,Z2122⟩,⟨Z3227,Z6913,Z3227,Z3227⟩⟩,⟨⟨(R Z270 u38 38),Z4496,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1176 u88 88),(R (R (R Z5329 u26 26) u86 86) u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6176,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3437,Z7117,Z3437,Z3437⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4748 u120 120),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1503,(R Z5489 u106 106),Z1503,Z1503⟩,⟨(R u49 Z2518 49),(R Z6507 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3680,Z7255,Z3680,Z3680⟩⟩,⟨⟨Z695,(R Z4888 u106 106),Z695,Z695⟩,⟨(R u100 Z1848 100),Z5728,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2989 u26 26),Z6713,(R Z2989 u26 26),(R Z2989 u26 26)⟩,⟨Z3875,Z7650,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4300 u86 86),Z7811,(R u1 Z100 1)⟩,⟨Z960,(R (R Z5088 u26 26) u90 90),Z960,Z960⟩,⟨Z2145,Z6006,Z2145,Z2145⟩,⟨(R u127 Z3255 127),Z6980,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4638 u120 120),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1235,(R Z5351 u86 86),Z1235,Z1235⟩,⟨Z2349,Z6212,Z2349,Z2349⟩,⟨Z3500,(R Z7154 u104 104),Z3500,Z3500⟩⟩,⟨⟨Z565,(R Z4793 u86 86),Z565,Z565⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z5520 u26 26) u90 90),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2707 49),Z6555,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3722,Z7288,Z3722,Z3722⟩⟩,⟨⟨Z721,(R Z4919 u124 124),Z721,Z721⟩,⟨(R u102 Z1901 102),(R Z5751 u120 120),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z3075,Z6747,Z3075,Z3075⟩,⟨Z3998,Z7680,Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4376 u26 26) u90 90),Z7844,(R (R Z165 u20 20) u36 36)⟩,⟨Z1065,Z5143,Z1065,Z1065⟩,⟨Z2191,Z6042,Z2191,Z2191⟩,⟨(R u63 Z3272 63),(R Z7020 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z400 u88 88),Z4678,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1375,(R Z5393 u86 86),Z1375,Z1375⟩,⟨(R u102 Z2382 102),Z6278,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3575,Z7192,Z3575,Z3575⟩⟩,⟨⟨Z604,(R (R (R Z4819 u26 26) u90 90) u106 106),Z604,Z604⟩,⟨Z1655,(R (R (R Z5566 u26 26) u90 90) u106 106),Z1655,Z1655⟩,⟨(R u102 Z2787 102),(R Z6603 u104 104),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3756,Z7391,Z3756,Z3756⟩⟩,⟨⟨(R u79 Z749 79),(R Z4959 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z5832 u120 120),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u127 Z3162 127),Z6825,(R u127 Z3162 127),(R u127 Z3162 127)⟩,⟨Z4048,(R Z7716 u104 104),Z4048,Z4048⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4068 u26 26) u90 90),Z7725,(R u1 Z4 1)⟩,⟨(R u79 Z754 79),(R (R Z4966 u26 26) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1980,(R Z5838 u106 106),Z1980,Z1980⟩,⟨Z3177,Z6837,Z3177,Z3177⟩⟩,⟨⟨(R u84 Z175 84),(R (R Z4398 u26 26) u90 90),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R Z1074 u86 86),(R Z5165 u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2217,Z6079,Z2217,Z2217⟩,⟨(R u127 Z3300 127),Z7030,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4692,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1393,(R (R (R Z5400 u86 86) u106 106) u120 120),Z1393,Z1393⟩,⟨(R u102 Z2394 102),Z6302,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3595,Z7197,Z3595,Z3595⟩⟩,⟨⟨Z612,(R (R (R Z4824 u26 26) u90 90) u124 124),Z612,Z612⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5571 u26 26) u90 90) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2826 63),Z6625,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3762,Z7434,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4140,(R Z7753 u104 104),(R u65 Z31 65)⟩,⟨(R u79 Z789 79),(R Z5010 u124 124),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z5857 u120 120),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z3216,Z6896,Z3216,Z3216⟩⟩,⟨⟨(R u65 Z221 65),Z4456,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1091 24),Z5189,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2252,(R Z6143 u104 104),Z2252,Z2252⟩,⟨Z3359,Z7080,Z3359,Z3359⟩⟩,⟨⟨Z466,(R Z4732 u124 124),Z466,Z466⟩,⟨Z1478,(R (R (R Z5429 u26 26) u90 90) u124 124),Z1478,Z1478⟩,⟨Z2479,Z6454,Z2479,Z2479⟩,⟨Z3644,Z7240,Z3644,Z3644⟩⟩,⟨⟨(R u79 Z658 79),Z4877,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1786 u36 36),(R Z5605 u120 120),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2947 113),Z6668,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3854,Z7625,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4260 u26 26) u86 86) u90 90),Z7786,(R u65 Z66 65)⟩,⟨(R (R Z886 u20 20) u26 26),(R Z5051 u120 120),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨(R Z2133 u106 106),Z5978,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3237 63),Z6934,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u102 Z282 102),Z4512,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u24 Z1184 24),(R (R (R Z5336 u26 26) u86 86) u90 90),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2315,Z6190,Z2315,Z2315⟩,⟨Z3458,(R Z7130 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z530 15),(R Z4761 u106 106),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1514,(R Z5496 u120 120),Z1514,Z1514⟩,⟨(R u113 Z2537 113),Z6538,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3694,(R Z7273 u104 104),Z3694,Z3694⟩⟩,⟨⟨Z708,Z4897,Z708,Z708⟩,⟨(R u116 (R u100 Z1860 100) 116),(R (R Z5736 u106 106) u124 124),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R (R (R Z3016 u90 90) u106 106) u114 114),Z6726,(R (R (R Z3016 u90 90) u106 106) u114 114),(R (R (R Z3016 u90 90) u106 106) u114 114)⟩,⟨Z3881,Z7659,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4314 u26 26) u90 90),(R Z7822 u104 104),(R u65 Z118 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R (R Z5108 u26 26) u90 90) u106 106),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z2150,Z6012,Z2150,Z2150⟩,⟨(R u127 Z3260 127),(R Z6985 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4652 u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1277,(R Z5365 u86 86),Z1277,Z1277⟩,⟨Z2358,Z6228,Z2358,Z2358⟩,⟨Z3517,Z7163,Z3517,Z3517⟩⟩,⟨⟨Z582,(R Z4798 u86 86),Z582,Z582⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5537 u26 26) u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2732 113),Z6571,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3732,Z7338,Z3732,Z3732⟩⟩,⟨⟨(R u15 Z731 15),(R Z4941 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1956 102),(R (R Z5821 u106 106) u124 124),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z3096 u52 52),(R Z6757 u104 104),(R Z3096 u52 52),(R Z3096 u52 52)⟩,⟨Z4020,Z7691,Z4020,Z4020⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4096 u106 106),(R Z7734 u104 104),(R u1 Z12 1)⟩,⟨(R u15 Z760 15),(R (R Z4975 u26 26) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2016,(R Z5843 u106 106),Z2016,Z2016⟩,⟨Z3196,Z6847,Z3196,Z3196⟩⟩,⟨⟨(R u84 Z181 84),(R (R Z4406 u26 26) u90 90),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u24 Z1079 24),(R Z5172 u106 106),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2231,Z6088,Z2231,Z2231⟩,⟨Z3319,Z7042,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z426 1),(R Z4700 u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1404,(R Z5408 u86 86),Z1404,Z1404⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6315,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3615,Z7216,Z3615,Z3615⟩⟩,⟨⟨Z616,(R Z4835 u120 120),Z616,Z616⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5578 u26 26) u90 90) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2855 u115 115) u120 120),(R Z6634 u104 104),(R (R Z2855 u115 115) u120 120),(R (R Z2855 u115 115) u120 120)⟩,⟨Z3773,Z7439,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4162 u106 106),Z7759,(R u1 Z37 1)⟩,⟨(R u79 Z793 79),(R Z5033 u120 120),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2084,(R Z5863 u120 120),Z2084,Z2084⟩,⟨Z3220,Z6905,Z3220,Z3220⟩⟩,⟨⟨(R u65 Z232 65),Z4468,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1095,(R Z5322 u86 86),Z1095,Z1095⟩,⟨Z2261,Z6152,Z2261,Z2261⟩,⟨Z3376,Z7109,Z3376,Z3376⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4737 u26 26) u90 90),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1494,(R Z5457 u106 106),Z1494,Z1494⟩,⟨(R Z2504 u104 104),(R Z6467 u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3651,Z7244,Z3651,Z3651⟩⟩,⟨⟨Z688,(R Z4881 u124 124),Z688,Z688⟩,⟨Z1791,(R Z5647 u120 120),Z1791,Z1791⟩,⟨(R u113 Z2956 113),Z6675,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3861,(R Z7636 u104 104),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4272 u86 86),Z7796,(R u65 Z70 65)⟩,⟨(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z5074 u26 26) u86 86) u90 90),(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨Z2138,Z5990,Z2138,Z2138⟩,⟨(R u127 Z3248 127),Z6945,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4624 u106 106),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u24 Z1191 24),(R Z5341 u86 86),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2326,Z6199,Z2326,Z2326⟩,⟨Z3488,Z7136,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z544 79),(R Z4784 u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1529,(R Z5504 u124 124),Z1529,Z1529⟩,⟨(R u49 Z2547 49),(R Z6542 u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3701,Z7278,Z3701,Z3701⟩⟩,⟨⟨Z714,(R Z4902 u120 120),Z714,Z714⟩,⟨(R Z1892 u38 38),(R Z5740 u120 120),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z3024 63),Z6736,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3976,(R Z7667 u104 104),Z3976,Z3976⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4348,(R Z7828 u104 104),(R u65 Z129 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5125 u124 124),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z2154,Z6026,Z2154,Z2154⟩,⟨(R u63 Z3265 63),(R Z6994 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z353,(R Z4660 u106 106),Z353,Z353⟩,⟨(R Z1285 u90 90),(R Z5369 u86 86),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2367,Z6246,Z2367,Z2367⟩,⟨Z3550,Z7172,Z3550,Z3550⟩⟩,⟨⟨Z590,Z4807,Z590,Z590⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5541 u26 26) u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2744 113),Z6580,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3739,Z7357,Z3739,Z3739⟩⟩,⟨⟨(R u79 Z742 79),(R Z4947 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1960 102),(R Z5825 u120 120),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u63 Z3128 63),Z6782,(R u63 Z3128 63),(R u63 Z3128 63)⟩,⟨Z4028,(R Z7698 u104 104),Z4028,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4108,(R Z7741 u104 104),(R u65 Z21 65)⟩,⟨(R u15 Z764 15),Z4986,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z2027 u104 104),(R (R Z5847 u106 106) u120 120),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3201,(R Z6867 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u100 Z185 100),(R (R Z4418 u26 26) u90 90),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1083,(R (R Z5176 u106 106) u124 124),Z1083,Z1083⟩,⟨Z2240,Z6106,Z2240,Z2240⟩,⟨Z3326,Z7049,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z441 65),(R Z4712 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u84 Z1425 84),(R Z5414 u86 86),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6342,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3620,Z7228,Z3620,Z3620⟩⟩,⟨⟨(R u15 Z622 15),(R Z4852 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5583 u26 26) u90 90),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2912,(R Z6640 u104 104),Z2912,Z2912⟩,⟨Z3817,(R Z7472 u104 104),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4172,Z7765,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5040 u106 106) u124 124),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2108,Z5918,Z2108,Z2108⟩,⟨Z3224,Z6909,Z3224,Z3224⟩⟩,⟨⟨Z247,(R Z4488 u106 106),Z247,Z247⟩,⟨Z1167,(R Z5326 u86 86),Z1167,Z1167⟩,⟨Z2275,Z6170,Z2275,Z2275⟩,⟨Z3418,Z7113,Z3418,Z3418⟩⟩,⟨⟨(R Z507 u106 106),Z4745,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1499,(R Z5461 u120 120),Z1499,Z1499⟩,⟨(R u49 Z2511 49),Z6494,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3666,Z7251,Z3666,Z3666⟩⟩,⟨⟨Z692,(R Z4885 u106 106),Z692,Z692⟩,⟨(R Z1817 u115 115),(R Z5725 u106 106),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨Z2977,Z6688,Z2977,Z2977⟩,⟨Z3868,Z7646,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4288 u86 86) u106 106),Z7804,(R u1 Z89 1)⟩,⟨(R u84 Z948 84),(R Z5083 u86 86),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2142,(R Z6002 u104 104),Z2142,Z2142⟩,⟨(R u127 Z3252 127),Z6973,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4632,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1198 24),(R Z5347 u86 86),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2345,(R Z6206 u104 104),Z2345,Z2345⟩,⟨Z3495,Z7151,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z555 79),(R Z4788 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z5517 u26 26) u90 90),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2551 49),Z6548,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3716,Z7283,Z3716,Z3716⟩⟩,⟨⟨Z718,Z4916,Z718,Z718⟩,⟨Z1897,(R Z5748 u124 124),Z1897,Z1897⟩,⟨(R u127 Z3057 127),Z6743,(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3992,Z7676,Z3992,Z3992⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4368,Z7836,(R Z162 u20 20)⟩,⟨Z1048,Z5137,Z1048,Z1048⟩,⟨Z2159,Z6034,Z2159,Z2159⟩,⟨(R u63 Z3269 63),(R Z7016 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4668 u106 106) u124 124),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1343,(R (R Z5390 u86 86) u106 106),Z1343,Z1343⟩,⟨(R Z2373 u38 38),(R Z6266 u104 104),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3559,Z7186,Z3559,Z3559⟩⟩,⟨⟨Z595,(R (R Z4813 u26 26) u90 90),Z595,Z595⟩,⟨Z1645,(R (R Z5562 u26 26) u90 90),Z1645,Z1645⟩,⟨Z2768,Z6597,Z2768,Z2768⟩,⟨Z3746,Z7387,Z3746,Z3746⟩⟩,⟨⟨(R u79 Z746 79),(R Z4951 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1970 102),(R Z5829 u120 120),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z3152 127),Z6819,(R u127 Z3152 127),(R u127 Z3152 127)⟩,⟨(R Z4038 u120 120),Z7711,(R Z4038 u120 120),(R Z4038 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4120,(R Z7748 u104 104),(R u65 Z25 65)⟩,⟨(R u79 Z785 79),Z5006,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2039,(R (R Z5851 u106 106) u120 120),Z2039,Z2039⟩,⟨Z3212,Z6877,Z3212,Z3212⟩⟩,⟨⟨(R u1 Z200 1),Z4438,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1087 24),Z5183,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2245,Z6134,Z2245,Z2245⟩,⟨Z3352,Z7058,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z450 65),Z4720,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1443 u90 90) u124 124),(R (R Z5420 u26 26) u90 90),(R (R Z1443 u90 90) u124 124),(R (R Z1443 u90 90) u124 124)⟩,⟨Z2475,Z6416,Z2475,Z2475⟩,⟨Z3637,Z7236,Z3637,Z3637⟩⟩,⟨⟨(R u79 Z647 79),(R Z4856 u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5600,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u49 Z2932 49),Z6655,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3842,Z7488,Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4184 u124 124),(R Z7780 u104 104),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5045 u124 124),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2125,Z5960,Z2125,Z2125⟩,⟨Z3228,Z6915,Z3228,Z3228⟩⟩,⟨⟨(R Z271 u38 38),Z4500,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1177 u88 88),(R (R (R Z5332 u26 26) u86 86) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2300,Z6182,Z2300,Z2300⟩,⟨Z3451,(R Z7121 u104 104),Z3451,Z3451⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z4749 u124 124),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1504,(R Z5490 u106 106),Z1504,Z1504⟩,⟨(R u49 Z2524 49),(R Z6508 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3684,Z7256,Z3684,Z3684⟩⟩,⟨⟨Z697,Z4890,Z697,Z697⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z5729 u120 120),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R Z2990 u26 26),Z6714,(R Z2990 u26 26),(R Z2990 u26 26)⟩,⟨Z3876,Z7651,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4302 u86 86) u120 120),Z7814,(R u1 Z104 1)⟩,⟨(R Z969 u115 115),Z5091,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z2146,Z6007,Z2146,Z2146⟩,⟨(R u127 Z3256 127),Z6981,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4640 u120 120),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1259 u26 26),(R Z5352 u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2351,Z6214,Z2351,Z2351⟩,⟨Z3501,(R Z7157 u104 104),Z3501,Z3501⟩⟩,⟨⟨Z573,(R Z4794 u86 86),Z573,Z573⟩,⟨(R (R Z1552 u86 86) u90 90),(R (R Z5521 u26 26) u90 90),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2717 49),Z6556,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3724,Z7289,Z3724,Z3724⟩⟩,⟨⟨Z722,Z4920,Z722,Z722⟩,⟨(R u102 Z1905 102),(R Z5817 u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z3087,Z6749,Z3087,Z3087⟩,⟨Z4000,Z7681,Z4000,Z4000⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4378 u26 26) u90 90),Z7845,(R (R Z166 u20 20) u36 36)⟩,⟨Z1069,Z5144,Z1069,Z1069⟩,⟨Z2209,Z6062,Z2209,Z2209⟩,⟨(R u63 Z3273 63),(R Z7021 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z401 u104 104),Z4680,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1382,(R (R Z5394 u86 86) u120 120),Z1382,Z1382⟩,⟨(R u102 Z2383 102),Z6280,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3578,Z7193,Z3578,Z3578⟩⟩,⟨⟨Z605,(R (R Z4820 u26 26) u90 90),Z605,Z605⟩,⟨(R Z1656 u88 88),(R (R (R Z5567 u26 26) u90 90) u106 106),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R (R (R Z2801 u86 86) u114 114) u120 120),(R Z6604 u104 104),(R (R (R Z2801 u86 86) u114 114) u120 120),(R (R (R Z2801 u86 86) u114 114) u120 120)⟩,⟨Z3758,Z7397,Z3758,Z3758⟩⟩,⟨⟨(R u79 Z750 79),Z4960,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z5833 u124 124),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u127 Z3163 127),Z6827,(R u127 Z3163 127),(R u127 Z3163 127)⟩,⟨Z4052,(R Z7717 u104 104),Z4052,Z4052⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4072,Z7728,(R u1 Z5 1)⟩,⟨(R u79 Z755 79),(R (R Z4968 u26 26) u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1983,(R Z5839 u106 106),Z1983,Z1983⟩,⟨Z3182,(R Z6841 u104 104),Z3182,Z3182⟩⟩,⟨⟨(R u100 Z176 100),(R (R Z4400 u26 26) u90 90),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1075,Z5166,Z1075,Z1075⟩,⟨Z2218,Z6080,Z2218,Z2218⟩,⟨(R (R Z3316 u120 120) u124 124),Z7036,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z406,Z4694,Z406,Z406⟩,⟨Z1394,(R (R (R Z5401 u86 86) u106 106) u124 124),Z1394,Z1394⟩,⟨(R Z2397 u106 106),Z6310,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3596,Z7198,Z3596,Z3596⟩⟩,⟨⟨Z613,(R (R Z4825 u26 26) u90 90),Z613,Z613⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5572 u26 26) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2846 127),Z6628,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3763,Z7435,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4142,Z7754,(R u65 Z32 65)⟩,⟨(R u79 Z790 79),Z5030,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5858 u124 124),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z3217,Z6899,Z3217,Z3217⟩⟩,⟨⟨(R u65 Z225 65),(R Z4458 u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 Z1092 24),(R (R (R Z5313 u26 26) u86 86) u90 90),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2254,(R Z6144 u104 104),Z2254,Z2254⟩,⟨Z3372,Z7081,Z3372,Z3372⟩⟩,⟨⟨Z472,Z4733,Z472,Z472⟩,⟨Z1480,(R (R Z5430 u26 26) u90 90),Z1480,Z1480⟩,⟨(R Z2501 u104 104),Z6456,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3645,(R Z7241 u104 104),Z3645,Z3645⟩⟩,⟨⟨(R u79 Z659 79),Z4878,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1787 u36 36),Z5628,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2952 113),Z6669,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3858,Z7629,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4262 u86 86),Z7787,(R u65 Z67 65)⟩,⟨(R Z887 u20 20),(R Z5052 u124 124),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z2134 u106 106),Z5982,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3239 63),Z6935,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z284,Z4540,Z284,Z284⟩,⟨(R u24 Z1185 24),(R (R (R (R Z5337 u26 26) u86 86) u90 90) u120 120),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2317,Z6194,Z2317,Z2317⟩,⟨Z3460,Z7131,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z531 15),Z4763,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1515,(R Z5497 u124 124),Z1515,Z1515⟩,⟨(R u113 Z2538 113),Z6539,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3696,(R Z7274 u104 104),Z3696,Z3696⟩⟩,⟨⟨Z709,(R Z4898 u120 120),Z709,Z709⟩,⟨(R u116 (R u100 Z1864 100) 116),(R Z5737 u106 106),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R (R (R (R Z3017 u90 90) u106 106) u114 114) u124 124),Z6727,(R (R (R (R Z3017 u90 90) u106 106) u114 114) u124 124),(R (R (R (R Z3017 u90 90) u106 106) u114 114) u124 124)⟩,⟨Z3882,Z7662,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4320,(R Z7823 u104 104),(R u65 Z126 65)⟩,⟨(R u84 Z1010 84),(R (R (R Z5112 u26 26) u90 90) u120 120),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2151,Z6016,Z2151,Z2151⟩,⟨(R u127 Z3261 127),Z6987,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4654 u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1280,(R (R Z5366 u86 86) u106 106),Z1280,Z1280⟩,⟨Z2360,Z6230,Z2360,Z2360⟩,⟨Z3521,Z7165,Z3521,Z3521⟩⟩,⟨⟨Z585,(R (R Z4799 u26 26) u90 90),Z585,Z585⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5538 u26 26) u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2733 113),Z6572,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3733,Z7351,Z3733,Z3733⟩⟩,⟨⟨(R u15 Z734 15),(R Z4944 u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1957 102),(R Z5822 u106 106),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z3097 u52 52),Z6759,(R Z3097 u52 52),(R Z3097 u52 52)⟩,⟨(R Z4022 u106 106),Z7693,(R Z4022 u106 106),(R Z4022 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4098,Z7736,(R u1 Z18 1)⟩,⟨(R u15 Z761 15),(R (R (R Z4976 u26 26) u90 90) u120 120),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2022,(R (R Z5844 u106 106) u120 120),Z2022,Z2022⟩,⟨Z3197,(R Z6863 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u100 Z182 100),(R (R Z4408 u26 26) u90 90),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u24 Z1080 24),(R Z5173 u106 106),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2236,Z6100,Z2236,Z2236⟩,⟨Z3320,Z7043,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z434 65),(R Z4704 u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1413,(R (R Z5410 u86 86) u124 124),Z1413,Z1413⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6323 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3616,Z7222,Z3616,Z3616⟩⟩,⟨⟨Z617,(R Z4836 u124 124),Z617,Z617⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5580 u26 26) u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u24 Z2863 24),(R Z6635 u104 104),(R u24 Z2863 24),(R u24 Z2863 24)⟩,⟨Z3810,Z7442,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4164 u106 106),Z7761,(R u1 Z38 1)⟩,⟨(R u79 Z794 79),Z5035,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2104,Z5865,Z2104,Z2104⟩,⟨Z3221,Z6906,Z3221,Z3221⟩⟩,⟨⟨(R u65 Z237 65),Z4482,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1096,(R Z5323 u86 86),Z1096,Z1096⟩,⟨(R Z2263 u36 36),Z6156,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3378,Z7110,Z3378,Z3378⟩⟩,⟨⟨Z486,Z4738,Z486,Z486⟩,⟨Z1495,Z5458,Z1495,Z1495⟩,⟨(R Z2505 u104 104),Z6474,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3661,Z7246,Z3661,Z3661⟩⟩,⟨⟨Z689,Z4882,Z689,Z689⟩,⟨(R u100 Z1796 100),Z5659,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2958 113),Z6676,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3863,Z7641,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4282 u86 86),(R Z7801 u104 104),(R u65 Z71 65)⟩,⟨Z917,(R Z5076 u86 86),Z917,Z917⟩,⟨Z2139,Z5992,Z2139,Z2139⟩,⟨(R u127 Z3249 127),(R Z6964 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z294 u86 86),Z4626,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u24 Z1192 24),(R Z5344 u86 86),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2342,Z6200,Z2342,Z2342⟩,⟨Z3489,Z7139,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z545 79),(R (R (R Z4785 u26 26) u86 86) u90 90),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1530,(R (R Z5506 u120 120) u124 124),Z1530,Z1530⟩,⟨(R u49 Z2548 49),(R Z6543 u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3703,Z7279,Z3703,Z3703⟩⟩,⟨⟨Z715,(R Z4905 u86 86),Z715,Z715⟩,⟨(R Z1893 u38 38),(R Z5741 u124 124),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z3025 63),Z6738,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3980,(R Z7668 u104 104),Z3980,Z3980⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4356,(R Z7829 u104 104),(R u65 Z130 65)⟩,⟨(R (R u84 Z1017 84) u88 88),Z5127,(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨Z2155,Z6027,Z2155,Z2155⟩,⟨(R u63 Z3266 63),Z6999,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4661 u106 106) u120 120),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R Z1286 u90 90),(R (R Z5370 u86 86) u120 120),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2369 u38 38),Z6250,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3553,Z7173,Z3553,Z3553⟩⟩,⟨⟨Z591,Z4809,Z591,Z591⟩,⟨Z1606,(R (R (R Z5559 u26 26) u90 90) u106 106),Z1606,Z1606⟩,⟨(R u113 Z2745 113),Z6584,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3741,Z7361,Z3741,Z3741⟩⟩,⟨⟨(R u79 Z743 79),(R Z4948 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1967 102),(R Z5826 u124 124),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u63 Z3136 63),Z6791,(R u63 Z3136 63),(R u63 Z3136 63)⟩,⟨Z4030,Z7703,Z4030,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4110 u120 120),Z7743,(R u65 Z22 65)⟩,⟨(R u15 Z765 15),(R Z4988 u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2028 u104 104),(R (R Z5848 u106 106) u124 124),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3203,(R Z6868 u104 104),Z3203,Z3203⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),(R (R Z4420 u26 26) u90 90),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1084,(R Z5177 u106 106),Z1084,Z1084⟩,⟨Z2241,Z6122,Z2241,Z2241⟩,⟨Z3327,Z7051,Z3327,Z3327⟩⟩,⟨⟨(R u65 Z446 65),(R Z4714 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1426,(R (R (R Z5415 u86 86) u120 120) u124 124),Z1426,Z1426⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6411,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3632,Z7229,Z3632,Z3632⟩⟩,⟨⟨(R u15 Z634 15),Z4853,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R (R Z5584 u26 26) u90 90) u120 120) u124 124),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2920 49),(R Z6647 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3823,Z7479,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4174,Z7768,(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5042,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2109,Z5954,Z2109,Z2109⟩,⟨Z3225,(R Z6910 u104 104),Z3225,Z3225⟩⟩,⟨⟨Z261,Z4492,Z261,Z261⟩,⟨Z1168,(R (R (R Z5327 u26 26) u86 86) u90 90),Z1168,Z1168⟩,⟨(R u100 Z2277 100),Z6172,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3420,Z7114,Z3420,Z3420⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4746,(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1500,(R Z5462 u124 124),Z1500,Z1500⟩,⟨(R u49 Z2512 49),Z6496,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3668,Z7252,Z3668,Z3668⟩⟩,⟨⟨Z693,(R (R Z4886 u106 106) u120 120),Z693,Z693⟩,⟨(R u100 Z1846 100),Z5726,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2979,Z6696,Z2979,Z2979⟩,⟨Z3873,Z7647,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4294 u86 86),Z7807,(R u1 Z91 1)⟩,⟨(R u84 Z949 84),(R Z5084 u86 86),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2143,(R Z6003 u104 104),Z2143,Z2143⟩,⟨(R u127 Z3253 127),(R Z6975 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4634,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 Z1202 24),(R Z5348 u86 86),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2347,(R Z6207 u104 104),Z2347,Z2347⟩,⟨Z3496,(R Z7152 u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z556 79),(R Z4791 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R (R Z5518 u26 26) u90 90) u120 120),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2610 49),Z6551,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3718,Z7285,Z3718,Z3718⟩⟩,⟨⟨Z719,Z4917,Z719,Z719⟩,⟨(R u102 Z1899 102),Z5749,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z3063 127),Z6744,(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨(R (R Z3994 u26 26) u90 90),Z7677,(R (R Z3994 u26 26) u90 90),(R (R Z3994 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4370 u26 26) u90 90),Z7839,(R Z163 u36 36)⟩,⟨Z1063,Z5140,Z1063,Z1063⟩,⟨Z2162,Z6036,Z2162,Z2162⟩,⟨(R u63 Z3270 63),(R Z7017 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z380,(R Z4672 u106 106),Z380,Z380⟩,⟨Z1364,(R Z5391 u86 86),Z1364,Z1364⟩,⟨(R u102 Z2376 102),(R Z6267 u104 104),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3560,Z7190,Z3560,Z3560⟩⟩,⟨⟨Z602,(R (R Z4815 u26 26) u90 90),Z602,Z602⟩,⟨(R Z1653 u88 88),(R (R (R Z5563 u26 26) u90 90) u120 120),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2776 u38 38),Z6599,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3747,Z7388,Z3747,Z3747⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4952 u26 26) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z5830 u124 124),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u127 Z3153 127),(R Z6822 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩,⟨(R Z4040 u120 120),(R Z7713 u104 104),(R Z4040 u120 120),(R Z4040 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4134 u26 26) u90 90),(R Z7749 u104 104),(R u65 Z28 65)⟩,⟨(R u79 Z786 79),Z5007,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2040,Z5853,Z2040,Z2040⟩,⟨Z3213,Z6884,Z3213,Z3213⟩⟩,⟨⟨(R u1 Z201 1),Z4440,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1088 24),(R Z5184 u120 120),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2246,Z6136,Z2246,Z2246⟩,⟨Z3353,Z7062,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4724 u120 120) u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1447,(R (R (R Z5424 u26 26) u90 90) u106 106),Z1447,Z1447⟩,⟨Z2476,(R Z6423 u104 104),Z2476,Z2476⟩,⟨Z3639,Z7237,Z3639,Z3639⟩⟩,⟨⟨(R u79 Z648 79),(R Z4857 u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1765,(R Z5601 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2940 113),Z6656,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3847,(R Z7571 u104 104),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4186,(R Z7781 u104 104),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5047,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2128,Z5962,Z2128,Z2128⟩,⟨Z3229,Z6916,Z3229,Z3229⟩⟩,⟨⟨(R Z272 u38 38),(R Z4502 u120 120),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1179 u88 88),(R (R (R (R Z5333 u26 26) u86 86) u90 90) u106 106),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2303,Z6184,Z2303,Z2303⟩,⟨Z3452,Z7126,Z3452,Z3452⟩⟩,⟨⟨Z512,(R (R Z4754 u26 26) u90 90),Z512,Z512⟩,⟨Z1508,(R (R Z5491 u106 106) u120 120),Z1508,Z1508⟩,⟨(R u113 Z2534 113),Z6512,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3686,(R Z7258 u104 104),Z3686,Z3686⟩⟩,⟨⟨Z702,(R Z4891 u120 120),Z702,Z702⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z5730 u124 124),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R (R (R Z3012 u106 106) u114 114) u124 124),Z6719,(R (R (R Z3012 u106 106) u114 114) u124 124),(R (R (R Z3012 u106 106) u114 114) u124 124)⟩,⟨Z3878,(R Z7653 u104 104),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4304 u86 86) u120 120),Z7817,(R u65 Z115 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5095 u106 106),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z2147,Z6008,Z2147,Z2147⟩,⟨(R u127 Z3257 127),Z6982,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4644 u124 124),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1260 u26 26),(R (R Z5356 u86 86) u106 106),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2352,Z6216,Z2352,Z2352⟩,⟨Z3503,Z7158,Z3503,Z3503⟩⟩,⟨⟨Z579,(R Z4795 u86 86),Z579,Z579⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5530 u26 26) u90 90) u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2719 49),Z6564,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3725,Z7292,Z3725,Z3725⟩⟩,⟨⟨Z723,(R Z4937 u86 86),Z723,Z723⟩,⟨Z1911,(R Z5818 u106 106),Z1911,Z1911⟩,⟨(R Z3092 u52 52),Z6752,(R Z3092 u52 52),(R Z3092 u52 52)⟩,⟨Z4002,Z7684,Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R (R Z4380 u26 26) u90 90),Z7848,(R (R Z167 u20 20) u36 36)⟩,⟨(R Z1070 u86 86),(R Z5145 u120 120),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2210,Z6064,Z2210,Z2210⟩,⟨(R u63 Z3274 63),Z7022,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4682 u120 120),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1389,(R (R Z5395 u86 86) u124 124),Z1389,Z1389⟩,⟨(R u102 Z2388 102),Z6286,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3585,Z7194,Z3585,Z3585⟩⟩,⟨⟨Z606,(R (R Z4821 u26 26) u90 90),Z606,Z606⟩,⟨(R Z1657 u88 88),(R (R (R Z5568 u26 26) u90 90) u106 106),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2806,Z6608,Z2806,Z2806⟩,⟨Z3759,Z7423,Z3759,Z3759⟩⟩,⟨⟨(R u79 Z751 79),Z4962,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R u102 Z1976 102) u104 104),Z5834,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u127 Z3164 127),Z6828,(R u127 Z3164 127),(R u127 Z3164 127)⟩,⟨(R Z4058 u86 86),Z7721,(R Z4058 u86 86),(R Z4058 u86 86)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4076,Z7729,(R u1 Z8 1)⟩,⟨(R u79 Z757 79),(R (R (R Z4972 u26 26) u90 90) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2001,(R (R Z5841 u106 106) u124 124),Z2001,Z2001⟩,⟨Z3194,Z6842,Z3194,Z3194⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),(R (R Z4402 u26 26) u90 90),(R u100 (R u84 Z177 84) 100),(R u100 (R u84 Z177 84) 100)⟩,⟨(R u24 Z1077 24),Z5167,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2229,Z6083,Z2229,Z2229⟩,⟨Z3317,Z7038,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z414 1),Z4696,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1400,(R Z5404 u86 86),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6311,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3613,Z7200,Z3613,Z3613⟩⟩,⟨⟨Z614,Z4827,Z614,Z614⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5573 u26 26) u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z2847 127),(R Z6631 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3764,Z7436,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4144,Z7755,(R u65 Z34 65)⟩,⟨(R u79 Z791 79),Z5031,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R Z2056 u36 36) u38 38),Z5859,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z3218,Z6901,Z3218,Z3218⟩⟩,⟨⟨(R u65 Z226 65),(R Z4460 u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1093,(R Z5316 u86 86),Z1093,Z1093⟩,⟨Z2255,Z6148,Z2255,Z2255⟩,⟨Z3373,Z7095,Z3373,Z3373⟩⟩,⟨⟨(R Z480 u26 26),(R Z4735 u86 86),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1481,Z5432,Z1481,Z1481⟩,⟨(R Z2502 u104 104),Z6460,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3647,Z7242,Z3647,Z3647⟩⟩,⟨⟨(R u79 Z660 79),Z4879,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1788 u36 36),(R (R Z5635 u106 106) u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2953 113),Z6670,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3859,Z7632,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4264 u86 86),Z7790,(R u65 Z68 65)⟩,⟨(R (R Z888 u20 20) u26 26),Z5053,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2135,Z5983,Z2135,Z2135⟩,⟨(R u63 Z3242 63),(R Z6939 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4542 u120 120),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u24 Z1186 24),(R (R (R (R Z5338 u26 26) u86 86) u90 90) u124 124),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2318,Z6196,Z2318,Z2318⟩,⟨Z3465,Z7132,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z539 79),Z4764,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1516,(R Z5500 u120 120),Z1516,Z1516⟩,⟨(R (R (R u113 Z2540 113) u114 114) u115 115),Z6540,(R (R (R u113 Z2540 113) u114 114) u115 115),(R (R (R u113 Z2540 113) u114 114) u115 115)⟩,⟨Z3697,(R Z7276 u104 104),Z3697,Z3697⟩⟩,⟨⟨Z710,(R Z4899 u124 124),Z710,Z710⟩,⟨(R (R u100 Z1866 100) u104 104),Z5738,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z3018,Z6729,Z3018,Z3018⟩,⟨Z3883,Z7665,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4340,(R Z7825 u104 104),(R u65 Z127 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R (R Z5113 u26 26) u90 90) u124 124),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z2152,Z6022,Z2152,Z2152⟩,⟨(R u127 Z3263 127),Z6988,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4656 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1282 u90 90),(R Z5367 u86 86),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2361,Z6231,Z2361,Z2361⟩,⟨Z3524,Z7166,Z3524,Z3524⟩⟩,⟨⟨Z587,Z4805,Z587,Z587⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5539 u26 26) u90 90) u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2739 113),(R Z6575 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3735,(R Z7355 u104 104),Z3735,Z3735⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4945 u86 86) u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u102 Z1958 102),Z5823,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z3124,Z6762,Z3124,Z3124⟩,⟨(R Z4024 u106 106),Z7695,(R Z4024 u106 106),(R Z4024 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4100,Z7737,(R u65 Z19 65)⟩,⟨(R u15 Z762 15),(R (R (R Z4977 u26 26) u90 90) u124 124),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2024 u104 104),(R (R Z5845 u106 106) u124 124),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3198,(R Z6864 u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),(R (R (R Z4410 u26 26) u90 90) u120 120),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1081,(R Z5174 u106 106),Z1081,Z1081⟩,⟨Z2237,Z6102,Z2237,Z2237⟩,⟨Z3324,Z7047,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z437 65),Z4708,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1415 u20 20) u26 26),(R (R Z5412 u86 86) u120 120),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6328,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3618,Z7225,Z3618,Z3618⟩⟩,⟨⟨Z618,Z4838,Z618,Z618⟩,⟨Z1712,(R (R (R Z5581 u26 26) u90 90) u120 120),Z1712,Z1712⟩,⟨(R u24 Z2875 24),(R Z6636 u104 104),(R u24 Z2875 24),(R u24 Z2875 24)⟩,⟨Z3813,Z7444,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4168,Z7762,(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5038 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2105,(R (R Z5869 u120 120) u124 124),Z2105,Z2105⟩,⟨Z3222,Z6907,Z3222,Z3222⟩⟩,⟨⟨(R u65 Z239 65),Z4484,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1129,(R (R Z5324 u86 86) u120 120),Z1129,Z1129⟩,⟨(R Z2264 u36 36),Z6166,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3380,(R Z7111 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z496,Z4740,Z496,Z496⟩,⟨Z1496,Z5459,Z1496,Z1496⟩,⟨(R u49 Z2509 49),Z6476,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3663,Z7247,Z3663,Z3663⟩⟩,⟨⟨Z690,(R Z4883 u106 106),Z690,Z690⟩,⟨(R u100 Z1798 100),(R Z5661 u124 124),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2961,Z6684,Z2961,Z2961⟩,⟨Z3864,Z7643,Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z87,(R Z4284 u86 86),(R Z7802 u104 104),Z87⟩,⟨(R Z940 u20 20),(R Z5080 u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2140,Z5998,Z2140,Z2140⟩,⟨(R u127 Z3250 127),Z6971,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z300,Z4628,Z300,Z300⟩,⟨(R u24 Z1196 24),(R (R Z5345 u86 86) u106 106),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2343,Z6202,Z2343,Z2343⟩,⟨Z3491,Z7144,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z550 79),(R Z4786 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1536,(R (R Z5510 u26 26) u90 90),Z1536,Z1536⟩,⟨(R u49 Z2549 49),(R Z6544 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3710,Z7281,Z3710,Z3710⟩⟩,⟨⟨Z716,Z4908,Z716,Z716⟩,⟨(R Z1894 u38 38),(R Z5744 u120 120),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z3037 63),(R Z6741 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨(R Z3986 u86 86),(R Z7671 u104 104),(R Z3986 u86 86),(R Z3986 u86 86)⟩⟩⟩,⟨⟨⟨Z139,(R Z4360 u120 120),(R Z7832 u104 104),Z139⟩,⟨Z1023,Z5133,Z1023,Z1023⟩,⟨Z2156,Z6028,Z2156,Z2156⟩,⟨(R u63 Z3267 63),(R Z7002 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z366,(R (R Z4662 u106 106) u120 120),Z366,Z366⟩,⟨Z1287,(R (R Z5371 u86 86) u124 124),Z1287,Z1287⟩,⟨(R Z2370 u38 38),Z6254,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3555,Z7177,Z3555,Z3555⟩⟩,⟨⟨Z593,(R Z4810 u120 120),Z593,Z593⟩,⟨(R u24 Z1617 24),(R (R Z5560 u26 26) u90 90),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2750,Z6587,Z2750,Z2750⟩,⟨Z3742,(R Z7363 u104 104),Z3742,Z3742⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4949 u86 86) u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1968 102),Z5827,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z3140 63),Z6806,(R u63 Z3140 63),(R u63 Z3140 63)⟩,⟨Z4032,(R Z7705 u104 104),Z4032,Z4032⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4112 u120 120),Z7744,(R u65 Z23 65)⟩,⟨(R u15 Z767 15),Z5004,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2029,(R Z5849 u106 106),Z2029,Z2029⟩,⟨Z3208,Z6873,Z3208,Z3208⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z4422,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1085,Z5178,Z1085,Z1085⟩,⟨Z2242,Z6130,Z2242,Z2242⟩,⟨Z3328,Z7052,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z447 65),(R Z4716 u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 Z1428 84),(R (R Z5416 u86 86) u120 120),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2454,Z6412,Z2454,Z2454⟩,⟨Z3633,(R Z7231 u104 104),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z645 79),Z4854,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1736 u36 36),(R (R (R Z5585 u26 26) u90 90) u120 120),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2921 49),(R Z6651 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3829,Z7481,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4176,Z7775,(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z5043,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2121,Z5956,Z2121,Z2121⟩,⟨Z3226,Z6912,Z3226,Z3226⟩⟩,⟨⟨(R Z269 u38 38),Z4494,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1171,(R (R (R Z5328 u26 26) u86 86) u90 90),Z1171,Z1171⟩,⟨(R u100 Z2286 100),Z6174,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3434,Z7116,Z3434,Z3434⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4747,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1502,Z5463,Z1502,Z1502⟩,⟨(R u49 Z2514 49),Z6499,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3670,Z7253,Z3670,Z3670⟩⟩,⟨⟨Z694,(R (R Z4887 u106 106) u124 124),Z694,Z694⟩,⟨(R u116 (R u100 Z1847 100) 116),Z5727,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R Z2987 u26 26),Z6700,(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3874,Z7648,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4298 u86 86),Z7808,(R u1 Z92 1)⟩,⟨(R u84 Z951 84),(R (R Z5086 u86 86) u124 124),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2144,(R Z6004 u104 104),Z2144,Z2144⟩,⟨(R u127 Z3254 127),Z6977,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4636,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u24 (R Z1203 u20 20) 24),(R (R Z5350 u86 86) u124 124),(R u24 (R Z1203 u20 20) 24),(R u24 (R Z1203 u20 20) 24)⟩,⟨Z2348,(R Z6208 u104 104),Z2348,Z2348⟩,⟨Z3498,(R Z7153 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4792 u86 86) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1550 u86 86),(R (R (R Z5519 u26 26) u90 90) u124 124),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2706 49),Z6552,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3719,Z7286,Z3719,Z3719⟩⟩,⟨⟨Z720,(R Z4918 u120 120),Z720,Z720⟩,⟨(R u102 Z1900 102),(R (R Z5750 u120 120) u124 124),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z3068 u115 115) u124 124),Z6746,(R (R Z3068 u115 115) u124 124),(R (R Z3068 u115 115) u124 124)⟩,⟨(R (R Z3996 u26 26) u90 90),Z7678,(R (R Z3996 u26 26) u90 90),(R (R Z3996 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4372 u26 26) u90 90),Z7842,(R (R Z164 u20 20) u36 36)⟩,⟨Z1064,(R Z5141 u106 106),Z1064,Z1064⟩,⟨Z2189,Z6038,Z2189,Z2189⟩,⟨(R u63 Z3271 63),(R Z7018 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z390,Z4676,Z390,Z390⟩,⟨Z1366,(R Z5392 u86 86),Z1366,Z1366⟩,⟨Z2377,Z6274,Z2377,Z2377⟩,⟨Z3572,Z7191,Z3572,Z3572⟩⟩,⟨⟨Z603,(R (R Z4818 u26 26) u90 90),Z603,Z603⟩,⟨(R Z1654 u88 88),(R (R (R Z5564 u26 26) u90 90) u124 124),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2778 u38 38),Z6600,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3749,Z7390,Z3749,Z3749⟩⟩,⟨⟨(R u79 Z748 79),Z4955,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R u102 Z1972 102) u104 104),Z5831,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u127 Z3154 127),Z6824,(R u127 Z3154 127),(R u127 Z3154 127)⟩,⟨Z4046,(R Z7714 u104 104),Z4046,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4136 u26 26) u90 90),(R Z7750 u104 104),(R u65 Z29 65)⟩,⟨(R u79 Z787 79),Z5008,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2050,(R Z5855 u124 124),Z2050,Z2050⟩,⟨Z3214,Z6889,Z3214,Z3214⟩⟩,⟨⟨(R u1 Z206 1),(R Z4444 u106 106),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u24 Z1089 24),Z5186,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2248,Z6140,Z2248,Z2248⟩,⟨Z3355,Z7067,Z3355,Z3355⟩⟩,⟨⟨Z455,(R Z4726 u120 120),Z455,Z455⟩,⟨Z1452,(R (R Z5427 u26 26) u90 90),Z1452,Z1452⟩,⟨Z2477,(R Z6424 u104 104),Z2477,Z2477⟩,⟨Z3641,Z7238,Z3641,Z3641⟩⟩,⟨⟨(R u79 Z656 79),Z4858,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1782,Z5603,Z1782,Z1782⟩,⟨(R u113 Z2943 113),Z6659,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3848,(R Z7590 u104 104),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4188,Z7782,(R u65 Z63 65)⟩,⟨Z864,(R Z5048 u120 120),Z864,Z864⟩,⟨(R Z2130 u106 106),Z5964,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3233 63),Z6921,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z275,(R Z4504 u120 120),Z275,Z275⟩,⟨(R Z1180 u88 88),(R (R (R Z5334 u26 26) u86 86) u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2304,Z6186,Z2304,Z2304⟩,⟨Z3454,Z7127,Z3454,Z3454⟩⟩,⟨⟨(R u15 Z518 15),Z4757,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1509,(R (R Z5492 u106 106) u124 124),Z1509,Z1509⟩,⟨(R u113 Z2535 113),Z6520,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3690,Z7263,Z3690,Z3690⟩⟩,⟨⟨Z703,(R Z4892 u124 124),Z703,Z703⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z5734 u106 106),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R (R (R Z3013 u90 90) u114 114) u124 124),Z6720,(R (R (R Z3013 u90 90) u114 114) u124 124),(R (R (R Z3013 u90 90) u114 114) u124 124)⟩,⟨Z3879,Z7655,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4310 u86 86),(R Z7818 u104 104),(R u65 Z116 65)⟩,⟨(R u84 Z1004 84),(R Z5099 u120 120),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2148,Z6010,Z2148,Z2148⟩,⟨(R u127 Z3258 127),Z6983,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4646,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1273,(R Z5359 u86 86),Z1273,Z1273⟩,⟨Z2354,Z6220,Z2354,Z2354⟩,⟨Z3505,Z7159,Z3505,Z3505⟩⟩,⟨⟨Z580,(R (R Z4796 u86 86) u120 120),Z580,Z580⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5531 u26 26) u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2727 113),Z6567,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3726,Z7296,Z3726,Z3726⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z4938 u26 26) u86 86) u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1923,(R Z5819 u106 106),Z1923,Z1923⟩,⟨Z3094,Z6753,Z3094,Z3094⟩,⟨Z4004,Z7687,Z4004,Z4004⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R (R Z4394 u26 26) u90 90) u106 106),Z7851,(R u84 Z173 84)⟩,⟨(R Z1071 u86 86),(R Z5146 u124 124),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2212,(R Z6075 u104 104),Z2212,Z2212⟩,⟨(R u127 Z3293 127),Z7026,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4684 u120 120),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1390,(R (R Z5398 u86 86) u106 106),Z1390,Z1390⟩,⟨(R u102 Z2389 102),Z6290,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3587,(R Z7195 u104 104),Z3587,Z3587⟩⟩,⟨⟨Z607,(R (R Z4822 u26 26) u90 90),Z607,Z607⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R (R Z5569 u26 26) u90 90) u106 106) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2814 63),Z6612,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3760,Z7429,Z3760,Z3760⟩⟩,⟨⟨(R u79 Z752 79),(R Z4963 u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1977,(R (R Z5835 u120 120) u124 124),Z1977,Z1977⟩,⟨(R u127 Z3165 127),Z6829,(R u127 Z3165 127),(R u127 Z3165 127)⟩,⟨(R Z4060 u86 86),Z7722,(R Z4060 u86 86),(R Z4060 u86 86)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28657 ok28657)
