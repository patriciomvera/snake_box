import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s31926 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375425) (lf 990902979702374436) (lf 57349)) (node (lf 1237135) (lf 1008885487811067920) (lf 1237135) (lf 1237135)) (node (lf 99739700883462732043010058) (lf 918836583665713204) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974385) (lf 134155384815704) (lf 1974385) (lf 1974385))) (node (node (lf 7453250302387237781643) (lf 3178861) (lf 120958225006642) (lf 7453250302387237781643)) (node (lf 10920724715757726105608) (lf 7896026202248525037592) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 133605361344659) (lf 963883575726948416) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577880279) (lf 1062947375842476040) (lf 16577880279) (lf 16577880279))) (node (node (lf 10134659219) (lf 918820090991108124) (lf 1098989367538286666) (lf 10134659219)) (node (lf 16107552912) (lf 7527091322972686172188) (lf 16107552912) (lf 16107552912)) (node (lf 139103322218653) (lf 129749620613128) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980484317) (lf 828739303156154380) (lf 16980484317) (lf 16980484317))) (node (node (lf 87971199107220) (lf 131948912050211) (lf 87971199107220) (lf 87971199107220)) (node (lf 31339638497305) (lf 1080976068271767592) (lf 31339638497305) (lf 31339638497305)) (node (lf 66528037642341) (lf 860288695038050342) (lf 66528037642341) (lf 66528037642341)) (node (lf 3244301) (lf 945837291111759892) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335443) (lf 3293515) (lf 1098968476817358884) (lf 1335443)) (node (lf 10805813401) (lf 9150503874056812068880) (lf 10805813401) (lf 10805813401)) (node (lf 1679563) (lf 981896874993221684) (lf 1679563) (lf 1679563)) (node (lf 8255348851) (lf 801717702841434120) (lf 8255348851) (lf 8255348851))) (node (node (lf 95118293049483) (lf 3449251) (lf 1098999267303784498) (lf 95118293049483)) (node (lf 6862972516324592599178) (lf 8265060162915189489688) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 65426915254343) (lf 1117015860944044096) (lf 65426915254343) (lf 65426915254343)) (node (lf 113643749955258445950812216) (lf 115454627168264) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1946361877) (lf 94568939257900) (lf 1946361877) (lf 1946361877)) (node (lf 8929061901273685835922) (lf 8265069172313467502620) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1843297) (lf 76972793782284) (lf 1843297) (lf 1843297)) (node (lf 2105567) (lf 1098955282677694476) (lf 2105567) (lf 2105567))) (node (node (lf 14698127515) (lf 1008923975214694486) (lf 14698127515) (lf 14698127515)) (node (lf 11585104751532957909018) (lf 1117024657037197352) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16040960235) (lf 97862910787634) (lf 16040960235) (lf 16040960235)) (node (lf 3490073) (lf 1062970468271489044) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2617319431) (lf 3473749) (lf 990902979836592166) (lf 2617319431)) (node (lf 29139809902597) (lf 8264843990133075312664) (lf 29139809902597) (lf 29139809902597)) (node (lf 130306960629901) (lf 1135030259721961524) (lf 130306960629901) (lf 130306960629901)) (node (lf 68727597867123) (lf 81370839941128) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3154255887) (lf 3506559) (lf 120958627807288) (lf 3154255887)) (node (lf 11611234445) (lf 9150666008041444212760) (lf 11611234445) (lf 11611234445)) (node (lf 53332287348761) (lf 8043744299713359953998) (lf 53332287348761) (lf 53332287348761)) (node (lf 8389615675) (lf 666609716570521612) (lf 8389615675) (lf 8389615675))) (node (node (lf 3691192343) (lf 102265520603188) (lf 3691192343) (lf 3691192343)) (node (lf 1499191) (lf 102258474123304) (lf 1499191) (lf 1499191)) (node (lf 1990885) (lf 909808494965243924) (lf 1990885) (lf 1990885)) (node (lf 8658067521) (lf 738671709728833556) (lf 8658067521) (lf 8658067521))) (node (node (lf 121506572230805) (lf 8264825971336519286800) (lf 121506572230805) (lf 121506572230805)) (node (lf 16912957596) (lf 8265060173910305767468) (lf 16912957596) (lf 16912957596)) (node (lf 68727060930605) (lf 14965997638) (lf 68727060930605) (lf 68727060930605)) (node (lf 3326245) (lf 6567806592340562624548) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1138699) (lf 3375457) (lf 9002839863767970807850) (lf 1138699)) (node (lf 127005875364007) (lf 7895981166252251250712) (lf 127005875364007) (lf 127005875364007)) (node (lf 1679505) (lf 1008908577555349562) (lf 1679505) (lf 1679505)) (node (lf 136355885498596) (lf 828753594659684360) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1224996691971784712) (lf 774708756306296856) (lf 1098993765584617542) (lf 1224996691971784712)) (node (lf 11745452199) (lf 7600833263271384809500) (lf 11745452199) (lf 11745452199)) (node (lf 121510733373595) (lf 76972189384712) (lf 121510733373595) (lf 121510733373595)) (node (lf 14020102025499227619436) (lf 747674510937079820) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 48929945346069) (lf 927841589735833654) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076653869361651826838) (lf 918836583665713192) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16443613413) (lf 860288694903832612) (lf 16443613413) (lf 16443613413)) (node (lf 3195139) (lf 9002776801278559600660) (lf 3195139) (lf 3195139))) (node (node (lf 270351) (lf 918813493921382416) (lf 270351) (lf 270351)) (node (lf 680003) (lf 981880382318706734) (lf 680003) (lf 680003)) (node (lf 7584211047) (lf 1099000918181838922) (lf 7584211047) (lf 7584211047)) (node (lf 3522863) (lf 9002812838871671652388) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 90119) (lf 3506497) (lf 990907377748951076) (lf 90119)) (node (lf 8191210140627507527822) (lf 819734301314039824) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120410416455883) (lf 1080966172666970164) (lf 120410416455883) (lf 120410416455883)) (node (lf 1657386792662171752) (lf 129757136912479) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 15944059559941) (lf 3375473) (lf 909824988243640370) (lf 15944059559941)) (node (lf 32438747504683) (lf 7527109335172172431384) (lf 32438747504683) (lf 32438747504683)) (node (lf 133055538421906) (lf 1117005965339246656) (lf 133055538421906) (lf 133055538421906)) (node (lf 16577650871) (lf 945857082320945160) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013723795) (lf 4295295011) (lf 1098993765584797778) (lf 12013723795)) (node (lf 63225610018867) (lf 927827290380304412) (lf 63225610018867) (lf 63225610018867)) (node (lf 1135030266232520860) (lf 738667311078342668) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1056879) (lf 9002839847275296391180) (lf 1056879) (lf 1056879))) (node (node (lf 101165808427156) (lf 136350381572160) (lf 101165808427156) (lf 101165808427156)) (node (lf 66524816023593) (lf 1008919572671741992) (lf 66524816023593) (lf 66524816023593)) (node (lf 13282196226605860044900) (lf 122610311807014) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3440913) (lf 1062930883168223252) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1409359877) (lf 3490125) (lf 990889785696862246) (lf 1409359877)) (node (lf 15100813465) (lf 9150548910053085855760) (lf 15100813465) (lf 15100813465)) (node (lf 15906480331) (lf 1135019264605519924) (lf 15906480331) (lf 15906480331)) (node (lf 8255332403) (lf 76971719622664) (lf 8255332403) (lf 8255332403))) (node (node (lf 95118293049477) (lf 3187075) (lf 945857082321059896) (lf 95118293049477)) (node (lf 8633913991695749628042) (lf 7896134288639582126104) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 103366625961301253300994070) (lf 1135043453861691456) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136905775554745) (lf 14764670984) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 83417800140907063963435012) (lf 1116987276527599660) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 29140480991253) (lf 94561490010152) (lf 29140480991253) (lf 29140480991253)) (node (lf 1585337444088922144) (lf 1098955282677751820) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2056415) (lf 1062926485121990668) (lf 2056415) (lf 2056415))) (node (node (lf 14698111115) (lf 1117024659922944112) (lf 14698111115) (lf 14698111115)) (node (lf 12550824091) (lf 94562295382060) (lf 12550824091) (lf 12550824091)) (node (lf 16040943819) (lf 1098976173398417458) (lf 16040943819) (lf 16040943819)) (node (lf 3490077) (lf 9003074038853966594068) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208417415) (lf 3408215) (lf 120957419978790) (lf 11208417415)) (node (lf 88255274414891845003001860) (lf 83566373699608) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12322920488879339913230) (lf 837769590544482358) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7852679221) (lf 765702099425329160) (lf 7852679221) (lf 7852679221))) (node (node (lf 11745222795) (lf 783715955024183312) (lf 120958627938360) (lf 11745222795)) (node (lf 15906218149) (lf 85765396955164) (lf 15906218149) (lf 15906218149)) (node (lf 8120901657) (lf 8855446074954330406990) (lf 8120901657) (lf 8120901657)) (node (lf 16980599027) (lf 6125057699778824273932) (lf 16980599027) (lf 16980599027))) (node (node (lf 84023517546404981246148614) (lf 112155286732835) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730989123407757334) (lf 117653515960360) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1892515) (lf 105013293285396) (lf 1892515) (lf 1892515)) (node (lf 8657969249) (lf 6567788569145960087572) (lf 8657969249) (lf 8657969249))) (node (node (lf 88521223348365) (lf 702640709391581200) (lf 88521223348365) (lf 88521223348365)) (node (lf 516155) (lf 9150548925446248644652) (lf 516155) (lf 516155)) (node (lf 110016382146554406048989228) (lf 129749620613190) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3326247) (lf 990885387516067876) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2885804043) (lf 3490145) (lf 120957688283178) (lf 2885804043)) (node (lf 1035927981061849222) (lf 9297933715856727310360) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1974417) (lf 8043699252721969889338) (lf 1974417) (lf 1974417)) (node (lf 8121147507) (lf 120957419438088) (lf 8121147507) (lf 8121147507))) (node (node (lf 10805715085) (lf 89620398735384) (lf 134148203937862) (lf 10805715085)) (node (lf 16040452263) (lf 9150359765465805717532) (lf 16040452263) (lf 16040452263)) (node (lf 8191345281055680184474) (lf 105015708942344) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1711436586065756268) (lf 765688908372852748) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 48932092846101) (lf 1135007172595253302) (lf 48932092846101) (lf 48932092846101)) (node (lf 31339772813353) (lf 112155286831144) (lf 31339772813353) (lf 31339772813353)) (node (lf 16443547813) (lf 945846088077295652) (lf 16443547813) (lf 16443547813)) (node (lf 3260675) (lf 7748434233061047418900) (lf 3260675) (lf 3260675))) (node (node (lf 188431) (lf 1080943082922639376) (lf 188431) (lf 188431)) (node (lf 15302492292) (lf 1135002771931004974) (lf 15302492292) (lf 15302492292)) (node (lf 7449927727) (lf 115455701016658) (lf 7449927727) (lf 7449927727)) (node (lf 3359031) (lf 990893084097576996) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 120957285629988) (lf 1106053)) (node (lf 4362346525) (lf 927820693310537744) (lf 4362346525) (lf 4362346525)) (node (lf 1053962173263995018) (lf 117653516058676) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 16175194349) (lf 129749620686943) (lf 16175194349) (lf 16175194349))) (node (node (lf 42334217707533) (lf 3482023) (lf 945853785262669874) (lf 42334217707533)) (node (lf 90068884478223274941366282) (lf 981868287690801176) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7852417045) (lf 1080981565829988416) (lf 7852417045) (lf 7852417045)) (node (lf 66528306077785) (lf 1062950674377408520) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14161436819) (lf 112161125400616) (lf 134155183489112) (lf 14161436819)) (node (lf 92487031301390908245950482) (lf 1080949679992602652) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 794719) (lf 76972189859852) (lf 794719) (lf 794719)) (node (lf 1007711) (lf 1062926485121712140) (lf 1007711) (lf 1007711))) (node (node (lf 3959660571) (lf 927853684363739212) (lf 3959660571) (lf 3959660571)) (node (lf 136901614297241) (lf 1080981565829988392) (lf 136901614297241) (lf 136901614297241)) (node (lf 13282196226605860044840) (lf 1062954526560845862) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3391763) (lf 9002920916466635718676) (lf 3391763) (lf 3391763)))) (node (node (node (lf 2483200005) (lf 3440975) (lf 7748461264554416341030) (lf 2483200005)) (node (lf 352291) (lf 702645107438092312) (lf 352291) (lf 352291)) (node (lf 1810637) (lf 1135020364117164084) (lf 1810637) (lf 1810637)) (node (lf 16443662547) (lf 1098955282677071880) (lf 16443662547) (lf 16443662547))) (node (node (lf 7526974222789667537028) (lf 3416479) (lf 909828285704781880) (lf 7526974222789667537028)) (node (lf 59926403964941) (lf 8265105198911463276568) (lf 59926403964941) (lf 59926403964941)) (node (lf 135254830145746) (lf 9150548943038434689100) (lf 135254830145746) (lf 135254830145746)) (node (lf 1153058410315284664) (lf 14764802056) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 702645114753925252) (lf 95668450885678) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 64325255864357) (lf 963864884028997672) (lf 64325255864357) (lf 64325255864357)) (node (lf 1153045214564941984) (lf 860278798225293332) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2023615) (lf 6272631656766815633428) (lf 2023615) (lf 2023615))) (node (node (lf 10477894764999764770828) (lf 684626311687372816) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 16845856923) (lf 918828887084367916) (lf 16845856923) (lf 16845856923)) (node (lf 15772246187) (lf 105015709204536) (lf 15772246187) (lf 15772246187)) (node (lf 3473695) (lf 747687702794911780) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13745036271621) (lf 3227993) (lf 9003074048749571244070) (lf 13745036271621)) (node (lf 1026915284114751620) (lf 927825091356852248) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1695949) (lf 1080963973643763766) (lf 1695949) (lf 1695949)) (node (lf 8121131061) (lf 909817289648668680) (lf 8121131061) (lf 8121131061))) (node (node (lf 13892968591) (lf 89619861864464) (lf 1098979471933636664) (lf 13892968591)) (node (lf 11611185293) (lf 927827290380107804) (lf 11611185293) (lf 11611185293)) (node (lf 12765696389844703002698) (lf 8855446079352376918102) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 16846315739) (lf 7748371178268217606156) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429659287) (lf 123151745187875) (lf 14429659287) (lf 14429659287)) (node (lf 101717107859607) (lf 138546787024936) (lf 101717107859607) (lf 101717107859607)) (node (lf 1089999768121016482) (lf 122610311659540) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 17249050865) (lf 747678907909849108) (lf 17249050865) (lf 17249050865))) (node (node (lf 14832378013) (lf 7526974222785304559632) (lf 14832378013) (lf 14832378013)) (node (lf 1564855) (lf 9150666019036560490540) (lf 1564855) (lf 1564855)) (node (lf 139104127590605) (lf 111057050468426) (lf 139104127590605) (lf 139104127590605)) (node (lf 3260715) (lf 6789203550022498926628) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10403029131) (lf 3195235) (lf 1098999266766913578) (lf 10403029131)) (node (lf 57727112241189) (lf 918817891967991832) (lf 57727112241189) (lf 57727112241189)) (node (lf 6107619411) (lf 9150566947541339553850) (lf 6107619411) (lf 6107619411)) (node (lf 7986896983) (lf 828755793682972680) (lf 7986896983) (lf 7986896983))) (node (node (lf 1204243) (lf 774708756574732316) (lf 134148204068934) (lf 1204243)) (node (lf 11745468561) (lf 918820090991247388) (lf 11745468561) (lf 11745468561)) (node (lf 123709890977997) (lf 115455096930312) (lf 123709890977997) (lf 123709890977997)) (node (lf 16980599021) (lf 6789203536828359393292) (lf 16980599021) (lf 16980599021))) (node (node (lf 84628054144109948558278664) (lf 112155286855744) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 35737953558553) (lf 123151745286184) (lf 35737953558553) (lf 35737953558553)) (node (lf 7047274535) (lf 122606553071652) (lf 7047274535) (lf 7047274535)) (node (lf 3326211) (lf 8707664924895688933396) (lf 3326211) (lf 3326211))) (node (node (lf 1319063) (lf 774698305040252944) (lf 1319063) (lf 1319063)) (node (lf 12027664488512300269574) (lf 8855446057362144362542) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175194319) (lf 14967079000) (lf 16175194319) (lf 16175194319)) (node (lf 3506487) (lf 909817289648947236) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1138823) (lf 3342663) (lf 120957285761060) (lf 1138823)) (node (lf 6509830169) (lf 1080943082922835984) (lf 6509830169) (lf 6509830169)) (node (lf 182526178598986) (lf 136347495432244) (lf 182526178598986) (lf 182526178598986)) (node (lf 1974509) (lf 666609712007053320) (lf 1974509) (lf 1974509))) (node (node (lf 81000834017453136398098442) (lf 3252619) (lf 1062947375842787378) (lf 81000834017453136398098442)) (node (lf 129204361732267) (lf 1134990677303099416) (lf 129204361732267) (lf 129204361732267)) (node (lf 186924762021908) (lf 1080983764853276736) (lf 186924762021908) (lf 186924762021908)) (node (lf 70926621024313) (lf 111056580591624) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 29139004465171) (lf 123151745310760) (lf 129757136912488) (lf 29139004465171)) (node (lf 837769598262853778) (lf 7896125283639350624284) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1843423) (lf 76972190007308) (lf 1843423) (lf 1843423)) (node (lf 115457138689183988937637950) (lf 9002956940865608237068) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6107389979) (lf 1080976071694614604) (lf 6107389979) (lf 6107389979)) (node (lf 136351858475160) (lf 1080983764853276712) (lf 136351858475160) (lf 136351858475160)) (node (lf 7315742795) (lf 120957688340522) (lf 7315742795) (lf 7315742795)) (node (lf 3375385) (lf 81370840498196) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11074183301) (lf 3162451) (lf 91265371258918) (lf 11074183301)) (node (lf 1400995) (lf 702645109048705048) (lf 1400995) (lf 1400995)) (node (lf 14832738445) (lf 1117012562409111604) (lf 14832738445) (lf 14832738445)) (node (lf 16846315731) (lf 828743699054886920) (lf 16846315731) (lf 16846315731))) (node (node (lf 7527046286980976582788) (lf 3539325) (lf 990907379091128376) (lf 7527046286980976582788)) (node (lf 1417387) (lf 9150566928849641881624) (lf 1417387) (lf 1417387)) (node (lf 6510288983) (lf 9298167931624653324364) (lf 6510288983) (lf 6510288983)) (node (lf 2056315) (lf 1099008059235991560) (lf 2056315) (lf 2056315))) (node (node (lf 85772108734596) (lf 1080959579020197934) (lf 85772108734596) (lf 85772108734596)) (node (lf 11363716797751741530148) (lf 95661001654312) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 942115) (lf 801722103908155412) (lf 942115) (lf 942115)) (node (lf 2105473) (lf 7453223277486374420500) (lf 2105473) (lf 2105473))) (node (node (lf 1279038238836817932) (lf 7526956208386795044880) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 16980074653) (lf 1008900880973955116) (lf 16980074653) (lf 16980074653)) (node (lf 59930564993069) (lf 111057050353734) (lf 59930564993069) (lf 59930564993069)) (node (lf 3195173) (lf 990883188492779556) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9739988966106397196292) (lf 3473755) (lf 9002812842170206535722) (lf 9739988966106397196292)) (node (lf 88859811120685952419553314) (lf 1116976278524985368) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1695889) (lf 9150593966940080570422) (lf 1695889) (lf 1695889)) (node (lf 139104933028069) (lf 90166933094408) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 18143082815497) (lf 963859940119330832) (lf 111057654333510) (lf 18143082815497)) (node (lf 1433647) (lf 1116978477548240924) (lf 1433647) (lf 1433647)) (node (lf 121510733439179) (lf 9298276025712291807322) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846119099) (lf 8707601870102859120652) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429642887) (lf 138549404860468) (lf 14429642887) (lf 14429642887)) (node (lf 135801968320663) (lf 1080963973643681832) (lf 135801968320663) (lf 135801968320663)) (node (lf 7047258149) (lf 1062972117538930708) (lf 7047258149) (lf 7047258149)) (node (lf 17248952545) (lf 9002758786880050085908) (lf 17248952545) (lf 17248952545))) (node (node (lf 14832345229) (lf 774698303698042896) (lf 14832345229) (lf 14832345229)) (node (lf 11806492703664705568800) (lf 1008901980485484590) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 9298226494919463764140) (lf 111063493050442) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3359023) (lf 801730899531415588) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13624270987) (lf 3178857) (lf 8707691962986127622194) (lf 13624270987)) (node (lf 31338833158153) (lf 1116976278525083672) (lf 31338833158153) (lf 31338833158153)) (node (lf 6107586579) (lf 1008918473160097856) (lf 6107586579) (lf 6107586579)) (node (lf 16712130803) (lf 909824986230177800) (lf 16712130803) (lf 16712130803))) (node (node (lf 3422740499) (lf 837759151358033948) (lf 111057654448202) (lf 3422740499)) (node (lf 11678351504) (lf 1080949679992504348) (lf 11678351504) (lf 11678351504)) (node (lf 121510733389981) (lf 14965997576) (lf 121510733389981) (lf 121510733389981)) (node (lf 17249050861) (lf 801717706465624076) (lf 17249050861) (lf 17249050861))) (node (node (lf 84628054252200188107194376) (lf 117658683621440) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 66524279136281) (lf 927853678659469352) (lf 66524279136281) (lf 66524279136281)) (node (lf 16040911015) (lf 1098968476817285156) (lf 16040911015) (lf 16040911015)) (node (lf 3227913) (lf 990893083023835156) (lf 3227913) (lf 3227913))) (node (node (lf 1269911) (lf 79169132593168) (lf 1269911) (lf 1269911)) (node (lf 50033081294923) (lf 1008906378532012084) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911055) (lf 129749620555839) (lf 16040911055) (lf 16040911055)) (node (lf 3440955) (lf 1062939679261245476) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 90117) (lf 3408193) (lf 909817291662245924) (lf 90117)) (node (lf 1564823) (lf 1080943082922737680) (lf 1564823) (lf 1564823)) (node (lf 99740291179273090748661770) (lf 927843783054671924) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856946281) (lf 14765514856) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1155085) (lf 3244397) (lf 1098976173398474802) (lf 1155085)) (node (lf 10920940896786378440740) (lf 8264961083723387158552) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 133055538446547) (lf 981897974504865856) (lf 133055538446547) (lf 133055538446547)) (node (lf 16577880247) (lf 1098976173398310920) (lf 16577880247) (lf 16577880247))) (node (node (lf 10403094675) (lf 918820090991370268) (lf 120960372637778) (lf 10403094675)) (node (lf 16107536528) (lf 9150404801462079504412) (lf 16107536528) (lf 16107536528)) (node (lf 139103053652125) (lf 134148203995144) (lf 139103053652125) (lf 139103053652125)) (node (lf 9445872513900345131228) (lf 990893082486964236) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 828750302635278484) (lf 131952334995520) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 66524279119913) (lf 1117004865827602472) (lf 66524279119913) (lf 66524279119913)) (node (lf 62129454227497) (lf 945860936248999974) (lf 62129454227497) (lf 62129454227497)) (node (lf 3293453) (lf 81369766608916) (lf 3293453) (lf 3293453)))) (node (node (node (lf 729663413244969092) (lf 3342667) (lf 9003074047650059616292) (lf 729663413244969092)) (node (lf 10805813393) (lf 9298077826646756917264) (lf 10805813393) (lf 10805813393)) (node (lf 14832738507) (lf 1008918473160097844) (lf 14832738507) (lf 14832738507)) (node (lf 7852679251) (lf 828739301008310280) (lf 7852679251) (lf 7852679251))) (node (node (lf 112710479093899) (lf 3473785) (lf 1062947375842918450) (lf 112710479093899)) (node (lf 8633913991695816810658) (lf 8855355973274968883224) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 48934106488855) (lf 1135030259721961536) (lf 48934106488855) (lf 48934106488855)) (node (lf 113643491687329514818043960) (lf 120960372588552) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 3556974613) (lf 963864889196724268) (lf 3556974613) (lf 3556974613)) (node (lf 31339638579237) (lf 8265105201110486532124) (lf 31339638579237) (lf 31339638579237)) (node (lf 1585337444088922200) (lf 105012756545548) (lf 1585337444088922200) (lf 1585337444088922200)) (node (lf 2105535) (lf 120955675148300) (lf 2105535) (lf 2105535))) (node (node (lf 12550627475) (lf 1080983768276009050) (lf 12550627475) (lf 12550627475)) (node (lf 11585104751532957843482) (lf 1135039055815114792) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16846266603) (lf 105015306551346) (lf 16846266603) (lf 16846266603)) (node (lf 3375389) (lf 1098999265290518548) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4764803079) (lf 3490133) (lf 909818391173873702) (lf 4764803079)) (node (lf 55528894308389) (lf 8855139800492854706200) (lf 55528894308389) (lf 55528894308389)) (node (lf 1695823) (lf 1117024657037197364) (lf 1695823) (lf 1695823)) (node (lf 8121131123) (lf 1062930883167813640) (lf 8121131123) (lf 8121131123))) (node (node (lf 5301739535) (lf 3539327) (lf 101162049798200) (lf 5301739535)) (node (lf 15906218155) (lf 9298239960631389061144) (lf 15906218155) (lf 15906218155)) (node (lf 66526426882073) (lf 8265105228598277226574) (lf 66526426882073) (lf 66526426882073)) (node (lf 8255332443) (lf 990873291277369356) (lf 8255332443) (lf 8255332443))) (node (node (lf 5838675991) (lf 4295393315) (lf 5838675991) (lf 5838675991)) (node (lf 65424633258023) (lf 4295393320) (lf 65424633258023) (lf 65424633258023)) (node (lf 1876131) (lf 1004413777510744084) (lf 1876131) (lf 1876131)) (node (lf 8658034801) (lf 8707601874500905631764) (lf 8658034801) (lf 8658034801))) (node (node (lf 10537361549) (lf 8855121781696298680336) (lf 10537361549) (lf 10537361549)) (node (lf 138550948757660) (lf 9150503889449974857772) (lf 138550948757660) (lf 138550948757660)) (node (lf 62129722466349) (lf 14764728390) (lf 62129722466349) (lf 62129722466349)) (node (lf 3162407) (lf 6789167521225479897124) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1812045835) (lf 3408225) (lf 1062942977796128810) (lf 1812045835)) (node (lf 819750800901554310) (lf 8264916047727113371672) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16174915729) (lf 1080966172667019322) (lf 16174915729) (lf 16174915729)) (node (lf 138554908754148) (lf 909818389160312840) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1224996691971768328) (lf 783715955561054232) (lf 14764671046) (lf 1224996691971768328)) (node (lf 11745452175) (lf 7895981168451274506268) (lf 11745452175) (lf 11745452175)) (node (lf 138003407855819) (lf 81370235961352) (lf 138003407855819) (lf 138003407855819)) (node (lf 14020102025499227619436) (lf 9002758782482003574796) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 48929945346057) (lf 981884785264377910) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076653868811560468630) (lf 927843783054671912) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1941733) (lf 90166329393188) (lf 1941733) (lf 1941733)) (node (lf 3219847) (lf 6789203541226405904404) (lf 3219847) (lf 3219847))) (node (node (lf 778273) (lf 927820693310341136) (lf 778273) (lf 778273)) (node (lf 1876173) (lf 1008901980485582894) (lf 1876173) (lf 1876173)) (node (lf 7584211023) (lf 115455096979538) (lf 7584211023) (lf 7584211023)) (node (lf 3162419) (lf 828752496087728164) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 155655) (lf 3522881) (lf 945846088681275428) (lf 155655)) (node (lf 1318945) (lf 9150404794865009737744) (lf 1318945) (lf 1318945)) (node (lf 1053962173398221003) (lf 1135009369000722484) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1657395039200723052) (lf 129757339156588) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 42332338626565) (lf 3408241) (lf 9002920932959310135346) (lf 42332338626565)) (node (lf 32438747488267) (lf 918817891968090136) (lf 32438747488267) (lf 32438747488267)) (node (lf 1089990970954113170) (lf 1135020364117164096) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 9150697582724241866934) (lf 101160975794184) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161207443) (lf 10939269160) (lf 9003074072938827055186) (lf 14161207443)) (node (lf 63225878454323) (lf 963856087936139292) (lf 63225878454323) (lf 63225878454323)) (node (lf 9298167940976811278492) (lf 860278797688422412) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1056863) (lf 76971720097804) (lf 1056863) (lf 1056863))) (node (node (lf 1269787) (lf 136347495456832) (lf 1269787) (lf 1269787)) (node (lf 66524816023577) (lf 1080977167783411752) (lf 66524816023577) (lf 66524816023577)) (node (lf 108807751488355205487820840) (lf 105014501376038) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3457297) (lf 1098959680724058132) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483101701) (lf 3539277) (lf 801732000116785190) (lf 2483101701)) (node (lf 1008894837687255184) (lf 9298122862643030704144) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 13758980237) (lf 1008919572671742004) (lf 13758980237) (lf 13758980237)) (node (lf 7718199347) (lf 120955674394632) (lf 7718199347) (lf 7718199347))) (node (node (lf 112710479093893) (lf 3219847) (lf 101160975908920) (lf 112710479093893)) (node (lf 1417261) (lf 8265069170114444247064) (lf 1417261) (lf 1417261)) (node (lf 103367511432038939215151126) (lf 7896134317226884448332) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303956283577) (lf 6980042760) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 86321931657363) (lf 95668450787374) (lf 86321931657363) (lf 86321931657363)) (node (lf 64324987412517) (lf 819749693805658152) (lf 64324987412517) (lf 64324987412517)) (node (lf 12987084341976450662432) (lf 1099000914021089292) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2056383) (lf 1098955282677825548) (lf 2056383) (lf 2056383))) (node (node (lf 14698373275) (lf 1135039058432458864) (lf 14698373275) (lf 14698373275)) (node (lf 16845856947) (lf 918828887084269612) (lf 16845856947) (lf 16845856947)) (node (lf 16040943787) (lf 1098976173398679602) (lf 16040943787) (lf 16040943787)) (node (lf 3522845) (lf 6272640672762163413028) (lf 3522845) (lf 3522845)))) (node (node (node (lf 91269532598407) (lf 3424599) (lf 1098999266498478118) (lf 91269532598407)) (node (lf 88255274414894044026257412) (lf 819738698689347608) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 16040714443) (lf 918834384642506806) (lf 16040714443) (lf 16040714443)) (node (lf 8389599349) (lf 801730896981164040) (lf 8389599349) (lf 8389599349))) (node (node (lf 13892706443) (lf 89619861766160) (lf 1062970470687408184) (lf 13892706443)) (node (lf 1417357) (lf 819740897712603164) (lf 1417357) (lf 1417357)) (node (lf 66526963769369) (lf 9150593980134220103758) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980599019) (lf 6567779557548658819084) (lf 16980599019) (lf 16980599019))) (node (node (lf 10268893331) (lf 112155286855732) (lf 10268893331) (lf 10268893331)) (node (lf 101717107957927) (lf 119852807651368) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990891) (lf 81370236518420) (lf 1990891) (lf 1990891)) (node (lf 8657969217) (lf 747678906701889556) (lf 8657969217) (lf 8657969217))) (node (node (lf 10805813397) (lf 6346382602065745772560) (lf 10805813397) (lf 10805813397)) (node (lf 516151) (lf 8855446056262632734764) (lf 516151) (lf 516151)) (node (lf 110016824868412175078228012) (lf 134148203995206) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3424553) (lf 765702103586127908) (lf 3424553) (lf 3424553)))) (node (node (node (lf 2885902347) (lf 3514795) (lf 1062942977796276266) (lf 2885902347)) (node (lf 8486322024707295297670) (lf 783709902341521432) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16175079569) (lf 8265060181606887161914) (lf 16175079569) (lf 16175079569)) (node (lf 8121147495) (lf 91266444738568) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805715085) (lf 83567380529176) (lf 14764802118) (lf 10805715085)) (node (lf 16040452239) (lf 9150368772665060474908) (lf 16040452239) (lf 16040452239)) (node (lf 9224371956933029675162) (lf 6375915528) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1711438235534524524) (lf 990885385905455116) (lf 1711438235534524524) (lf 1711438235534524524))) (node (node (lf 48930482233353) (lf 1080966176089964602) (lf 48930482233353) (lf 48930482233353)) (node (lf 31339772813337) (lf 113254932676648) (lf 31339772813337) (lf 31339772813337)) (node (lf 1876133) (lf 1004418176631062564) (lf 1876133) (lf 1876133)) (node (lf 3285391) (lf 801722103438393364) (lf 3285391) (lf 3285391))) (node (node (lf 778263) (lf 1116971880478474256) (lf 778263) (lf 778263)) (node (lf 56630687948871) (lf 7896125293534955274286) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449731119) (lf 122609640210514) (lf 7449731119) (lf 7449731119)) (node (lf 3408183) (lf 828752498369429540) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138821) (lf 3227975) (lf 90166933520420) (lf 1138821)) (node (lf 6509830173) (lf 963849490866372624) (lf 6509830173) (lf 6509830173)) (node (lf 1053962173398212746) (lf 119852807749684) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16175194349) (lf 134148204068959) (lf 16175194349) (lf 16175194349))) (node (node (lf 42334217805837) (lf 3506545) (lf 9002956961756329164850) (lf 42334217805837)) (node (lf 90068884532266470469812234) (lf 1008889885857677336) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7852466197) (lf 1117010363385823296) (lf 7852466197) (lf 7852466197)) (node (lf 66528306077753) (lf 1098979471933243400) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7748434236364146507923) (lf 112155286855720) (lf 129749620686936) (lf 7748434236364146507923)) (node (lf 92487031319406406267060242) (lf 1116978477548437532) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 778331) (lf 122604942311436) (lf 778331) (lf 778331)) (node (lf 974959) (lf 1098955282677547020) (lf 974959) (lf 974959))) (node (node (lf 6107144219) (lf 1008918473160097827) (lf 6107144219) (lf 6107144219)) (node (lf 12416630936) (lf 1117010363385823272) (lf 12416630936) (lf 12416630936)) (node (lf 13282196226605860028456) (lf 1098983323579875366) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3277077) (lf 990907376675209236) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000375941) (lf 3457359) (lf 828753596807315494) (lf 10000375941)) (node (lf 417827) (lf 6346382606463792283672) (lf 417827) (lf 417827)) (node (lf 1941709) (lf 1008923970718318644) (lf 1941709) (lf 1941709)) (node (lf 16443662515) (lf 738671705165299720) (lf 16443662515) (lf 16443662515))) (node (node (lf 7527046280383705464964) (lf 3441021) (lf 990902981044551736) (lf 7527046280383705464964)) (node (lf 59926403915789) (lf 8855401009271242670104) (lf 59926403915789) (lf 59926403915789)) (node (lf 122060220809366) (lf 8265123241897275113548) (lf 122060220809366) (lf 122060220809366)) (node (lf 136905708437688) (lf 134155183489032) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 85772108734610) (lf 963865988708352046) (lf 85772108734610) (lf 85772108734610)) (node (lf 64325255864341) (lf 1008900880973791272) (lf 64325255864341) (lf 64325255864341)) (node (lf 843877) (lf 765693306889125908) (lf 843877) (lf 843877)) (node (lf 1958111) (lf 6567779561946705330196) (lf 1958111) (lf 1958111))) (node (node (lf 10477894764999764770828) (lf 6715299469142098378768) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 9224227823600260169882) (lf 927836086473326636) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224444023324234301610) (lf 122607895248952) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3490079) (lf 7453232293481722200100) (lf 3490079) (lf 3490079)))) (node (node (node (lf 22541129293829) (lf 3277145) (lf 6789203553321033809962) (lf 22541129293829)) (node (lf 1368103) (lf 963853888912687128) (lf 1368103) (lf 1368103)) (node (lf 15101190349) (lf 1116992771199598646) (lf 15101190349) (lf 15101190349)) (node (lf 8389566517) (lf 945846087204503560) (lf 8389566517) (lf 8389566517))) (node (node (lf 7600842263877932630150) (lf 79169334018064) (lf 9003074058645175894072) (lf 7600842263877932630150)) (node (lf 15906218149) (lf 981870486713860124) (lf 15906218149) (lf 15906218149)) (node (lf 12765570287405265141786) (lf 9150593984532266614870) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 16846315707) (lf 738667310608580620) (lf 16846315707) (lf 16846315707))) (node (node (lf 12282159251) (lf 123156241842228) (lf 12282159251) (lf 12282159251)) (node (lf 135802102669479) (lf 100059853537320) (lf 135802102669479) (lf 135802102669479)) (node (lf 1876069) (lf 81370840555540) (lf 1876069) (lf 1876069)) (node (lf 17249050849) (lf 990883187419037716) (lf 17249050849) (lf 17249050849))) (node (node (lf 10537312397) (lf 8264843985735028801552) (lf 10537312397) (lf 10537312397)) (node (lf 1564847) (lf 9298276000423524368428) (lf 1564847) (lf 1564847)) (node (lf 9298240007368016167084) (lf 122609103208522) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3309867) (lf 801730898323456036) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11476770955) (lf 3228003) (lf 1062942977796407338) (lf 11476770955)) (node (lf 31338833174537) (lf 963853888912785432) (lf 31338833174537) (lf 31338833174537)) (node (lf 7718232147) (lf 927853678659469376) (lf 7718232147) (lf 7718232147)) (node (lf 7986896951) (lf 93465468026888) (lf 7986896951) (lf 7986896951))) (node (node (lf 1543675923) (lf 783715955829489692) (lf 1099008059235991622) (lf 1543675923)) (node (lf 16174669997) (lf 927827290380206108) (lf 16174669997) (lf 16174669997)) (node (lf 139103322218715) (lf 122609640030216) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599005) (lf 7748434228663000907788) (lf 16980599005) (lf 16980599005))) (node (node (lf 84628054252200188107210772) (lf 113254932676643) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 66524816023607) (lf 131948912050216) (lf 66524816023607) (lf 66524816023607)) (node (lf 7986798663) (lf 120957285687332) (lf 7986798663) (lf 7986798663)) (node (lf 3350935) (lf 9002812830075578630164) (lf 3350935) (lf 3350935))) (node (node (lf 1319055) (lf 8264916043329066860560) (lf 1319055) (lf 1319055)) (node (lf 12027736546106338197510) (lf 837769590141796404) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175194287) (lf 12818645080) (lf 16175194287) (lf 16175194287)) (node (lf 3522871) (lf 945846087204782116) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1204359) (lf 3162443) (lf 1062970469345230884) (lf 1204359)) (node (lf 4362346513) (lf 1116971880478670864) (lf 4362346513) (lf 4362346513)) (node (lf 182524098199564) (lf 138546787123252) (lf 182524098199564) (lf 182524098199564)) (node (lf 2105585) (lf 738667307118723080) (lf 2105585) (lf 2105585))) (node (node (lf 81000834017453136196747268) (lf 3375481) (lf 1098976173398622258) (lf 81000834017453136196747268)) (node (lf 102816082649227) (lf 7600977376260437671960) (lf 102816082649227) (lf 102816082649227)) (node (lf 186924762071060) (lf 1117012562409111616) (lf 186924762071060) (lf 186924762071060)) (node (lf 66527500640313) (lf 120959835652104) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1946329107) (lf 131952334995496) (lf 134155183489128) (lf 1946329107)) (node (lf 1089973376620322978) (lf 8265060165114212745244) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1827035) (lf 122604942458892) (lf 1827035) (lf 1827035)) (node (lf 2105595) (lf 120955675017228) (lf 2105595) (lf 2105595))) (node (node (lf 10537361555) (lf 1008919577168183374) (lf 10537361555) (lf 10537361555)) (node (lf 16644513944) (lf 1080987063388209192) (lf 16644513944) (lf 16644513944)) (node (lf 7315742763) (lf 122610311839786) (lf 7315742763) (lf 7315742763)) (node (lf 3408153) (lf 1062930883168370708) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1220741) (lf 3375445) (lf 120957419700262) (lf 1220741)) (node (lf 1466531) (lf 7526974227183351070744) (lf 1466531) (lf 1466531)) (node (lf 15906480269) (lf 1135026961187029044) (lf 15906480269) (lf 15906480269)) (node (lf 16846315699) (lf 909808493555515400) (lf 16846315699) (lf 16846315699))) (node (node (lf 1171471) (lf 3359103) (lf 945857083797553208) (lf 1171471)) (node (lf 11611234445) (lf 8855446045267516456984) (lf 11611234445) (lf 11611234445)) (node (lf 8120901719) (lf 9150666036628746534988) (lf 8120901719) (lf 8120901719)) (node (lf 8389615731) (lf 6051198665889813790732) (lf 8389615731) (lf 8389615731))) (node (node (lf 1237015) (lf 1116988376039227438) (lf 1237015) (lf 1237015)) (node (lf 11363716797751741530132) (lf 95661806960680) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 106994141370981130044981282) (lf 1004400583371014164) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067577) (lf 7748371182666264117268) (lf 8658067577) (lf 8658067577))) (node (node (lf 1279039888305586188) (lf 7600743184681767469072) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 16979959965) (lf 1080958476085624876) (lf 16979959965) (lf 16979959965)) (node (lf 68727060930661) (lf 115455096930374) (lf 68727060930661) (lf 68727060930661)) (node (lf 3227941) (lf 747687705076613156) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9740061023700435124228) (lf 3490139) (lf 828755795830571050) (lf 9740061023700435124228)) (node (lf 88859811084653856798556166) (lf 1134990677302902808) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16174932113) (lf 918836583665762362) (lf 16174932113) (lf 16174932113)) (node (lf 1135043461982863588) (lf 1062939679260966920) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10035172900632860393480) (lf 1008895936393117712) (lf 1098989367538040902) (lf 10035172900632860393480)) (node (lf 11142112669538808283150) (lf 1134992876326158364) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 138003542139091) (lf 9150666047623862812768) (lf 138003542139091) (lf 138003542139091)) (node (lf 9298289549712696230074) (lf 9002749775282748817420) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429905047) (lf 837769597188259894) (lf 14429905047) (lf 14429905047)) (node (lf 7010591510958326464662) (lf 1116992771199516712) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7852630117) (lf 1099000914557960212) (lf 7852630117) (lf 7852630117)) (node (lf 1157563659344281824) (lf 6567806583544469602324) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 8117288054694580748428) (lf 79168327188496) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1441222253865320480) (lf 1135002771930906670) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 9298240007367613317292) (lf 111057654505546) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3408175) (lf 990889785562644516) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11476885643) (lf 3211625) (lf 909824986230341682) (lf 11476885643)) (node (lf 57728185999397) (lf 1134990677303001112) (lf 57728185999397) (lf 57728185999397)) (node (lf 7718199315) (lf 1080976068271767616) (lf 7718199315) (lf 7718199315)) (node (lf 16712130791) (lf 945853783786012680) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570256915) (lf 85766202220572) (lf 1098989367538155594) (lf 5570256915)) (node (lf 16107552940) (lf 1116978477548339228) (lf 16107552940) (lf 16107552940)) (node (lf 139103053766813) (lf 14764728328) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249050845) (lf 9002812825677532119052) (lf 17249050845) (lf 17249050845))) (node (node (lf 101715094462613) (lf 123151745286179) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737953542185) (lf 963882476215304232) (lf 35737953542185) (lf 35737953542185)) (node (lf 16577781927) (lf 1099000915631702052) (lf 16577781927) (lf 16577781927)) (node (lf 3293449) (lf 828743702276407316) (lf 3293449) (lf 3293449))) (node (node (lf 1269903) (lf 918813493921480720) (lf 1269903) (lf 1269903)) (node (lf 50033081278475) (lf 1116992771199516724) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040911023) (lf 129755190755416) (lf 16040911023) (lf 16040911023)) (node (lf 3506491) (lf 1098968476817080356) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 286725) (lf 3440961) (lf 9002920925262728740900) (lf 286725)) (node (lf 1826967) (lf 1116971880478572560) (lf 1826967) (lf 1826967)) (node (lf 99740291233316286277107722) (lf 981886979388424244) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 70926084186217) (lf 14764802143) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 15944059559947) (lf 3342701) (lf 7748542335944778924082) (lf 15944059559947)) (node (lf 10920940896786378440712) (lf 9150404799263056248856) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 119861130453138) (lf 1008919572671742016) (lf 119861130453138) (lf 119861130453138)) (node (lf 16577781975) (lf 101159767834632) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013707411) (lf 1080953531236483100) (lf 120960372768850) (lf 12013707411)) (node (lf 1466419) (lf 837755296893321244) (lf 1466419) (lf 1466419)) (node (lf 1135030266232520908) (lf 666609717040283660) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1056891) (lf 828739304229896204) (lf 1056891) (lf 1056891))) (node (node (lf 101165338640532) (lf 131948912074816) (lf 101165338640532) (lf 101165338640532)) (node (lf 66524279119897) (lf 1135019264605519912) (lf 66524279119897) (lf 66524279119897)) (node (lf 66527500738601) (lf 105014501244966) (lf 66527500738601) (lf 66527500738601)) (node (lf 3326221) (lf 120956211740692) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1089541) (lf 3391821) (lf 6567806593440074252326) (lf 1089541)) (node (lf 15100813469) (lf 8265069165716397735952) (lf 15100813469) (lf 15100813469)) (node (lf 13758980237) (lf 1080976068271767604) (lf 13758980237) (lf 13758980237)) (node (lf 7852679219) (lf 76970511663112) (lf 7852679219) (lf 7852679219))) (node (node (lf 86321394720901) (lf 3506553) (lf 1098976173398753330) (lf 86321394720901)) (node (lf 8633859947400709554314) (lf 9150503878454858579992) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 65426781003847) (lf 1117024657037197376) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955258445145505848) (lf 115455700910088) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 3557007381) (lf 981879287706239020) (lf 3557007381) (lf 3557007381)) (node (lf 31339638579221) (lf 9150548916650155622428) (lf 31339638579221) (lf 31339638579221)) (node (lf 1585320401457315872) (lf 76972794044428) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 2056439) (lf 1062970467734618124) (lf 2056439) (lf 2056439))) (node (node (lf 14698111123) (lf 1080987066810892384) (lf 14698111123) (lf 14698111123)) (node (lf 94905178124557991190806554) (lf 1135043453861691432) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15906726091) (lf 122607492595762) (lf 15906726091) (lf 15906726091)) (node (lf 3391773) (lf 1062930883168501780) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4765048839) (lf 3539285) (lf 91266445148198) (lf 4765048839)) (node (lf 29140078338053) (lf 9150287705672744402968) (lf 29140078338053) (lf 29140078338053)) (node (lf 12322920488879339946054) (lf 1135039055815114804) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 8389566579) (lf 1098959680723648520) (lf 8389566579) (lf 8389566579))) (node (node (lf 5301985295) (lf 131952334995523) (lf 1062950674377670712) (lf 5301985295)) (node (lf 1417381) (lf 9298275989428408090648) (lf 1417381) (lf 1417381)) (node (lf 8120967257) (lf 9298122896727891165262) (lf 8120967257) (lf 8120967257)) (node (lf 8255332411) (lf 666609717644263436) (lf 8255332411) (lf 8255332411))) (node (node (lf 5838659603) (lf 10939269172) (lf 5838659603) (lf 5838659603)) (node (lf 93694038668630720082395158) (lf 112155286732840) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1925351) (lf 945837291984273428) (lf 1925351) (lf 1925351)) (node (lf 8658034785) (lf 9002749779680795328532) (lf 8658034785) (lf 8658034785))) (node (node (lf 121506572230797) (lf 9150269686876188377104) (lf 121506572230797) (lf 121506572230797)) (node (lf 16912842908) (lf 8265069181109560524844) (lf 16912842908) (lf 16912842908)) (node (lf 68726792233005) (lf 14967078982) (lf 68726792233005) (lf 68726792233005)) (node (lf 3227943) (lf 765702101304426532) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2885787659) (lf 3440993) (lf 7748542331546732412970) (lf 2885787659)) (node (lf 1035927981531652258) (lf 8855211858086892765208) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1974497) (lf 1116994970222854202) (lf 1974497) (lf 1974497)) (node (lf 138555110105316) (lf 945847186716147720) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 9731956877) (lf 89620398637080) (lf 6980042822) (lf 9731956877)) (node (lf 16040452267) (lf 8264916049926136627228) (lf 16040452267) (lf 16040452267)) (node (lf 120410684874907) (lf 105014366601224) (lf 120410684874907) (lf 120410684874907)) (node (lf 1711438235534573684) (lf 6789167508031340363788) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 31337759285257) (lf 1008906383028650038) (lf 31337759285257) (lf 31337759285257)) (node (lf 1515577) (lf 1008908577555300392) (lf 1515577) (lf 1515577)) (node (lf 15906676901) (lf 122606552924196) (lf 15906676901) (lf 15906676901)) (node (lf 3227907) (lf 801722102230433812) (lf 3227907) (lf 3227907))) (node (node (lf 221207) (lf 981863889644093456) (lf 221207) (lf 221207)) (node (lf 1679493) (lf 1080959575597252654) (lf 1679493) (lf 1679493)) (node (lf 7584210991) (lf 120960372695122) (lf 7584210991) (lf 7584210991)) (node (lf 3277107) (lf 7748461263454904713252) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 155659) (lf 3547567) (lf 8707809048879858073636) (lf 155659)) (node (lf 2214830105) (lf 837748699823554576) (lf 2214830105) (lf 2214830105)) (node (lf 981897982156300426) (lf 112155286831156) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1657395039200723048) (lf 134155183489119) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 24740957921293) (lf 3441009) (lf 945853784188928050) (lf 24740957921293)) (node (lf 58827831894059) (lf 927825091357048856) (lf 58827831894059) (lf 58827831894059)) (node (lf 7852466259) (lf 981902372551442496) (lf 7852466259) (lf 7852466259)) (node (lf 2039929) (lf 120958627545096) (lf 2039929) (lf 2039929))) (node (node (lf 12013756563) (lf 4496818216) (lf 14764802136) (lf 12013756563)) (node (lf 63225475784723) (lf 981870486714056732) (lf 63225475784723) (lf 63225475784723)) (node (lf 1135028616763637916) (lf 1004393985764278284) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 1007735) (lf 120955674869772) (lf 1007735) (lf 1007735))) (node (node (lf 1946378259) (lf 138546787123235) (lf 1946378259) (lf 1946378259)) (node (lf 66524279021593) (lf 1135020364117164072) (lf 66524279021593) (lf 66524279021593)) (node (lf 13282160193960349040680) (lf 91266445205542) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3490065) (lf 909808494495481876) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1409392645) (lf 3359055) (lf 8707664934791293583398) (lf 1409392645)) (node (lf 303139) (lf 9150593946049359642640) (lf 303139) (lf 303139)) (node (lf 121509793849485) (lf 1080977167783411764) (lf 121509793849485) (lf 121509793849485)) (node (lf 16577896691) (lf 76972793364488) (lf 16577896691) (lf 16577896691))) (node (node (lf 112711552966797) (lf 3375485) (lf 101162049650744) (lf 112711552966797)) (node (lf 24741897609229) (lf 9150512885654113337368) (lf 24741897609229) (lf 24741897609229)) (node (lf 103367511432038939215052822) (lf 8265069198701746569292) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140754200477940) (lf 129749620555784) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 86321931657349) (lf 819750800632234030) (lf 86321931657349) (lf 86321931657349)) (node (lf 64324987412501) (lf 94562295316520) (lf 64324987412501) (lf 64324987412501)) (node (lf 17248821469) (lf 738671709124853780) (lf 17248821469) (lf 17248821469)) (node (lf 2023663) (lf 9003074034455920082956) (lf 2023663) (lf 2023663))) (node (node (lf 1286173) (lf 5756068777307456864272) (lf 1286173) (lf 1286173)) (node (lf 12550758555) (lf 1008900880973856812) (lf 12550758555) (lf 12550758555)) (node (lf 16846250187) (lf 1099000916571226162) (lf 16846250187) (lf 16846250187)) (node (lf 3359007) (lf 6567788577942053109796) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13745036271623) (lf 3490135) (lf 1062940778773151782) (lf 13745036271623)) (node (lf 94569074278532) (lf 83567179005976) (lf 94569074278532) (lf 94569074278532)) (node (lf 13893197967) (lf 981884780365217846) (lf 13893197967) (lf 13893197967)) (node (lf 68727597867061) (lf 828752495148040200) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11745222791) (lf 819744752043212816) (lf 1098999267706437688) (lf 11745222791)) (node (lf 1941677) (lf 85766202261532) (lf 1941677) (lf 1941677)) (node (lf 12691900407449987498008) (lf 9298276019115222040654) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 16980599003) (lf 6789140486433576091660) (lf 16980599003) (lf 16980599003))) (node (node (lf 10268893319) (lf 113260637044788) (lf 10268893319) (lf 10268893319)) (node (lf 101717107957911) (lf 123151745187880) (lf 101717107957911) (lf 101717107957911)) (node (lf 1925283) (lf 122605479329812) (lf 1925283) (lf 1925283)) (node (lf 8657838145) (lf 7453232284685629177876) (lf 8657838145) (lf 8657838145))) (node (node (lf 121506840682645) (lf 702640710196887568) (lf 121506840682645) (lf 121506840682645)) (node (lf 516143) (lf 9150593961442522431532) (lf 516143) (lf 516143)) (node (lf 139104127639757) (lf 134155384815686) (lf 139104127639757) (lf 139104127639757)) (node (lf 3162411) (lf 8707628904894762926116) (lf 3162411) (lf 3162411)))) (node (node (node (lf 5033517067) (lf 3539297) (lf 120957688414250) (lf 5033517067)) (node (lf 31338833174565) (lf 819738698689445912) (lf 31338833174565) (lf 31338833174565)) (node (lf 1080987069697327248) (lf 8265069188806141919290) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 8121147479) (lf 1062940778772611080) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187981) (lf 1008895936929988632) (lf 134155183489094) (lf 1187981)) (node (lf 96218744414351) (lf 819740897712701468) (lf 96218744414351) (lf 96218744414351)) (node (lf 9224371956933029609626) (lf 14965850120) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067245789) (lf 765688909446594572) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 48932092846089) (lf 112155286831139) (lf 48932092846089) (lf 48932092846089)) (node (lf 66524279136309) (lf 117653516058664) (lf 66524279136309) (lf 66524279136309)) (node (lf 1892455) (lf 105014367027236) (lf 1892455) (lf 1892455)) (node (lf 3293443) (lf 990889784488902676) (lf 3293443) (lf 3293443))) (node (node (lf 86441664369572614215221262) (lf 1134986279256391696) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 47834057990151) (lf 8265060175009817395246) (lf 47834057990151) (lf 47834057990151)) (node (lf 16175194347) (lf 14765514840) (lf 16175194347) (lf 16175194347)) (node (lf 3424567) (lf 8707691955289546227748) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 1062939679261392932) (lf 1204357)) (node (lf 2214797329) (lf 981863889644290064) (lf 2214797329) (lf 2214797329)) (node (lf 1679437) (lf 123151745286196) (lf 1679437) (lf 1679437)) (node (lf 1974511) (lf 134155384815720) (lf 1974511) (lf 1974511))) (node (node (lf 80999653353768227677749252) (lf 3539313) (lf 120958225154098) (lf 80999653353768227677749252)) (node (lf 90068884532267569981440010) (lf 1080947480969347096) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 186924762071122) (lf 1135024762163740736) (lf 186924762071122) (lf 186924762071122)) (node (lf 66528305946681) (lf 5906153480) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1220629) (lf 123151745089571) (lf 134148204068952) (lf 1220629)) (node (lf 102816619585683) (lf 1134992876326354972) (lf 102816619585683) (lf 102816619585683)) (node (lf 778327) (lf 909804096918732812) (lf 778327) (lf 778327)) (node (lf 974943) (lf 909804097522712588) (lf 974943) (lf 974943))) (node (node (lf 3959644179) (lf 1008918477656555596) (lf 3959644179) (lf 3959644179)) (node (lf 16644513974) (lf 1135024762163740712) (lf 16644513974) (lf 16644513974)) (node (lf 1925227) (lf 105014769680426) (lf 1925227) (lf 1925227)) (node (lf 3293461) (lf 945837292588253204) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11074117765) (lf 3490127) (lf 828753597881057318) (lf 11074117765)) (node (lf 1351843) (lf 702645108243398680) (lf 1351843) (lf 1351843)) (node (lf 1679501) (lf 1080981565829988404) (lf 1679501) (lf 1679501)) (node (lf 16577880275) (lf 747678904554258440) (lf 16577880275) (lf 16577880275))) (node (node (lf 7527046286980976582794) (lf 3473789) (lf 909828286778523704) (lf 7527046286980976582794)) (node (lf 1351139264859242508) (lf 9150548914451132366872) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 1108007568553951382) (lf 8855446073854818779212) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140754200477880) (lf 129749620686856) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 83572884127876) (lf 981880387217866798) (lf 83572884127876) (lf 83572884127876)) (node (lf 64324987297813) (lf 1080958476085461032) (lf 64324987297813) (lf 64324987297813)) (node (lf 876647) (lf 1004396185324437524) (lf 876647) (lf 876647)) (node (lf 1958079) (lf 6789140490831622602772) (lf 1958079) (lf 1958079))) (node (node (lf 1279039888305635348) (lf 6862873421732043227152) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12550774941) (lf 963864884029161516) (lf 12550774941) (lf 12550774941)) (node (lf 1941613) (lf 105015709335608) (lf 1941613) (lf 1941613)) (node (lf 3522847) (lf 7748380198661611896868) (lf 3522847) (lf 3522847)))) (node (node (node (lf 22541666230281) (lf 3359067) (lf 801734198066298922) (lf 22541666230281)) (node (lf 30239724216359) (lf 1008889885857480728) (lf 30239724216359) (lf 30239724216359)) (node (lf 1843407) (lf 8265060179407863906358) (lf 1843407) (lf 1843407)) (node (lf 112434676557187077582389300) (lf 90165859352584) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1187857) (lf 918823943845543952) (lf 111056580591686) (lf 1187857)) (node (lf 130303739076749) (lf 1008892084880736284) (lf 130303739076749) (lf 130303739076749)) (node (lf 12765696389844703002650) (lf 9298167937122211463254) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 16846250203) (lf 990882087370522636) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429642899) (lf 123151745310772) (lf 14429642899) (lf 14429642899)) (node (lf 100617327796375) (lf 918834384642424872) (lf 100617327796375) (lf 100617327796375)) (node (lf 7315726437) (lf 122605479460884) (lf 7315726437) (lf 7315726437)) (node (lf 17249018097) (lf 747678908983590932) (lf 17249018097) (lf 17249018097))) (node (node (lf 121506572181645) (lf 8855139796094808195088) (lf 121506572181645) (lf 121506572181645)) (node (lf 1441187619047669792) (lf 819750793317351470) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 8855504637150434525356) (lf 120959835824202) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3326251) (lf 7453286336677250744356) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13624254603) (lf 3309923) (lf 828760193877082162) (lf 13624254603)) (node (lf 57728185999399) (lf 1008889885857579032) (lf 57728185999399) (lf 57728185999399)) (node (lf 5839151123) (lf 963882476215304256) (lf 5839151123) (lf 5839151123)) (node (lf 7986798647) (lf 1062942977795899400) (lf 7986798647) (lf 7986798647))) (node (node (lf 3422724115) (lf 89620667072540) (lf 945866979402203210) (lf 3422724115)) (node (lf 16174669969) (lf 963856087936040988) (lf 16174669969) (lf 16174669969)) (node (lf 123709890977949) (lf 12818513928) (lf 123709890977949) (lf 123709890977949)) (node (lf 141304224719069) (lf 801717705391882252) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 84628054252196339615170568) (lf 113260637044800) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 31339772715033) (lf 136347495432232) (lf 31339772715033) (lf 31339772715033)) (node (lf 7986798631) (lf 122610311790628) (lf 7986798631) (lf 7986798631)) (node (lf 3178761) (lf 828743699994705940) (lf 3178761) (lf 3178761))) (node (node (lf 1564833) (lf 9150359758868735950864) (lf 1564833) (lf 1564833)) (node (lf 12027736550504384708614) (lf 100059853537332) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943823) (lf 6980100184) (lf 16040943823) (lf 16040943823)) (node (lf 3277113) (lf 90165859631140) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204363) (lf 3195211) (lf 1098999266364260388) (lf 1204363)) (node (lf 6509830161) (lf 1134986279256588304) (lf 6509830161) (lf 6509830161)) (node (lf 1495254455082893324) (lf 927853678659469364) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 1990771) (lf 747674506507681800) (lf 1990771) (lf 1990771))) (node (node (lf 81000834017453136398098436) (lf 3408249) (lf 120958225285170) (lf 81000834017453136398098436)) (node (lf 129205167055019) (lf 7896125281440327368728) (lf 129205167055019) (lf 129205167055019)) (node (lf 1761367) (lf 1135026961187029056) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950943320) (lf 111057654333448) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 3556941843) (lf 94568939159596) (lf 1099008066215379052) (lf 3556941843)) (node (lf 1089971177395601554) (lf 8855355975473992138780) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1827031) (lf 120955675074572) (lf 1827031) (lf 1827031)) (node (lf 2105591) (lf 76972793987084) (lf 2105591) (lf 2105591))) (node (node (lf 10537361547) (lf 1080977171206242382) (lf 10537361547) (lf 10537361547)) (node (lf 1531963) (lf 1117015860944044072) (lf 1531963) (lf 1531963)) (node (lf 8255266891) (lf 93465468461098) (lf 8255266891) (lf 8255266891)) (node (lf 3424537) (lf 1098959680724205588) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1351813) (lf 3391829) (lf 1098969576328708134) (lf 1351813)) (node (lf 1351717) (lf 7600761203478323494936) (lf 1351717) (lf 1351717)) (node (lf 14832738445) (lf 1080987063388209204) (lf 14832738445) (lf 14832738445)) (node (lf 16309182643) (lf 81369766199304) (lf 16309182643) (lf 16309182643))) (node (node (lf 1140973579) (lf 3383707) (lf 8707809059874974351416) (lf 1140973579)) (node (lf 15906218155) (lf 9150593950447406153752) (lf 15906218155) (lf 15906218155)) (node (lf 5973401625) (lf 9298239989218691383372) (lf 5973401625) (lf 5973401625)) (node (lf 8389615723) (lf 6124985642184786214924) (lf 8389615723) (lf 8389615723))) (node (node (lf 1677910035) (lf 1135002774548742190) (lf 1677910035) (lf 1677910035)) (node (lf 11363716796102272647188) (lf 1008901980485435432) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1892581) (lf 81370236370964) (lf 1892581) (lf 1892581)) (node (lf 8658067569) (lf 738671708655091732) (lf 8658067569) (lf 8658067569))) (node (node (lf 86322065875085) (lf 7895891089861657165840) (lf 86322065875085) (lf 86322065875085)) (node (lf 12483657884) (lf 1116987273641459756) (lf 12483657884) (lf 12483657884)) (node (lf 62129722662989) (lf 122609640030278) (lf 62129722662989) (lf 62129722662989)) (node (lf 3260709) (lf 8707610890496253411364) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9740061028098481635332) (lf 3539291) (lf 828755796904312874) (lf 9740061028098481635332)) (node (lf 88859811120682653817520134) (lf 774702702281457688) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1843405) (lf 963872580610555962) (lf 1843405) (lf 1843405)) (node (lf 1135043461982863588) (lf 1098968476816801800) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1224988445433233416) (lf 1080953530431176720) (lf 115454627168326) (lf 1224988445433233416)) (node (lf 11142328850567594852366) (lf 774704901304713244) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 121510733439131) (lf 9298240000213807661152) (lf 121510733439131) (lf 121510733439131)) (node (lf 2072701) (lf 6272640659568023879692) (lf 2072701) (lf 2072701))) (node (node (lf 7896026202252887867526) (lf 100066497396790) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651925158) (lf 1135007169977434152) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7315693605) (lf 860278799299035172) (lf 7315693605) (lf 7315693605)) (node (lf 3162371) (lf 7453250299084138692628) (lf 3162371) (lf 3162371))) (node (node (lf 270363) (lf 837748699420753936) (lf 270363) (lf 270363)) (node (lf 581699) (lf 918829986595995694) (lf 581699) (lf 581699)) (node (lf 1957999) (lf 1062960569982378058) (lf 1957999) (lf 1957999)) (node (lf 3440943) (lf 801730900605157412) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13624369291) (lf 3309929) (lf 945853783786176562) (lf 13624369291)) (node (lf 57727112224777) (lf 819738699360550936) (lf 57727112224777) (lf 57727112224777)) (node (lf 63227757748243) (lf 1117004865827602496) (lf 63227757748243) (lf 63227757748243)) (node (lf 16712130775) (lf 97862440861704) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570453523) (lf 89620667170844) (lf 120959835897930) (lf 5570453523)) (node (lf 131953073684624) (lf 1134992876326256668) (lf 131953073684624) (lf 131953073684624)) (node (lf 139103322218701) (lf 14967078920) (lf 139103322218701) (lf 139103322218701)) (node (lf 16980549869) (lf 828739301948194828) (lf 16980549869) (lf 16980549869))) (node (node (lf 101715631349909) (lf 123156241842240) (lf 101715631349909) (lf 101715631349909)) (node (lf 35737953542169) (lf 981896874993221672) (lf 35737953542169) (lf 35737953542169)) (node (lf 66528037642343) (lf 860280998456541222) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326217) (lf 8707691946493453205524) (lf 3326217) (lf 3326217))) (node (node (lf 1564827) (lf 927820693310439440) (lf 1564827) (lf 1564827)) (node (lf 58829174300683) (lf 1135007169977434164) (lf 58829174300683) (lf 58829174300683)) (node (lf 16040714415) (lf 129749620613208) (lf 16040714415) (lf 16040714415)) (node (lf 3522875) (lf 7748542328248197529636) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 548869) (lf 3473729) (lf 945846087607533604) (lf 548869)) (node (lf 1564815) (lf 1134986279256490000) (lf 1564815) (lf 1564815)) (node (lf 99740291233317385788735498) (lf 1008908577555300404) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13577380161132323242088) (lf 14967079016) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 42332338626571) (lf 3285391) (lf 909824987169898546) (lf 42332338626571)) (node (lf 1400875) (lf 837753097870065688) (lf 1400875) (lf 1400875)) (node (lf 133055269986450) (lf 1080977167783411776) (lf 133055269986450) (lf 133055269986450)) (node (lf 16577781943) (lf 909828284765110280) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161191059) (lf 94568939094056) (lf 1098999269451268178) (lf 14161191059)) (node (lf 32439284441139) (lf 918820090991345692) (lf 32439284441139) (lf 32439284441139)) (node (lf 1008927827197264028) (lf 1004384090159480844) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 1056887) (lf 8707691942095406694412) (lf 1056887) (lf 1056887))) (node (node (lf 101165808427158) (lf 136347495432227) (lf 101165808427158) (lf 101165808427158)) (node (lf 35737953443865) (lf 981897974504865832) (lf 35737953443865) (lf 35737953443865)) (node (lf 66528037642281) (lf 120959098208294) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375377) (lf 81370840350740) (lf 3375377) (lf 3375377)))) (node (node (node (lf 872488965) (lf 3457357) (lf 765703203097755686) (lf 872488965)) (node (lf 10805780625) (lf 8265105194513416765456) (lf 10805780625) (lf 10805780625)) (node (lf 14832738507) (lf 1117004865827602484) (lf 14832738507) (lf 14832738507)) (node (lf 7986896947) (lf 945832893064773640) (lf 7986896947) (lf 7986896947))) (node (node (lf 95118293082253) (lf 3539321) (lf 9003074055346641010738) (lf 95118293082253)) (node (lf 8633913990596238000266) (lf 9298077831044803428376) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 103367511432038939215151174) (lf 1135039055815114816) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 113643749955257345633878072) (lf 1098993765584617480) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 3556941829) (lf 1008900885470511148) (lf 3556941829) (lf 3556941829)) (node (lf 64325255864371) (lf 9150593952646429409308) (lf 64325255864371) (lf 64325255864371)) (node (lf 12987084341976450662432) (lf 1062926485121916940) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2056431) (lf 1098999264753647628) (lf 2056431) (lf 2056431))) (node (node (lf 12550627467) (lf 1117015863829921888) (lf 12550627467) (lf 12550627467)) (node (lf 12550824107) (lf 819749693805723692) (lf 12550824107) (lf 12550824107)) (node (lf 15906726059) (lf 122610311905330) (lf 15906726059) (lf 15906726059)) (node (lf 3473693) (lf 1098959680724336660) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208351879) (lf 3359063) (lf 1098969576328855590) (lf 11208351879)) (node (lf 88255274378863047984037892) (lf 774702701744554008) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12322920488879339945998) (lf 1135043453861691444) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 68727329415221) (lf 747687700647411720) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 11745239183) (lf 734172510832263184) (lf 1098979471933505592) (lf 11745239183)) (node (lf 11611185293) (lf 774704900767809564) (lf 11611185293) (lf 11611185293)) (node (lf 6510288921) (lf 8265123242996786741326) (lf 6510288921) (lf 6510288921)) (node (lf 8255135803) (lf 9002677717688710758412) (lf 8255135803) (lf 8255135803))) (node (node (lf 5838921751) (lf 4496818228) (lf 5838921751) (lf 5838921751)) (node (lf 93696104730989123407855638) (lf 113254932578344) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1990887) (lf 1004418175557320724) (lf 1990887) (lf 1990887)) (node (lf 8658034753) (lf 6272640663966070390804) (lf 8658034753) (lf 8658034753))) (node (node (lf 14832345243) (lf 9297843639466133225488) (lf 14832345243) (lf 14832345243)) (node (lf 532543) (lf 8265105209906579554348) (lf 532543) (lf 532543)) (node (lf 110016824881924623630630956) (lf 6980100166) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3309863) (lf 765702102512386084) (lf 3309863) (lf 3309863)))) (node (node (node (lf 5033271307) (lf 3473761) (lf 909820590197129258) (lf 5033271307)) (node (lf 1035923583015338118) (lf 9150359763266782461976) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1843345) (lf 1135009369000771642) (lf 1843345) (lf 1843345)) (node (lf 2023543) (lf 91265370996744) (lf 2023543) (lf 2023543))) (node (node (lf 1187983) (lf 83567178965016) (lf 129749620555846) (lf 1187983)) (node (lf 11745419407) (lf 8855211860285916020764) (lf 11745419407) (lf 11745419407)) (node (lf 138003407790235) (lf 105014500835336) (lf 138003407790235) (lf 138003407790235)) (node (lf 1711438235534573676) (lf 765688907164893196) (lf 1711438235534573676) (lf 1711438235534573676))) (node (node (lf 48929945329673) (lf 1080963977066709046) (lf 48929945329673) (lf 48929945329673)) (node (lf 35737953558581) (lf 1080966172666970152) (lf 35737953558581) (lf 35737953558581)) (node (lf 2007269) (lf 909817291058266148) (lf 2007269) (lf 2007269)) (node (lf 3252619) (lf 7453286327881157722132) (lf 3252619) (lf 3252619))) (node (node (lf 221199) (lf 1008885487810969616) (lf 221199) (lf 221199)) (node (lf 1876101) (lf 1116988373153087534) (lf 1876101) (lf 1876101)) (node (lf 7449960495) (lf 122610312167506) (lf 7449960495) (lf 7449960495)) (node (lf 3424565) (lf 828752497295687716) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 9002956954059747770404) (lf 77978150488493595035746308)) (node (lf 2214830097) (lf 918813493921579024) (lf 2214830097) (lf 2214830097)) (node (lf 1053955576194228362) (lf 113254932676660) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 1657395039200706664) (lf 134155385667700) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 42333143965709) (lf 3457393) (lf 990907378688475186) (lf 42333143965709)) (node (lf 90067113590792198824411146) (lf 963853888912883736) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5973368853) (lf 1008923970718318656) (lf 5973368853) (lf 5973368853)) (node (lf 66528440393833) (lf 101162049536008) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14161240211) (lf 112155286634531) (lf 129757136912472) (lf 14161240211)) (node (lf 63225878437907) (lf 1008892084880932892) (lf 63225878437907) (lf 63225878437907)) (node (lf 1135030266232406172) (lf 1004400582834143244) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 1007727) (lf 76972793839628) (lf 1007727) (lf 1007727))) (node (node (lf 1946378251) (lf 138546787147840) (lf 1946378251) (lf 1946378251)) (node (lf 94300641436780481642561560) (lf 1008923970718318632) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 13282196222757368004648) (lf 122606687420454) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3522833) (lf 909808495569223700) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2483134469) (lf 3408207) (lf 9002812839971183280166) (lf 2483134469)) (node (lf 319523) (lf 9298275985030361579536) (lf 319523) (lf 319523)) (node (lf 130305886871693) (lf 1117005965339246644) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846332147) (lf 1062926485121237000) (lf 16846332147) (lf 16846332147))) (node (node (lf 6346382602072256233604) (lf 3391869) (lf 1098979471933358136) (lf 6346382602072256233604)) (node (lf 59926403964965) (lf 8043744270026546003992) (lf 59926403964965) (lf 59926403964965)) (node (lf 103367511432038389123694614) (lf 8265105227498765598796) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1153058410315284664) (lf 134148203937800) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 702645114753925252) (lf 837765199141748782) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 31339638464533) (lf 918828887084204072) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101304993) (lf 1004392886789505044) (lf 15101304993) (lf 15101304993)) (node (lf 2023647) (lf 6125057704176870785044) (lf 2023647) (lf 2023647))) (node (node (lf 15944730714125) (lf 684626310882066448) (lf 15944730714125) (lf 15944730714125)) (node (lf 16845856939) (lf 1135001672419278892) (lf 16845856939) (lf 16845856939)) (node (lf 16846250155) (lf 101160975851576) (lf 16846250155) (lf 16846250155)) (node (lf 3408159) (lf 6789149506826970382372) (lf 3408159) (lf 3408159)))) (node (node (node (lf 22541129293831) (lf 3178841) (lf 1098969576328986662) (lf 22541129293831)) (node (lf 125355399856260) (lf 918817891967893528) (lf 125355399856260) (lf 125355399856260)) (node (lf 1071978770998050958) (lf 1008906378532094006) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8121131109) (lf 90164651393032) (lf 8121131109) (lf 8121131109))) (node (node (lf 13892706439) (lf 79169132453904) (lf 1062950674377801784) (lf 13892706439)) (node (lf 15906218125) (lf 918820090991149084) (lf 15906218125) (lf 15906218125)) (node (lf 1794139) (lf 9298140915524447191126) (lf 1794139) (lf 1794139)) (node (lf 16980598971) (lf 738667309400621068) (lf 16980598971) (lf 16980598971))) (node (node (lf 12282175639) (lf 117658683621428) (lf 12282175639) (lf 12282175639)) (node (lf 135802102669491) (lf 131948911951912) (lf 135802102669491) (lf 135802102669491)) (node (lf 1990819) (lf 120956211945492) (lf 1990819) (lf 1990819)) (node (lf 17249050873) (lf 7748380189865518874644) (lf 17249050873) (lf 17249050873))) (node (node (lf 121506840682637) (lf 702640711002193936) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564859) (lf 9298167914032467279916) (lf 1564859) (lf 1564859)) (node (lf 139104127639725) (lf 111063492919370) (lf 139104127639725) (lf 139104127639725)) (node (lf 3244331) (lf 9002776810074652622884) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9597722763) (lf 3162467) (lf 1062970469747884074) (lf 9597722763)) (node (lf 22542605918217) (lf 83567179104280) (lf 22542605918217) (lf 22542605918217)) (node (lf 1728595) (lf 8855419042361449857082) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 1098969576328445960) (lf 8121147447) (lf 8121147447))) (node (node (lf 1319057) (lf 1080953530968047640) (lf 129749620686918) (lf 1319057)) (node (lf 8781505959233624260750) (lf 85766202359836) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9224371956382669815962) (lf 111057050353672) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599029) (lf 9002776796880513089548) (lf 16980599029) (lf 16980599029))) (node (node (lf 84626873552489231146975240) (lf 112161125400640) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 35737953558569) (lf 119852807749672) (lf 35737953558569) (lf 35737953558569)) (node (lf 7047274567) (lf 90166329540644) (lf 7047274567) (lf 7047274567)) (node (lf 3318163) (lf 801722104512135188) (lf 3318163) (lf 3318163))) (node (node (lf 1319067) (lf 774698304234946576) (lf 1319067) (lf 1319067)) (node (lf 12027736550504854511682) (lf 8265069182209072152622) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175194343) (lf 14764728408) (lf 16175194343) (lf 16175194343)) (node (lf 3473719) (lf 9002839860469435924516) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1335429) (lf 3293511) (lf 1098968476817227812) (lf 1335429)) (node (lf 4362346521) (lf 1008885487811166224) (lf 4362346521) (lf 4362346521)) (node (lf 59928551710733) (lf 131948912050228) (lf 59928551710733) (lf 59928551710733)) (node (lf 17248952557) (lf 1099008059235991647) (lf 17248952557) (lf 17248952557))) (node (node (lf 81000834017446539126980612) (lf 3277173) (lf 97863514914866) (lf 81000834017446539126980612)) (node (lf 102816082665643) (lf 1116976278525181976) (lf 102816082665643) (lf 102816082665643)) (node (lf 1531287650886631444) (lf 1008926169741606976) (lf 1531287650886631444) (lf 1531287650886631444)) (node (lf 70926621024345) (lf 945866977925742600) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 1677893651) (lf 123156241842216) (lf 1099008059235991640) (lf 1677893651)) (node (lf 133603213631667) (lf 7600977378459460927516) (lf 133603213631667) (lf 133603213631667)) (node (lf 778319) (lf 105012756414476) (lf 778319) (lf 778319)) (node (lf 909375) (lf 945832894541742092) (lf 909375) (lf 909375))) (node (node (lf 6107127827) (lf 1008918473160097859) (lf 6107127827) (lf 6107127827)) (node (lf 136351858475160) (lf 1008926169741606952) (lf 136351858475160) (lf 136351858475160)) (node (lf 8255283307) (lf 93464864423978) (lf 8255283307) (lf 8255283307)) (node (lf 3277079) (lf 120956211888148) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1155205) (lf 3539279) (lf 9002839861568947552294) (lf 1155205)) (node (lf 1368227) (lf 6715317487938654404632) (lf 1368227) (lf 1368227)) (node (lf 15906611405) (lf 1008926169741606964) (lf 15906611405) (lf 15906611405)) (node (lf 16577880243) (lf 801722100888010760) (lf 16577880243) (lf 16577880243))) (node (node (lf 7527046286980775231620) (lf 3506557) (lf 945857082723811384) (lf 7527046286980775231620)) (node (lf 11611234469) (lf 9298122867041077215256) (lf 11611234469) (lf 11611234469)) (node (lf 135254830145686) (lf 9150593979034708475980) (lf 135254830145686) (lf 135254830145686)) (node (lf 140754200461496) (lf 134148204068872) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 85771907383428) (lf 1008901984982138926) (lf 85771907383428) (lf 85771907383428)) (node (lf 11363446580124630417428) (lf 1116987273641295912) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 942183) (lf 801722101760671764) (lf 942183) (lf 942183)) (node (lf 9445859000902036996286) (lf 738671707447132180) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1279039888305635340) (lf 684626312492679184) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 16980074669) (lf 981879282807078956) (lf 16980074669) (lf 16980074669)) (node (lf 68727060930667) (lf 1098983324787834936) (lf 68727060930667) (lf 68727060930667)) (node (lf 3178789) (lf 747687704002871332) (lf 3178789) (lf 3178789)))) (node (node (node (lf 79790579942186610048679940) (lf 3391835) (lf 801734199140040746) (lf 79790579942186610048679940)) (node (lf 56628003282983) (lf 1080947480969150488) (lf 56628003282983) (lf 56628003282983)) (node (lf 1974479) (lf 8265069186607118663734) (lf 1974479) (lf 1974479)) (node (lf 139104933028083) (lf 120957285203976) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9346855575561) (lf 927831143100301328) (lf 120959835652166) (lf 9346855575561)) (node (lf 15906218125) (lf 1080949679992406044) (lf 15906218125) (lf 15906218125)) (node (lf 12765696389844702937114) (lf 9298239994716249522262) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 16846250171) (lf 738667311682322444) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282159239) (lf 131952334995508) (lf 12282159239) (lf 12282159239)) (node (lf 135801968418983) (lf 1008906378532012072) (lf 135801968418983) (lf 135801968418983)) (node (lf 7852597349) (lf 1062930883168428052) (lf 7852597349) (lf 7852597349)) (node (lf 17249018081) (lf 8707610881700160389140) (lf 17249018081) (lf 17249018081))) (node (node (lf 14832345237) (lf 9150287701274697891856) (lf 14832345237) (lf 14832345237)) (node (lf 1441222253865320504) (lf 95661807009838) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 9298240007368015970476) (lf 122610312101962) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3457325) (lf 7748434241857140441124) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11476787339) (lf 3342691) (lf 828760194950823986) (lf 11476787339)) (node (lf 57727112241161) (lf 1080947480969248792) (lf 57727112241161) (lf 57727112241161)) (node (lf 7718264915) (lf 981896874993221696) (lf 7718264915) (lf 7718264915)) (node (lf 7986667575) (lf 828760191729549320) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570207763) (lf 819744752848519196) (lf 120959835766858) (lf 5570207763)) (node (lf 16174653585) (lf 1008892084880834588) (lf 16174653585) (lf 16174653585)) (node (lf 139103053766861) (lf 6376062984) (lf 139103053766861) (lf 139103053766861)) (node (lf 17249050869) (lf 990889783952031756) (lf 17249050869) (lf 17249050869))) (node (node (lf 84628054252200188107210760) (lf 113254932701248) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 66524279136297) (lf 138546787123240) (lf 66524279136297) (lf 66524279136297)) (node (lf 6912794663) (lf 1062939679261450276) (lf 6912794663) (lf 6912794663)) (node (lf 3211529) (lf 828743701202665492) (lf 3211529) (lf 3211529))) (node (node (lf 1826977) (lf 819734300642934800) (lf 1826977) (lf 1826977)) (node (lf 1663051) (lf 918834384642424884) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 14966128728) (lf 16040943791) (lf 16040943791)) (node (lf 3359035) (lf 120957285482532) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335435) (lf 3244363) (lf 1062939679261524004) (lf 1335435)) (node (lf 6510092321) (lf 8265060158517142978576) (lf 6510092321) (lf 6510092321)) (node (lf 182526178598924) (lf 963882476215304244) (lf 182526178598924) (lf 182526178598924)) (node (lf 7986913395) (lf 765688905285599240) (lf 7986913395) (lf 7986913395))) (node (node (lf 86321394720907) (lf 3424633) (lf 1062970470284754994) (lf 86321394720907)) (node (lf 129204361715851) (lf 8043699234030272217112) (lf 129204361715851) (lf 129204361715851)) (node (lf 48934106587207) (lf 1080987063388209216) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445950943288) (lf 1098989367538040840) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 29139004497941) (lf 819749701120606252) (lf 1099008059235991656) (lf 29139004497941)) (node (lf 1089973376418857106) (lf 9150503880653881835548) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1827023) (lf 122610311593996) (lf 1827023) (lf 1827023)) (node (lf 2105583) (lf 1062926485121859596) (lf 2105583) (lf 2105583))) (node (node (lf 12550643867) (lf 1117005968225271886) (lf 12550643867) (lf 12550643867)) (node (lf 11584834533905444192282) (lf 1135030259721961512) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 7181262891) (lf 1098971775352168490) (lf 7181262891) (lf 7181262891)) (node (lf 3473689) (lf 120956212019220) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1105927) (lf 3424597) (lf 7748542329347709157414) (lf 1105927)) (node (lf 29140078370853) (lf 7895909108658213191704) (lf 29140078370853) (lf 29140078370853)) (node (lf 15906480269) (lf 1117015860944044084) (lf 15906480269) (lf 15906480269)) (node (lf 2007157) (lf 120956211331080) (lf 2007157) (lf 2007157))) (node (node (lf 1140973575) (lf 3441023) (lf 9002956965054864048184) (lf 1140973575)) (node (lf 11611234469) (lf 9298167903037351002136) (lf 11611234469) (lf 11611234469)) (node (lf 66526963769431) (lf 9298276018015710412876) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389615707) (lf 6789068428839538032652) (lf 8389615707) (lf 8389615707))) (node (node (lf 1677910023) (lf 100066497314868) (lf 1677910023) (lf 1677910023)) (node (lf 11363716797751741415444) (lf 100059182432296) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1925349) (lf 122605479182356) (lf 1925349) (lf 1925349)) (node (lf 8658067553) (lf 990882087907393556) (lf 8658067553) (lf 8658067553))) (node (node (lf 10537361557) (lf 8043465042451602014224) (lf 10537361557) (lf 10537361557)) (node (lf 16912957612) (lf 1135001672419377196) (lf 16912957612) (lf 16912957612)) (node (lf 68727060930637) (lf 6376063046) (lf 68727060930637) (lf 68727060930637)) (node (lf 3309861) (lf 9002758795676143108132) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9740061028098951421956) (lf 3318163) (lf 8707691958588081111082) (lf 9740061028098951421956)) (node (lf 100617059360903) (lf 774702703086764056) (lf 100617059360903) (lf 100617059360903)) (node (lf 1974477) (lf 981886979388473402) (lf 1974477) (lf 1974477)) (node (lf 138555110105330) (lf 765703198936973320) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 1224996691971784716) (lf 1116982327450206224) (lf 115455700910150) (lf 1224996691971784716)) (node (lf 11142328850567594819598) (lf 774704902110019612) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 138003542139083) (lf 9298276037806919712880) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727732084845) (lf 6567788564747913576460) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1253401) (lf 918834390481076278) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925142) (lf 102258876825640) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7852564517) (lf 1004400584444756004) (lf 7852564517) (lf 7852564517)) (node (lf 3187075) (lf 765693307493105684) (lf 3187075) (lf 3187075))) (node (node (lf 270359) (lf 79169132494864) (lf 270359) (lf 270359)) (node (lf 614467) (lf 963865983540789294) (lf 614467) (lf 614467)) (node (lf 7584211051) (lf 1098989367538212938) (lf 7584211051) (lf 7584211051)) (node (lf 3506479) (lf 8707664933691781955620) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13624500363) (lf 3342697) (lf 97862441025586) (lf 13624500363)) (node (lf 57728185999369) (lf 7527091320773662916632) (lf 57728185999369) (lf 57728185999369)) (node (lf 102158438020456222074355730) (lf 1135019264605519936) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130743) (lf 120958224842760) (lf 16712130743) (lf 16712130743))) (node (node (lf 82814444134824463330082835) (lf 85766403784732) (lf 1098999268914397258) (lf 82814444134824463330082835)) (node (lf 131953073684624) (lf 819740898383806492) (lf 131953073684624) (lf 131953073684624)) (node (lf 123709890863261) (lf 6980100104) (lf 123709890863261) (lf 123709890863261)) (node (lf 16980549853) (lf 7748461250260765179916) (lf 16980549853) (lf 16980549853))) (node (node (lf 828750302635278484) (lf 123151745310784) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 66524816023605) (lf 1008918473160097832) (lf 66524816023605) (lf 66524816023605)) (node (lf 62129454243881) (lf 860285396503117862) (lf 62129454243881) (lf 62129454243881)) (node (lf 3178765) (lf 9002839851673342902292) (lf 3178765) (lf 3178765))) (node (node (lf 1826971) (lf 963849490866274320) (lf 1826971) (lf 1826971)) (node (lf 99740291233317385855918146) (lf 102258876825652) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 8855513644349823500462) (lf 134153237332056) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3350935) (lf 909817290588504100) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p31926 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x59c75f4c399e0205947604bfb988630e48ec8c46950b1f343bf4a79950a29e48f88bf507162fea8f8c37106f2306253cca8514f229b41b98a6ea3df1c9438d86b4a3db1cf437251eb82a212d28f4c1ef03f206028f3c1ef03f2061a127c56b007a093a3cac85f0f29093601a824ca3cb08ec0a6810904d2151c18e51e38dfe197a8f0c03d04a1477e09281b48e571cac393872504c20d8c10082eea3bb131429351db8bca0f3406082dca3b31cf435f85bf0dce182c8ebc8af1162222a1edc73f078e087c1ed51d58e820f62893c5110e9214a2053c0ad014e028489380470045474e2ae859b046201948ce82910f9a1eda8e8c0b90e9e1cda8e7c2ef00f2034420751cd80da0a423f1c8a90fc5472e8e585c10b8632e28e5cbc10b7e2f3a0c4c2350072093a0c2c18503e206228e4c11109150d1e1e58346a2430f1c89051c780ea10328e2c1a1033a10328e1c801238322f43ec51bf8a2214a40d991bd90c646ee45887a4a37305440c351b78c1a46d68b3882c81731b2c3648550816b02d400980b884cf08dc13351b380ea103a8d8c5ad081e102c00f86d10aa146be0f380dea35b064c26b51ab8bca18328d1c5e504aa0b7a8d0c0750821467e288821f224214a48cdc80910d321ac43451978d8e06641d0518b879e1b5c8b8c5ed0e6d45be28d83cf0db21cda85bc63d02220c72858c62d0aa219ec33048ab8a76468c2e54883870e0dd4625481b8ab209223e1c577008a0fd23bbd12d0ecf016c3afc7b9048f22ac3bb40b7a186158c86280b70ac643147458767206601042b8856b1fce09f411690b70a8614fc15582af2316416c12382a50f6e0b643af87c304b502de7458767206601042b8856b1fce09f41168567216e02dc85890c70aa6150c2a0912d0f6e1d7c3e1886f04ba46841a08625233e465a3b3ce8b0ad63f9c13e90b7016e42c42a98563218a16648b7912d0f761d9c44191711036172c20b91aa903745c4745856b1fce09f485b85530ac643148b7912d0f761d9c3c087b70ebe206c05b90b1233646ae1658f00a337430436e859907be019c8cd51719d1615ac7f3827d216e154c2b190c522de44b43dd876711061e043db875f103602dc858859907be45c482d806d23561b7486091ad1e02466e20b84050136133c0d6919aa35b00dc21e81d90a1e119c05c51ab8b32172c20a841721823c048d3c0ed233300dc8d3519381da02ca8b8ce8b0ad63f9c13e90b70aa6158c862916f225a1eec3b388830f021edc3af881b016e42c42cc83df0a8614fc8b88f0100ce105c04d84050b9643041f181ad099e1b74286516f8a8614fc15582af231645bc82d46b78d9e1cda359c6b70e3a1aca85bc02b233102de05b83dd2155203e3a88702816f42dc7458567218e154c29f856b0ac63f9c862827d0842103c8c98f01006e203c116912d04920aac19a80b703a63dda8c9c27d056644b4407c7b70ebe203c8c951a9a32a1eea3ccc847117a1e628c7c27d225942de74580751e02009c03f905b231e08c400e8567218e154c2b585631fce431413e859b225a1edc3af886f218246a485b83e10c4614ec2b790aaa35315048c651a783b202e28d2c53b23472204454886ea3430f7c2cc853aa33f188c31290b7022241d28cec22d005e0acc125519b886214320dec0af037a072410451959132220a123c22f0ace431c2a985430a7e15ac2b18fe7218a09c4123824905560abc195919520b546662b58fe6a32f0c7483a5195854e0e9c83a5193888642ac2b7804307e54646344815b06bd463e15882ad218a15947f3518d89b212228c5c2af0566416c0398f00a31310f41f451878c761b6418f51858abe0cd412551838d12056c25a5181842607b429387ad117a21823c9c7bd110e1e4a8bfc81b11521dfa8bec1430cda05dc352917b8f4221ac45241398d9a13aa099c139002a04ca8bcc073015d45de8ba817d025d45d68b6820902f604ba8b9c5b100fe103a8b8c07322df0b84152516d82060404104515fa2be1f0a8b5c51f0bfa113a893c1bd039202841048101046e02c401181bd0392449a3e4c45115a11dce3b987c8902f217c40b51698e32183445d9167917a22228b2c8a91035458e3af880ea2c3203c8afc8a910f1209e44888268f9b22a43e6515b803a04da43dc81110391f962cd915a800b0014001859b0521001e0a882088003001c000856f07e51d8e3b1887a8ed71dac3f248118ec620428aec43507d1456e44085caa2b31dbc3e951578b96455640d88a91101454e11a824ea2a31cf4306514f886a45362b383e8a29708d41264821820a04da3b7c76f1041452645487c28f9f22643e74251846a09428a3c5710b1d45160838136a287086428880550a524506071878b90ce176e448878a8baf176c29f85d682a7055c0a98022a27f05340a58022a27b1b340d084eaa277030407051398b8a024420e5137878e0f6a332c1050639197e33285410cbd44d689a837f06ce0dec5ad5135a26a314c1b48b74a26b0db41c18b52950b2a1489a838506da29f289aca8518a60dac54b4a8586fe0d9c1be8a84956b131c26284b9156944ce5528cb7098232c2898c221029e061a897c19d03421042896c22d048d44ae34d816d154944a6023912780920822892d123224a009c0158ebaa24b448c719802f1c31448e014802d0062386a890c21f07b1) (ReplayFast.packedGroup 6 0x100a617c455185e037a44ac80b112949c68dd879aa4df498c295526d8f422022935c1930d7e49a623884d4a4cf178c30652658806498e4348892a4c320b43c3525f8bd60b7a168c2d10499497607091cd0c191e9e2ed87a6a4b71afc26a52598402061a92bc6e724ab21dc4315253a49649463c580e0a49f21dc37351d5988e475457d4c2f818630ba5fdc22517f548e689b880910d2100a914c7d50f6148563b687aca40f1f5c15a4bfb8a62115422e846509ea2fea8f2c1e901c146be8d781b6a283450492551dd83da21ca8eac45508ba11942338c2f184e310c50280c30bc6023c2df873d041e474e06f860b239b1e3c44a51bf8d7e216a8d6c0c301c1467e39f852aa30b221c3054bfb985e309c62185e317f546063fe886ca2fb044431e831ea2e3004489dc01b026d230e372855b0dcd230611b9214814f00cc05341bd806606f245fc231240d22f62889180868708bc1a148bb842646fa458c4c322f922be11b923889a7144c26948a98e8a4772450c3c7233d22662899228912f1b2c8b84773879a1dca448c14f23c9223e1e391d490d70acc8e9485f8b3e473242dc5132359206e0189184901b08b440d42dd879a0b72149c23105250a561188294852308c4148440787be101a294c21b2275100e288852887df0f741f743f587ba0fd21a4c3cb06910976117825c84b308bc12c425b845e096a16fc3cd05bd0b6e1e682da868b0f7c201431387960d12124c22d04910a3e118828e849708b4125423384660c4a1ecc3c707b10f5e1e383d687ab0f1c1ea43f187ba0fc21f9c3dd07e511fe1f0847e89af144c26b44478a2e111a268c51309a11e4640687909017203440547fd901a1ff23f9c80d0fe51f8640687e08f1f20343c741ed90d607b2421c86b10851ea643587a8905321ac414483590d620d23ffc86b10b51e36435878c8f4321ac3d0400f8ffe003a3e0c7ff0f811e163ff87848efb1ffc3be476d90be1db23c1c85f0f05221e448888e9067224441947d791221f5a41fc8a1107d1f9e45087e69097228442540ff916203fa43bc8b1115d215e4588856907b22c441e482591622092437c8bd10dd1dc645e877090ab22f442a4847917a211a416c8bd10591fde45e87f68fd322f43f44149910e052243ac887112d214e44388528feb221c3fa481f9132207a3c0c8990f011ece45487b28ebb22a43ae4839915220e238cc8c30e3121ce460871890e322fc38c486f91761c6229dc8730a751ed6438853a8f6721bc29d47b190ee14ea3d6c8750a7507b63d981ec8f2f1ec40f647918f6a07b23b8c7ad03d905263cb814881ff1e4407f400f8ee2003a3b6c76d001d1da63b4800e8ecb1d9400747618ec2003a3aec75d001d1e9610985110a52218c45887a5032206d445786c10dca218445e87f7065a0e82926c03b07d10e961e483a4873f0f241cf43a187920e821d1c3c90745135628984d4894f145425344ab8a2a12aa257c515095d12a628a84a8895b145425644458a2e1112224c517089110061ef8400880b0f7c20243ff87be0ffa291c5110a4514962888524a47708e491d52358a3648d2293c21f0a4d04e628d8138a413146490451eb8a3a47aa908c2392421093611a824ca497087489351218e9a44828e4c63d239146762ae919ca30f08ec8c351978792465a3e1c3dd0f8544f627d913ca49300e48a542ef87a60bba227c51f089d0a8611c82a0854b08e415242a384720a8a332c23b0cc90d761e8835c86c30f441b0436387a20d8a1d9c3cf076509a611b826884cb08dc132426b846e09aa153c239054d0c6611d8318863b08ec18e4263846e098a25bc51d096d12d628e84b486b70f441ad435f87a20d7a190c23b06410c6e11d831a863f08ec18f42a984720aa2258c51d096112ce28e84b28a63146429844ef8a3613ba275c51b09d513a628d84e889db146c2765233872248ca16ac56505a947d611c91f4831315a40c4424f846a093a8c1c51d230542de11d90b6a3230f448c8524780764532922c8b1115e1b92921c1d702654906432879d91421e7291fc2f908d20bea3d7c7af03d91f2e45087ca909b21ac42647ed91421fb291ec047041148ee1718077054948e602380cd04cd48de1148186a46b06a409c40cd819a0324011523387a219fc0a7835e8a4f14443a68526a4630844917c191036948b63a284c5243a48ae109886d036a1eae40687aaa427087c909522983321b1c23884d4a44f131425d8c8e8a5714442955225898a12ec5c74ab18992131425d8ab08bdb17bc2f68550a4470f440a7835aa44314443a291dd0d3a487e432889f9142227a90ec5110426149a90dc56b23c1486638e87250e05485e31e8111090d48563a8917123fe1542909c5110e9a149c8cd913689a7064c23884d2a42316c42a842d5806a0b54128520f80660aec8bc520d957a2e7402a8a2ca417146411487530a61462601b9188a41308a429852078b36019429d829110ee1f563ff87d4a40b00f41f45203820e1222900c51b0a3a120a8ffc57b0af21cda188c233062147f60838486a3f73a8c2478ea8a2e31d448b851f98ade010c2c7805d23ef21f43bdc85f0ef5459e11381868fb3459c3ec477381820b7a1a1c5750c4e0d0c29d825d0ee621da8fac5b100fe0a9a8f9c73b0c9a1b922fdc5fb0bee15428f8c23100ca0a4a61ccc3902da)) (q (ReplayFast.packedGroup 6 0x1c8c39886b4831306241b7837514dd06265248371168505fe8a9820303ea4f0c0c48d3119ce4eec0bf8d80a777080c0fa83d127754f0e9de93bea7831c8c39886ae82ff05fc0b28a4906de29ba9dfd15307a228141ca8d8106e60ddc5a153bd8e461cc43565153a2a635fc9de8d5d06520cac6988d93277e1bfc6c353bf879e0f040eb8d86a77b454c6bf872307a21cc49de8d93064e36043568394a77b454c6bf820303ea0f440c48d31064a36049ddc1810725454e1e783d122a54ee613e8d8aa2a70c6c18c93510a8218cc00a8d3122a6364c19a8d5ca76f179430553b587921b0443753b38e964ad610d92b4a763202c38c46378c7618da9d7c6c10dcd4eb6047820f036d4eae11481510a621c7425b52fd818a4bf29d4c15103014d5610e80c326aa14aa9d3c02b04f2157c19893a580ba1d7c12453a384324e860b9879d10ca14aa9cfc1ab0db213aa9a5c73f26954e763ab86b0a7371d5c9cb528ba5160f629ccc1910d820e829cbc2250a614e5610e931aa727087429553918cee051c1a447f98fda1fe29c7c43b0bad4e363e087b0a717495437553898bc6182a9c3d38723962f2a940d2810a554e1e8e58cdd0b8a32d29c2d385219e1a5488f53858d221a6c86952678b0e499a969c21925a54e0e10c8176a70319b4350537f821e042c1044bd38b8616fc5e94a6994d216fc5324ac38b862b0a9bec7450432132c9694c6f8d821afc637537b8d7e47b29bcc2170e820df41ec52df8e821afc96f5377879e067c1045347828e4d1a9bac03b02694a1610f9284a6e71b1c95452d789ee4b5a505c36714154dc63198660a6df064c8ef51858b7e1cf410992e7230a310a977c20f0e7a023c977530f90de4c3a8d7c20f0f1a1ea48d7536b811e4daa982c20f0e924c129b6c0c326d7083c9b4d2e726cf1e2c06f47978f2e037a0b0c21d0a2203843c385db0ee2219c0b0852aa6af4d5c0d28318a6cb010412e5357a16e4d5c18d53638b5e0a9a9b0c11f041a06d29afc21325cd4d7635f86e6a6b71e843f85359863e461c31e84eaa6af18ec2755355888e20ce4198866a6a70c1c8cb5351820a0c629a7c15b096d4d368f6925524954d2e2959349a4aa1b923f9c3470fe61c62621c73f18854d1e33b834698e31b0435f8c70a68b4aac0db47fb8f521fea956c1910d824ab40db518590ce1c3c8c25343806602ba9a0c151096d4cf61d1933d09ad4cfe182835ea67b1ffc3fd533b8326135299cc7630f694bce22484470ade4bcc2025337832a0e8299ac29300824af63b687d28233046495e5333a4aa14aa998c79d100a0f6294cc6cd25314cbe0a78182a65b14fc2a58660a65715a48f052ed8bc6030c9768446a653215c43153278ffe135a992c215264701540705321a26e4c7e0db931d8f52202298dc0c301bd4c663008300a5df16fc97753178336067401153158c6247f2989c20906aa0bba3cbc5db0f2d4c468da8446905f215c417530d80aa050c986530f9112182a986c17725a20382985c52b248205e2984c5670cc14be62f280c110c2219c8e085db110e476c97c80dea60f026c3c2c5cb0f0a2212982d2e524954c0e4168446a6031a0439b52ff87f24bf62f584468c6f18dc39b52fb8bd60b7297cc2b10c154bde2c792f58ec61ee2979c76f0f594bc63ae87b704954bbe06085e523a54bb693080dea5d7030406f52e98e5a0bba973c73f08054b9643388870bb621848e080c10bca46ac3b9827701c14b8e0c886c10745001e28e8006a5c31d0496fd1370dce4b7643b8802a5b7086c04892b4a5b304b40958022a5af1b3496ac1a1253149be937860aa5a714ac9208176a5671d2c95952d18f3a1e22967c1e725694b363c5852aa59747043c352c98d8e0fe426b52c7853216ca962c0c508914b0e1089238a5831b6427752bf84a60d2295ec18d03694a0e109808d24964a0c43381e70bb6037a33ac6c103220f2439f82130a22218443187f7237621dc1d183a1036a06dc37386e5118601942cd862501ea023c2e488810f9a1f8c3d98291062219d42f4886ea577053c1af527b8bc649ea95cc0c125694ade01980b0a56b44dc94580dea5674a24958c8950c154abe42a87a2a55b1b9c955c7ab11713ba60cc86c7074530be77482b320d528165028c2e8f4f06dc3d380dea553066426b527da4fa0602953c1f304020602952c14f06c14a8e3d487f09887495c2014a0588ca28125fdc14302ed2bee3a09136940b310c5fd8a0515f61d6c950c3bb060528162308a04987f15948f04c19834213b257dcc43187e2bec10992391831311e2f18446988711745024c278d7e135a502cc2f184e2fec39c8c430ea6311c60c85bf08ce281410d91371006201c43b8887251d4a7e38786e6a53b0b342eb529b8186178c070827d0c194a6620484eca52f157494ac2b3233a4a4e8d485caa507084c9414bfb97f61174617529183561b64276460f824206d2304c60f0e121822944c21123a92fee5fd8c2fa51230fa5fdcc2718862fec6178afb0776119c1814c2f88ce2814107808f185e176c4038c1923ab1d2c89b4bfb97f64752947c6e70e1e182a946c0c3226e0384945c78d10114a2660c9287843e48e2942c74d226d4a0e9259281a37a06da91cc74d247149fe0c2927d829e0e5293dc0c3088d49e62ed80e0a4ef221c3065275832206da939c1b7237a) (ReplayFast.packedGroup 6 0x34fc1288d070a32147c21a8d4d08da1a4430085889a87159ca494d358b32166c6a1946d1a69524e1288d0722bb00dc8ae54919c0e350a8e4c0ed08d9351e28e851b0c4618946a391c91a75519e21c8506a28308748a053cf846215549e7545da8ba519aa47c31d07654cc61be933102e5519ea338251049a341aa33c251058e341a128d46704a15236205853f2499522e082812ea913510c6b58d7b091a35c212dc571008209dc12d54878ad637aa8c7c559231d44ce2ac912c84a344cc12885190a3651f60eb947ca90b087ca41c74d287f0f648cd8526a26709446a18431290244cc20b943f1ab144ce10281f7030244caa40c5190a361bfc28251339a9a355439085190a3a1cbc6ad86ad0d2244caa3fc6ff0cc551f6218850684a309446a84d3f8ade34faa3dc0c3043a4b34070425184a2510c6f38e0f091a37c2a3cc56f1b8909461288d5085871bf416142519aaa491c20a843304a2375aa3bc4c30b1d094603383df288237c46f38e0b19fa37142aa8599008615bc24f83f51026204440f84051bce11dc3da822d046235d41288d9aa38f1564017824a9c2b041418f4251856e0942703c51b0a3e471a6aace071aaa37de28c851b0dfe10c4282443f806e158c21f4deb88620fa26aace151bd635542498df68ecb1d94a39c81f283d37ae70a944328e637aaa3ad21f0d4922c61c688b0887b146428d843d03b2141aa39c48d1bed51c62b1924ca8df147428d851f081a102c00e854b0915471e21291c6a8db146c28f807f0b62104aa35c10528d318cc18f5465884e5192a33c42128cb146c28f840d0816004ca31c53f07d1518616581daa8bf0e9c1df545d858a4922a2dc51d0a364722a2cc6330cc54bee06292fa84a300e412854578a32146c0eb86ff0a115156109944d08051e0607b862324291de63c08778a8a71d2c2f1821b28a349dc1ec544f8e92492ca26d2630c19512e3c08764a8931d2c1eb5277a4ee201aa23d2dd0dc9017e9dc805ea88b130c61954438a3a146c61f54418c62480261fc10709090b4e1698c3ea87f146428d87010a094c8639f86ea8a031d4c2809396a59f023c107873d259e4c82a1ec32d232d22a6288864b115250ee90f86a0a8731d5435a46b78ea21ada73ac2ad1ce950b6a16832b065a38caa16ce37066a392a2d3c03b285a391401d848d1c790b0e2d382c30bb150de2d385d4a86b1194287542d892250b2a19c2a50a8a099aa18c5b1082150be97a912ca85b123c75740fb80ce105c04b406387c203ec031875ca85714140d0850ea85314142879427834213baa0fc0670b32507aa12c56f2847010c1f943458b320d128f8c59b056247c29b2c57126c950862b7858ea83f105c1a2541d86960c72a0dc019081d50660338599082e455c1a2541789b2480aa0ac01d0165504e2af862504920c443f187b6a8232bec3b88800a81f07649fdc3cf27f550361089320a81703b405a54098ac2198aa03c16700b9501640588a69b0710b46c154038e8e1a84453880b07b150063a383d8a7fb00cc9fe53ff8a7e4f5a9fec1d322894fee16583bca7f3452412d45c98b3617229fbc01901654fd600a801d01614fce1e783d126a14fc62df91d2a7df0acc89651a9a35217229f6d16307e54fae0338344a7d315bc2c6417f82fe117c1e9846106014f9e3188486a7cb05b49d353e3902e1eb29f0c77b27b14f7e0a1938127bb45ec0b953db8b4a46ca0c4c189167d4f66021805ca74b00c40b2827927494f5e2a5865c974f057c5d353bf87a24efa9eac04302ca01729e9c13727a30eec3314d9187a603b416582f8855316c403f82a882ff05fc1e883d31b2214f41325339a672163a9e7c59b0f654f361e88a78a79700541f453c984d600441f44d919b2205fa9ddc55925ee20329dcc75f22594c662ab869123f1468628b80c503d9364e24f83ee9b230f441e983e90022098a6c5c0190161361e98e81b49b0b15bc1f74d8389b246826c0c06d0b3e10126bfc067013535f61ee856f0f6521d62b391888f431fc43d081728cab1ef443a8654887f10fc1f44d5d8c62196a3f0c03707d11c6667380968ad31f8438c42518ad20942150c3cf07a60a82698c6330635342e032809a99cf1e043dd4bf3879e0b341df4bd58d222812150c07305412e9e34683968e4715bc358c04307e90a8e21c80b48513041c09a417f879e0f440bf8d7f063642dc9a886331b0634c42488d9282ff093c6ae817f0e460f4439882891b260cac5fa8b3f054636041c486b114090a8e1e893bf0513093c6ae8d8507a20f4c14483231b020e4c1ca815f0d1a339c6c5802b27720a8c89682ab247d0a8e1e993188513361c1e883d302fe2f541e78bf3049e35745d382891afa0a8c15085a700e636441598d0a9b0f0f440bf83d317aa0f3c5f9824f1aba3614391873105560b2c16682b91a1636446be802f233a0a3414587bf0f761e0c8ca93c9082a361c92386ff0cbe4eec35a53c9879e172c04d86dd035a0f029e3c2c523c14efe9de83949b0b36146c9855f277d36161278d5d0aba36146c88d31278b10cc9234d8599ce05fc6c28115040607d41e881670302292c1218a6ca77f093c6ae417f99ce05fc6c55153886249320bfc17f1aba00ac1e893c50726057c9df868d22a60f4c2ac827d101a4c663df87b90ef61d8c02f859301aa4c629e2d3bf2787))) (q (q (ReplayFast.packedGroup 6 0x547e39d864b0dd554760908178aa37068427c84ecaa3313ec60c544ba896026a44ec89d0d414f769ee86a0aa2f1d14295551590ca20fc24b5513803a006c069533382b60d8a990d3332641073e3a2864d039d54460a384aaaa1f04840918af8aa1b048432593deaa1711742eb55098e3e1cb435654998242048c56e522ba456100aa4bc219042a279a7eed49729323f74810550780861c8c6a1805aa9af06e4a6b55058dc61c343504fdd865a0cd47ee5503a69e0e62a80c155091153fe0a083468ec3091c3b0489d90ee2272a7ec7490a5553ee3a48522a933525c7a04fd3a9323f4aa7cc56f2775017e015805ea2f745ec0bb46df8dbe21baa7bceb51d3a105c71646218c421ecaa7ac02b231e010c3b3436182b60d829fcd3f90f6d00162cd80050b9551dea3b87c2800b220444287cd0f82001489640db8f16036a7a4cf4906563d62a79cf990652425aa69c10d29a553c6108888ea85b215c40141dd823e05ba0dcc23d285a39141948e8282f306e40ee81ba82eb05e40ef8174a45b049491654ef83ca06d2a76c46f092d1e9639f87a4a9d728241b689f8a9d30ddc62854e796e60dcc5ac54e5871a2a52a71c04904d13fee1968f309fa73fec79b832d1fa5538652b84c71735537e2e08c7ea9ab13dc3814cdba9aa2b042638cdaa9bb2a5c2638ca0a9b706ac1d954c180925302a6cc5c10b862e128afc57104b6457c2c654d7a85a3972a6ac4c9098a2aeaa69c3a9063d534610c84cb0cde05043a2852b10ca533e3ce87ed113e0d1c0b9832d0d4153362658bcaa9971d1410c84cb0a5553261be8b2ca98f3cbca62c32d1f590276019809ca9871f1c40b87c2a9830d4413454bf882e111aa5ec7ed272152ee1d682a6a907085ca414baf975e16fc5d554b98d861012a41c4cb290551d600e840e815f1a4c88b409d83a604bc00e80ae813351d42954003813a000c04c54b7a43e14aaa5ac89f111952ce03980b2a9632cd45c085c51745226e44d86a0a8270064152432180360c82053c237014d015e0158056a40b1d0490253df89864f7a985c219261522fe15888bea387086c8e153a58656504a454c73b11514ae619793a4a39f086c95c4ab587a6473a558cab1156951e610e94789b9b15646e653ef805e4fba679c03119e552be16283028d6f0f3c35b51a1879a468297fc0c525fd4b260cc92c8a5d7086c9755239843a48e28d1c3cd2345529e15894a6a31f00ac8c7536584ee4d9257dc21115f54a6627b9298a95b08a48dc52d589f24b5242fc23110bd206e116881aa27b0454a2e4d8f8a3644f221ec43d1b1d52ae1df94a9878a067c1d954a780ca166c14854a589b21042a51d16d026d4d3e344934e9153131445443478cde0d1aa50c403106611229c5c7490b7e073e9c5935e81d710e400e801501d6073c058549f834213aaa4ec32f06663972a4dc1f903e2076a8e1c3d523861dcaa4cd49906560ca47c554999eca0cd48415497a92e429419a8f6ea92f0cac1948fa680af09bc9dc8056a47b47fc134814d2479525631b831ea927084410d8217135937de25f8df6a923087c10b8abca90f048c5224cd399a604940908a6e99a728e40918aee956b2ad455e8ab5097a334aa40c5b100fe140c27d84108beb17d42a8547981824d9c92548a18e9a2282a32c5c10e7a182aa27c0c30bc611229e5c07d09c21042993c073054d4b7e38f87270e05483e3a786aca40b1afc9ae92df116e077499352018bc6513a8c4c4b911324ca4292514f842606d26fbc745270137ae2428de18a824f2a6afc56b240933b63128310947f0cd41968d5e9087210c6fb8df0908751044218df71bcd210e6768d0d2392127c51f8843022a09442188d1e947f081428e81f703fe52049238d0703b637ac6f0818119fa059c51f4deb9a0e081428e81f7030233f40b38a9c9bc3347c016808f19fa010c0b383f51a8601626e9c5670fc1343601b914e8e531ca40ff8d0d076536269438b9c9a3718cc32e4d0d83a6483a679c32f049110f621e8d0d1b12146428d84390a0e0754421c1171a0d10f608b825087fb0d04134411799da0ff42b585412402159ca3c843d022d0ff6676851d0a36093c6de9189022e121400a8dea822f045c679848f19f1045e08a912528ca045c6b5848f1ae1045e02183dd239208b42ac827d022e4f648fc87750efa091c346916310fe1ee4a1283f50b1a373425d866d0e860cd4197811d0d421d744528843092a11cc3d983fd23c6378208bc27d0ab208b40b38123022e09243db875d1ba6019c68d54799c1e12446f35467a84a205c3df4dbd9b7a510470793d5892637c26decde7091e37c26b2c02927a9344e01e948699db33b46b2945d1b7a3702676cced04a2344c68385190a3637140ea946699db33b46e0544586960e526dec493091e36f2676cced02ce09f408a81f7040a060428c851d2887295425c8a529b9b09f41244dbd9b7a37328e4c56f239237026ded4411b7947262b791c9288637328e4c56f091a124c8e48dbca88715bca208dbd091e0944a3c88751a254726a218d069ab345243ba4d47820a00cc09a4d438efa206269acd35288a29d269ac4bf099629ca683c2511a0e34d46ac8d3f8876146428f8619239134d61288d0729225174697822d1a6a350c6ad8d471aaa34fc2ac83df0f6a1d8c1288d0701da3554a2e8d2f0ab2) (ReplayFast.packedGroup 6 0x20d43ef484390863552958c74b25620f5aaeec2cb06050af615e9436a8ab1d24a2a44d787f2178c39e85bf0d7e181c44987ff106a135caedc1e7088d2a0e1c3836f1505575e3a4873f194d550ea5a869c8c231844aa155818e8a5602ac6c2152b1955c63a19570a9ff0de4a7f52c58bd64b126e6c02b1b994fbe2ae93eeaa331b34a8c43618d120d82989c3d32625569ead394fcab7356e4aed95d718f9576e1c4838d151557661598fc2abaf0e1c5524a618972131c53055cf8b52102a839d01f20e63ca2936c17724da0f52826d5cf2099575676e8fb0ab931d0c9ef55c3ab920dbc1c48c58a013570c804827d04de41222bcc57904c9574e2608c90aba32a2c2608c74956712e4559535b828205cc9ad9346a453167c914885ea4cb1d24932860aa0d712f45c74edd9c3e3b748359026849315640218248a0bf293c5b4837116a93c1e7f68f07055a417a76ec2b31db9399e7558e6704e23952835c2b12b79387e8358e1e9dbb09bc76e55cf985e3f1c1588ed2ab9b2da44508b7ea0d70ac41598e48a09b41ac78f82ad20293ec67d8904d203e09bc75a4fb19f62396c1388e6c9f6309f47d8559fab3e4752ae5d59f07a957266508377189d571e5b88b5706e62e72ae2cb2d290a2ccaaa1c4332a85567e44a959ea20f123c8834f93892612347c955c39cd2395c1388eb0ab833b5c1378ee0aa87158caa155bf808a485270ece1d04e238b2adeced704ee3b22804d01904ee3ee279fd0091e7e124480e55bb96f6130452755b9949e2e0c1c58b689f77400c13b8fb29f633ef413b901e9f5f01040218fb08ebf00ac02c875f049539ae2ac911e9c8f3ebc7308e591c8e09d47264e619cc209ec1368e6a9cc339847474faf9f5e09fc13982791f753ebe81a8faf04ee3faa81ac27d04de40d2730c2711cc156de31186251cf556c613795b09cbf39cc1388e5eab5f09bcad740578082015aadace8b1fce09bc81955b3a4262dca813d02704ee09f47d550279f9609bc8134e1f9c3e0abc70d4edd855e3b72839c2ad20e539d67178e751cb556c60208248985f0abc61755af808256aaad6c55d0aaa404aad5c55d04911d9e79e81651fcd09260158767049156a689f8186a5270acc94955858c7a56123c2c55d0491025e2cd82b100ca1e1404b554d9ce20abc7264a4194825532ad3c749289949de3a59277251156861bc93dcaad3085c1c5957ca9bb537426495a0aa9b55a4aa64735898e28ea351c7470d460f62399c7350e6656969bf8484ab47087c10b88eca29f064c8a755a1898a2a4aacfc74b0c1553eea7d959da4c61822937c74924dd2906ab482170422290299dc6bf26754b8e4128862a3034d7c8c092e2a96f083c8ef47fba32e1fec9b74df78e8a12fca5b8df6ab3707e41008081227d56662d4844b08150d1e1a381e5074149ce10e9272ab2f192c262934aa1f73c8420b90faa85b50b49645255a4aa47ca939c08f24e51a8ea0286a2ab2b011412e517b828645ec9c05547870a132caa355938b7e4ebaac8c4f5183156063a395808377047c0dd558fa80a4e02ac6c217041a273aac5c6bf18bd562643b86e0ab0f048c329849681b7036c20140998e8a19b425f8098ab0b0444244558389e61c0aa75d4eb2b06286c1c289b6ab070df41bf89c4a9d728144fc838b1361282e50594eb1435282e505837f06e627da505ca0b14094ee69dc805c9b1700446c555818e76328aabfcf9f20320ca484e557d8e960f62098c107026155ee3308702aaf316fc88e55778b7e310aabacf43065a3f7aab9c633063955c63a28747193d521e0929486aadf0cac7b8556d804e00a4760477780561ddaab5c5bf18f955a610f8213043228e2a79d4f32025559eaa7888eaacb15c481c554d95260834587405f8aba017a0ddd54d263a06ea98fc211263e5532aacc7350e4e1ccc38f9558aac716a4207407180e201bc10455618022004c069555f821a0ea418c555d8b560a92aadc307268d55668ff826aa8771314a1d54ef87161324a77439f860e0e7aaabc19303d954ae32687452a5522f60c988bcaaab050c336953d89920e14a9e55538b82170c61454cf828219bca67555184aa4e429d0c73f2741553e41a8808aa9b08441ec45ff8a8e152c2ff54ef8242085c447880510121e743d494eea7bb050433793dcaa970df450248c18e6a1c9c399872d0bda230411c823b2a91055e1af835d02ae099aaa3c73f023e551a18bc7270e5a0c5caa4d54906c51c1e3838a67098e2f328efc19123bd4e8610c84c702464e82aa4c1f9076516862d085d2aa8f0834295886510c61e748dd94efa9de05caa95d52b0a55551645686e4aa8716842ea45f980561d9c8c745f58bf217d2aa0c73b0c961a82920c1210a4a49040b8553f811e05e2a9ec1230ca24f72a9dc033026154e60a7839122cd54de1968fd8aa6b1b1c0cc84d4a933526452e812514651c1e26484c514c51a9e31886608d471a9c38386a2aa671cfc29147698342076a0a4c1490ed154c632586e4aa5f084c4e7543b8e8a1944a1d552d89ee13b2a95c86510c6227c43b86a10e1a47caa80c4b72a0212c2a94ccbf0ca230a297fd2c9105e4bfaa93c6bf03264aae37292ab036954963298a04aa0b227c43b9504aa47194c37554838716520aa82c64d2a095486a90838b06fe2972a90ca5f070a2ea2a1dd43b0a45)) (q (ReplayFast.packedGroup 6 0x4a923ddc4bb0d49162e4038887101220d43c6874b04364e242f180c30aaa111c06f8599011a02142e5915508090aa629f854b0cc5081e13e94f4812b37b404a940f1a2d02566e78bf31bf60aa46ca8065049e35b41598cf5005e368c3df87831bda025406a87b90ec61eec8ca855d1a9205fc10183cf040e07d40fe83d107a60c0430085c71be61b742b8858b07821a340eb83951b62060c53c4dcf849e58026d1c24f1ada2fcc6fd960127dd0aa65f98dfb049e35b4159802f0aba352467a83cf07a60aa415c8dcf077e019c20b86dd260d33d667a8dec9a930f3c1e9859b0b3236541548dce99eb0f3c0d683c10dfe37fc3808dfb0ab60ef49fd82c51ada352468b82b91b2a166c36e9295011e33d40bf4d49879e0f446a44cf5ab6233d25f9cded0e022fca6a4c335065635249a88da2a603147498041e18e7a4fc2071c2e704cd037606e81e101c51e461e581410f2151b680e84932021516e0fa82030301126e295849b107a218aa06c741032650329d9c0c32765504e22f80b4a7ab1cf4ac953438a7a151c33152f984ca098c2a29412a597567492552058c32175a0efc1df01bd472612a80c10bca1dcc96580e09c1f19fc35a4e0b8bca381e3a4944d2c1137c63a492f92c11379e3258b509baf5494a9442858b0e0a122ecc54d0a861762673c02f0496339c04a4dc5871253926decac1070e32926d3c3f924092f4e5e98bd10b8a337a6cdcd9b196212f45524d9b8976132454e4d75847257da6a8c3d3247d34fe2ae91a927dd347e10b821b138133f62cd85ca81fb03f46ba8dbd28b9165611880650eb90b0e11795be81fb59746aa859501fa0b0c28c851f086a11b467e80d51a7e17e22cac5950ab235522cac6012cba355416191c90b1a21fc3e0918f19f903f667e8d1f01fa383c2af965b1aa2375cb2e82c3005e44b43db822d0a36147c210840b28de16546f383e10f6647246aa4d5181fa383c2af8d1f2cba019c1ef8d3f005e0b0c116912d0f6e1d74a2d825081fb03f469fc0431b892abe24f872281fb347c5578dd728da366c03285672882379c1f08d3f01e2516c07e8da71aa12abe68f83df00ce34fca2d8aae9b4f369c01d946b0c6604dc1dc86629a7f00bc161822d0eda1efc8c78d54955f094468f42c39a7e159c5578d1f05660ab47058d9b08660b0a557cd3f2882379c102851d03ee146c70384351bae37c49238cfd1aa206046e281672686127c55783f915394d0e67e94411bce37c408a82050a3a07dc28f8167093e06045544d3fa686366c15782ad1a7d4d0e70793d51aa20aac1288d1f00e6074c07693429a7f347c69f8e0aa8b703dc07a945aacbb355413e8cfcacb71894311945b9b4e516c6f3560f8e821704b0792b0aa0b1d041bf888f100a541440153218e7e4c82b2cc42b006e02c2aa2c7cd05214fe62ac827d231e4bd4a1047e9a7f244b21a3c36d060e1b0439d864d2a8a1fa43fb8346a697084c9a55657ac12466cabe52afa6de4abc44c56558cfa12c2424c8571091590e7108e310656386a940c213250106a60d49642aca701e4207565182a2593e1108180a68b4d14372564d8eaa1d4432d564b9166227caa0440987824b049cf84090a1d592645c880b226d06ee1be81baa80b501434f56478a86153c32d56459bea124c6a95643834a008a5f7cbef05e22f12960c1ab2581590636886d50aa158fe67b849319c558f66a784931bdd58ee4088d848c27184c39b406d8a2e144c036859f080d58e63aa96378cfa1ab2b1ac2cb016958ce42f82d905f958c61659198ac5f0cd46e644018a2e144c200562d84fa58921ffc5170a2616641ff4d858a2e14546c24cf384f633ca200c067080158ae8b18722ac53010c1f844dd8f9a01ac14981950eb9121626e8489090a589e3409340880b166420256238f6e588ab12c81922c61f04b11c879231e170c9f456218eae4822aefc0c52bbd48a61189228ac3f195c32c85f4ac3b0f4433f87369163085402a88b0a86301fca185415802a5052894c017003e02ca135d12904d53bde76a832b1ded586e34284b6a6c70ebc9b156198c6e0c6a345c5410d15549632595248c6b18e431a8736ac2f0b5c8cc47fb860e1feab0ac20d041e26e2ac7c62f0c5a1cda9a4c21b0e8e563c1ec41b7841e02340db46cf8d9e0eca92fc73f0ca61b049a485229b67031492f4db19b6636c410447998bd609543b94173824212f40b987990955584e8dd880307a950fe3a5821f287d584633d86790aa1583e38786e2a517086c94552a587224a9207dc0fb22fe507ab06c21b00aa4a2e94580e0ac171b3436487252a0158263a49392ac0f1d3c38151a38b0e1d0c06091ab0fb2468ab02c74327262194433889f110e1a74389860c9ff73aec1968eca9f833fec7e040978aba025ab01c657241d58060bf8d6d04e237ca15ac23f056957fe33e84b68903120427755ef818a57baabdc53f0a9655eaafcc6512bf157f68f481daabf71d5c298557b8d9655eaafcca050ca62e92afbc23705dd57d68fa82eeabe7086cacf52e9a5d20d8aaf8c21b226d57be2f2860b0fb20b7aaefc5eb25fa577c16f45698a2e0f342f5856905bd57b694580de8f271e4c09446a384361a8a9ebc56127ae174aaf5c5e32b3d57a629e85450ba552d6a5a860cabcf16b420555e58b46174aaf1c14f0735578697d92fd2bbf) (q (ReplayFast.packedGroup 6 0x47c0bac05502e906d646486dd036a24f2464c3b5125e238c1dd893d125624cc17b88c892671b04498874104365a0c4018877125b194c37248e391c624b41dd88f2925b24ac09289311256084449c874b2d0a0f6440487a911c60edc918892e91c724f48f681b591e624ac0da89352cba0f020dac93104225a0c401887710121ffc3d488050fda5a1411b81930d7e53948f9931d036a135449d88e3065a11bc5f98df3125a4d1c49951eda3da24acb42c931046e0df41bf836711c624ec5f9892ca3db5a144018877127224f41da892f1256194c36091ecad0b24c4a248938917322e44058afaad0724c411d8237111e4de41b2836711c6488c49656818e7a1704371567f842a01540b7566186d25982b2ec1ab2cb959f62a1854f0cc559ee2fb82eeacf31d1c94556778432131c29546ebac5a1acc33f83928dd31bac38286e8aa57132ca9556758242048c57856738bfa558ab38c5e328a159be13b827d1f6d59b617082faa56f075403a92b6acd715c42ac82710b1d511e3a0944707ad59a610095feaccf1d34945566585720ecab31c2771f6956deadb8e830c563a9ab30c7ed2ab5597e1098211041e285ab2ec23b04721b641d940db8426023c06d565b89de13a4366850eac97524c1ea54518e965142b16c7550d595536aa68e90aba719dcae94e7589fa588270fce1f1ce950461e381932821589623884ab03ca496ab11c7450a4558060218058abef592ca8f4849aba6212444c4145828a1d863b0805cabb7085cabe55d388e25442ae0c6710e45453e08f914e9eb73cc47ad832b1ec137c610e8df0ab7f416c1568f00ab7b0e041c68a04ab630874928559d906a1ffc1fc95db184d56560cb925aab135624431555186d25542ac9c7412515555e3a5860ca63b4d8498e9378aa53064c8494d879b0e57c2a8bc3f9237d543e3a083d6a9eb08440c981b4a9cb1afc3a086e48b3f019c156859f052507fe0ff8736a99b0acc780546f8c320c0a1aec67f06b9208e0078823080d4e36116855d0b324e34125544da0ea0cac8635431829e0e4491b53db8e924f6aa0bc5772b29503e1558302a6cf087406f5329843a4d9c2015257a4ae148a935c2130e7e12e493593290a550b0e2cc82c2a4bb1d0c06185e30b0e49729fdc35304d14f8610e9264a7bb56f413e95c0a7b7513429148b18e86161c4584ef79dee3c9a999c5e324dd19d69af87a50ce920be623882f10b54c8643393078bb64e52955c1250ca64aaa952c15109654a560479140a4a708749295263843a030c929516b81a245aa31cc639090548ae32584c927b946561c8932ea2ab16fc932509d84424dda3b4c2210ed1424e109922a9887084c621508f86fa0dac5a9508d870a2d0a843c653098e4c82842c6310cc53dae7ce8f3d06563daa521d50f1486049453b507f8e9e1ad27b4cf6914ad41f654a95d3193d41ee2638cd0a0ab1d3c3314fdb8c6212227ecc07700f216ca7eac72d0e3e1ad27b9c6570cb215427b6d0130d26405a057c0af22253da65d08385169d3d9ea668a649ecb2dfc52784cb170539ee26284b9172539e633f8362885f10bc9ed4e37898a31e26ffcfeb0d223fba6fdd17d232137ce0a8867d096937b61bb8bf49b47498c8d54d95843a545a6a4c14f29c534e634493328ff30c1c9a987f9268d11f602183e122c61d7423e872288eb010c2b783e1004e155411880650b361ed43d688110eda11d43914d3785b20c0268bc2d9294d33d631a84888f5f01e4226840c89bf137caf340ff9a9233d420b841501fe3d9c8448e79210e4934923856b21163f5434882b327f103fe6a48cf5082a345c7b78e371ed6155407f8f69091a2abc7b9914d007a58b479940ff9a92010c013855519ea3db469c8d3707ba105423784d91abe50c47998f5b045a0acc13e80650b36081cb1196250eba036406b84dd0e46051407f87ae9a2f105c20a92470076345c8508e7f213a4254246908f020e357c1f485411b45345e20a9247249a154c29f85410ad6505c68b9091212e12348524d179a920f7420b856f1b2a37b484d8fd91cfa345c311827d00fe588c9e790549bdb12347f08e8304fa58945574d959fae39ec15993f921261a448464d4999ea105c20a8f65210241ec83f924d248e1504841848d282e41f267ac417082a357c67a8d49002a00741f4853f0ace365468b8493211652948504d95882a352400a83e90a7e007467a8d5f082e345c67a802d02ce123c6ca4dcf8dfe36c62b386629a93352420b8dcf1b6233d420a8d5f005a3f64846822d05660f8407b9097231e41fc02182070f6e021c3ae4db1a10e463484a4da38aaa121c24e8da3231a36c47ed4da38aaa368c7ea4dcf9a9233d420a8d5f005a105c0b3848f1b2a121c24e8dcf231a3f542ae90891b47368c83d4dcf882a357c7ed855d213a36c68408da384fa58943914d95882a357c7eb82b3212241f48c7827d1adb4f843df4d4999ea10546af84170a9615041f480131a92124c2478d95082235b484e84d9212136568428631211535b62a58415081e10442218d6d0c6213648504d6d8aaa3f5c83e827d2c4a50926a4c4171a2f425c2aa841520fe3f64843827d081e5894221942499eb105420b8e7f1cf233d48a680151cfa123c73d8631231933d674184931cf9162e0618211078e145cabe94531012555c2c54bf38cfe) (ReplayFast.packedGroup 6 0xbd417d82f7013208dc11d82f905963b7c11a8ec90a9e150c502832b0cc23b8a17dc2f501320be411b823b059a153c11a85431f7a40b4502832b0cc2414217bc2f9123e0d9417a898905f651241ea89a904360bdc46f42fb923e26241b28099036a0b644048801106a47046d9899f08b211542ec830085eb247c1ca82fb123e06d416c8301046e08ec69c82f905960b3404c823508c63b247de8465046a08dc1b282f512f225f425f8fb685eb1d1c17a8809106a176622b845f12ca1762231c2f9059a08d411b87d908c63ec2460c3291e8d1f6617c82cb1271118e48f81b505b20c041b28099003e153411b846308be103c2ec84172bbe410c4ba88d704fa232429445d9836a23544b789910bd6470a231c1b505b2115c18042fb846e0be416582cd046a24e47d8846708b20be417b891f06ca02640da957105f60bd44048801106a470423089651b66264217dc099036a260c4ba8db30fb2499a17cc8c11dba06d416c891d06d20bec17c892108c60ef4478965d042224941a1c3d50bb2202204cc099068606d416c846506010d0e2338099846e08ec4668d39123e0d9447081b511b225e44be809905ee260c3a488d111d20d0c98e814325a614ac13b8da291a3247c46c897d11c2026417b89830e9206d42f282370476233469c897906ca053c5f983631312199c25f8587296a1a9204cc91f11b225f411b823b119a34e44bc8365036a2344060821d11b62fcc4c48745097e0264295827724a1236e4be88d1043a06d4060897906ca23a498e930c91b3247c0da8963046e08ec4668d3906ca23b45f9899b11b20304b339679134d236646d88df11b212fc909499b919a08dc11d891f12c623b40a783630cce2fcc69c836504ee266c94388da9337086c1ea8805113e4a1c4d389a10e8e1eea476c237047634e41b2834307aa20243c6899b250e23b24cdc1b513360154294499b91b62364260921292cf04e41e04965836a105c45092fd1335258e2a1801712bf11841f448cd923e0d9447081b504aa257446682f712ce5124404886908ce259410f9126919b247c0da825512ba24fc1ca839306ca2384466821b07aa202440187a90f1a21dc4af83b50776256c4b486c10e8224b24afc95d119a086c49f88f7204e257c9b789632cba256c1e091d31cea2592813c1b5011e4baa72fc1910d824aaa494c1b5119a03041dd895d2b2625a2491cd370369247e11b82351c8d23860da825511833b7411d8235046e247c69c89231182488c1ae88e1125256f426195b491833b7448e81b505b20d94460839105f60be4490892908c61d1c1de88f107ae597440489250bb31ea42ec48c1836a0b6417c81b505b2230423182fa9c93409c72f8e48918306d416c82fb0a9e08ec2a1823707260e6c1de83c50cfe23041b182050d6d3b7615581b505b20be407681b505560b6417d8235046e08e476e86191f6118ae10b926c846718ac11941ff8cfa50e20fec1fd03fd39e611d82371cf126562638994a3bf086c1ec51d38426477a894c741275d441e2f295569cc3087cb2b49119222398281ac6cd2a5933ce2ac8cf29a3f087c68f4fdf80ea5962240c4412c2d06960d28480985f19e4b0149a58e9a575a066c2d9036a03324cac20d2481249e1b694ce923716d4617460f841a183a0ddc217037517e613e85f8922309e481a424984fa0922483c493220d1766108936e88d70e14a68446381da11ac1558907046a08dc11c84630bb25752235c2f7122211ac4934907877606d416c846905f1232610d87870bb6470440387730e120f62463c0910b86474a45cc80907a9189e3a095f115f6231a1d1c969074622e447b43a392b65394b2e8962851b0e8414683a28687568c4be821911d10bd611d8237226e0f5c942821706ca245ca0788ec851b0a341a141b5a3da241c4be8627055606d446482f52252246c8f68907046e245c313823504723b7248dd1ed120e08dc46489170c3208d47d848c98c4e47b40da88c9120e266c11d8237134a178c48d80ed122e3f7c10b88ed132a4ac41b2940f86de488c4b24995920e47b44d285c308c226527efd1ed036a2324483899b0bc6189c11a823704723b74acf491ba81e189e1e391ed036a2324483899b0a2e249c17888db0186086c17989a50e9647544048801100e1e3441a88870c4e245a483c1b51fbe0bc44838911a50e2482483c9071fbe06d411b82f105ea08d42a1854d250e260c230896f0baa170c7d84907836a3f7c0638d750bba0bc417a891b120e242c10f959f0b86118448856838b0e183294dc1512bfd3f7e94381b5119247b47ef846d121608d411b843120113f7e943890b036a08d411b823905e618644908fb122523b72314cf43064a3f7a313c0e1047608d411b82390bc6513c9c48c47253618341ee85550afe09dc8138fad2452189c314886ea253117c89446cf878a1b3c1de560d8e8257c2af5c19124e54c764be88e9098225e2954c0c3251547b622e892aa3b3085c1c39450927b086cabe493b8712161ca284939846a08dc49bd3dd1c3a386a49ac5e323b124ceac884f50e364e5a498c6c107f24aa2497c21b2bd524ae2a1801707d123ce1c3960c919303442fe8d74909319dc424482f87f220ba0dac1b505f624c42329287126d06d649888c911e608440da893d076e24bc495968507aa20243d491de91c7))))) (q (q (q (ReplayFast.packedGroup 6 0x10dc2eb407f8b6201fc210840e8a331d5cb1b425184aa577a0fbc4c71865045e8ce802f0e3103f60fb8cf9022e35c4397825101fa146428f8dc108623554236827d1b9a156430088438f721d8c9f4472f99f2045c6b8825101aa37041248d548e43131425d8c328a3b00ac9dd451b8c464f3a128c24f04a207de0fb88430e42146428e872f0d5a2ac2102c3a705720ef20fbc51b0a3203f410281f728fa0602128c25101fa369447a89211a9923d64218e01066a35c2394c02b008209bc02e425184a20ca408a8305049e23d4a2088f7091e35aa128cd0704a203f4a2b8305125223f407e81d705960ef40768728925303f4a2b913d291124969128e7b1739248e4d98367136d045e6aa811728b9248608281d7007604da48fc37906ee4f6248ed6650781245e24f87c29217010417b49058bc61d24305461f842e187a47ecd2b0656343a47cc4b9098e2a7247bcda5065235c247ac8f51ab634bc1958d3a91eb28fc6d683291af523c65cf864d173923be00893f691db0aeca5944ff89fe4e6a474c27b04f253da472c8b70ffe22cc42596248c2f19dca8846138c2e184a470d575066a55ba46fc5cd0ba2584246ec741011e06ea22dc45b098a131c52c445b94aa13245ce415588b6055425948dba16e4b0246cc18b0d720eca46bc08d26d12356af1836291a30cd47b148cd8d9a5352462c73d0b7e4eda373c77f1a15189e1589022836f463c01587b70f7e1ee48a4877b0ec64d941a081b68c3f050c998457583264d8200fc92308ae007a2a6c7490c190bee0609252858716fcae5401f836a007c3008d36836f163c5d3805c804346ec0db401f803e0b0c010891685874a1c2a6401f803e11944ce82fb12ae26ac46e8905041e06d42f58517118a0f341e089832cba1d0431389a3239e202440088030d7e021404487a90ffe20d48e0887710de1b943738119118646fc9628db30aea187c16142fb88ca06d416c82ff0ea611944ce801f120a0edc4b589571306064417d920909fa24aa17dc8dd120a083c0da85eb11de0df4b2591c310121e3441a91a10a524b140a1814100aa0bea00fc465003d1536010890a803f153400f88cd0776117420783b511ba26744cc896b1356260cb0688090ffe24cc49889a2919b06d416c846505fd232e89f81809193298453184bd178d1f6604791ae8ef34c5c0ed470980fe16c415246e18186086c04892db07f2037c38493030f0d17662f185c32b3d033e06780228b2707a40bb4591843a565a04fc09f014a44fa22dc4b1269e1a0418e442b80ea00dc21580b30ac6169422d85d48a9f4f8c1f943b187620f02299c5e32b3910f639e85bf26b90e8e396871f0d5d0c4e25c92128137519407080df0086009c033805d0ef2026a144c03b05110beea61941685f3164c2998590857f0afc90d42f78052501a17ad4f125ba1ba2119c5e30b7e1cf435f959d116e1b8204ccd351409025e7fd8eda8043026417c82cd0596247c119834105ea0e5404b967d0a9e00842a18237002e1bfc9e98f52812f025c17b967d076e04944a042f7acfa0edc1dd88f8812f08dc21e86ab0d520d940bf81b5047608d411c82f705f659f436e83bb0dde23d439b8307024e177476f902d1f5a03fc81291c3012d0bee46888fc85ef0e740bf81ad07821bbc39b85dd05ee04944a242f7836a08441ea91c3100a20043f691c11b660b7c0f48313060e232c22c894c85eb08cc1a0891f072a08cc1a0891f06ca026417a82f70fb20e4c4a288f504220f5440287ed27224a6c4a742f785ea247c1b282f905960b3404c82f7004208d411b8239002e04dc4a288f51eae3cbc75e8f47042246741ea87b710121f343d4923123e10bde0108017026e176217ac233123e0be404c83bb05ee1f6417a42f786820e4c110836502fe153c010894512b21d041eb88050fda4e444a78df309120684b34800685eb02642ec81d7047608d411b88c9013208dc8254233923e0d9417c80990042005c17a82330722257449f82f70fb2176409b83b50776256c4b486c10ca6511a17bc2f5123e08cc1c8893f05f2026411a823705ee0bec79788cd2cf90bee17a891f04660e4449f82f9013208ec11b83a3065240ac13e82fb119b0eec09288f687470bdc04c82371eaa09f417d86ff1ea50bee17a891f0c7e08cc1c8895d06ca0be404c81b512d21d041eb8801238236cc4b082fb08b224a217dc95d07820e741d142f785f2153c0108543002e4f4a119c2f5123e0be41668099047608d411b83931a7239e409d82331f7a40b423182f71ead08ce11b809905f20b2c010801704660bec09a8ebc85f7026411b823b05f20b2c76f82351d920bd448f83931cf204ec69c82f786520bda119c91f01320be41c98237047634e417d88cd08c608cc2a785430cc608dc11d86ff20520ca47a94233847608d411b8fad1e5e03d4468823307821bfc7dc4233846a08dc11d8fad04723eac2a78021073a59748f8848b0fa23ed43b5823291a3153c2a193d0919b026401080170fb204d42ec48c9a0520cac7dc47d9847608d411b87d91f7e0ca481747d9847608d411b83352989176611d8235046e3d2479744638042005c09a42fb85ea247c1c98e79027608dc11d8d3905ef253c47281b50132247c4a28365042e0f5440091c11b66253411a823705ee18acb37904485ef130422a895285eb) (ReplayFast.packedGroup 6 0x11f226ec23109b905ce0a18172a4531d0c9334d3f856634fa242c3df2451043e0878484a8bb0884afe515f84ee457a5d8cbc1290a2ec212acbdd16d20954625545798fa192c63f509d88d2007c84e4a7f9c6e31f2441c88314fd510e8a38a93182a0e045b85147a28e0df41bd8a54a28f29d41c38b4c86b7451c11b835aa5c710649718402a8835104a21837f1cce2e0aa21cb69070631f2a20cb451cce3032a07c40b081a1514a03c01904cd43ee87d911697af2f5c5ff8c1325fe303a340c68109614f066978f7327814fee5bf948516d14fde086820894ff2a2c1b78a7e834f00740d3948e86ef2c4c1bb8afea167105c85953e39da6105c7ff53d3a21a404487182071d5142762f6909c9367105c4d953d184322a2a3ddc66d0f75495e39f9256a75f1cfcac48402a71b19f483f537faa42299caa58bbc8d0b1a1439b499d9a92089c024899d04cd4dde1d5831aa6d301f420653618092099a4a6c3c5129a0efa9aec3652909399e1bd838914093396733966f208a09bc8094bcd9666131c5234bc98e8e0f5a5e3d34f17922f3425d8bc69793131425c8bc884e72f049098bb084db05fc9ae827304da33929aec17f19d209bc6b053459fce430c13e8e8aa66314f41f4531da73e485c2e8531384a6099449fc17f127d4c3633f920f185e1bbc32c85ed1f594c0e1ef938ca60309f41379042a5d71d0437192dd26f115a60628568a5b73a34864827d1fd14b16ae88c78a10f421c5b85285972a296c2608b9e968309546d94b39968a2d045a38b3925fe2d2a936d5bd24da0dec1c18a96a4db28141c6838914dd49462e883bea26b0f3c1044613a26a184a565cad915960dcc5665241924a413291ec2af05663bb27ddcfbb1ca1421684295a8a44b10541f45211a69e2ac28ffce231c9a0acc74851ed84fe09e48398fcb9dae0ac47e551d1973e484c5bb514ba3c2452c29f8013081d473e5248a4d06fe29628dfca0516862d34a418a48a317404c13f8e54a2f33ab488990150492439a783cb7f1bdb484c5b446138c2628141c48dec9dcb3c1c77282b12bb13b9676682af1dc945de86294cd1fcd45d65278b7f1706520c5b4516d8cfa05728a3c68706bd39ee34392ba82d305a473d407b80f652ea89ec68706c542762d98550a10f29342608b6ca10b00cc0c250758e861a92835c9590cc1418e0c98c5e9ea724c47a946d38da60eca825c72520954146b0886aca09716cc34345d18db2536a2e6c5d10b9a1a1a815c635090d40a660a864d194137ee6fd91828f4305043d050279e3a1a4c7904ffb803a034a7e4c04904c53f1639283ab06c53b763798edc9f6f1a1c39b4fb58e4a0eac1af432d9fde3f441968f349b5b3fb46d68f7c9f5b1d3c4ab4fab90ee1ba27b5c5f305b206d41e987552c221cda7b1c93f04d105561a98736822742dc0aa40238226008a797cf2f19453d4e36985508d0b4c0434285509e93079c06d4a6194c232824d5cf6b135654dc80b49f793f226c41b889f69e5f2a642608c948e331c6426384bd191d3c4610c90868b2308742c8870d115135666ac805c987308644db43a39ee60e8a057d385015d05a661c8e1902d238a2773c6351dc725142434edd8df61cda73dcc391c4539e678086911e0939d60ec91789587171456146878d0e1a0c2a843ad85b206d41e9829b075a44fc1044e018b5a1cda6e0d14d0d6536b619490789b4b1aa435587369b470eb41de46f18de21be439b4d7b87a644fc4ce4d718af64fea217d65b0a0d10ae215842e9ad709a498b81530411356e392871b0d5d35565ba84bf16d9353631892109a7700dc21a94b29a6f08840034d35820a18da697d611126534ae227846c9a1f158c21985d49a0f25642a84cf980e202ca67ad317041112a607480e50411129e43288611096215425384a90e1a079426a4ba78ace421259fcb3f136204944d64b3f8242048c4e64a9d953a3b642aa8ed6953b15642ae8f288447088c0cf81da94c71d3c05cc0b90e0529861b68c4e822f0acc08b46378c6e0c72209c4e70825269e4d38a611e220ab48314a61855e0acc77344138b5a104a51fd64109d926ce033811693573dac19a8329213526a6194832f20e9269e7678ff905623f124d1cfc91daa0ac480d41a3834e068c01149a187a2053c104499f872219fc83f494d844625324cec227018e08224cdc3a722f926663a984f30a6126463a984fd0a612626a73838929d1260e0a881828e130334177463d85c21c22024c049008e0822088c1110c7a50724bec557228d25e600e813492eb01ec104496f8d824d2a316c40f081a16b427540fd8ac25024154862d0c5e03f42e9496b8cfa1ad23b3c76712d325a40b681671e6925a672681691c651d9e3b38e548c2744d459f8a0506e62d0a07ec0fd0c25259607e961892c703f467a496181fa42724aec0fd2b49256e07e949480e303f4038463581fa18d24acc0fd2b1d09ae07e826a92af03f4b0e495381fa528a4a7c0fd24791ade07e86b68c6f03f431b494d81fa4dda4a2c0fd26fd250607e9312837b03f40de489781fa225a49fc0fd23fd029e07e80a6926703f48e8493181fa462a495c0fd22ed24a607e917491fb03f48b6473781fa1cda104c0fd041123de39d953091eb06443609344868708441a1472f8442526c0c14719952612e454745b1a886131c835451f8e02)) (q (ReplayFast.packedGroup 6 0x3f9c863944d066a3ddc9a88d47074e56fa063c219247e0c0c06380b723c23f9c30f835b0cbe431cab787a086b702dc8f08fe714ba57e41ad90c68c3f52145ba4361a47e02dc8f08fe7012a2e7452a8b9b16e223c43a18bc9042e201444f892716ae187c5c7868906c259b4174905b0de20abc862461f8c3e0cd49c04b5d832248b25adcba1043254ac5d1435b8e9202dc9ff8d1b06b626a409d93a28f431934195833516ba1e84a7f4a5d8e92086405b91e11fce29745ad90c727ae346c86289a92b4253625adc64d06560cd45ae935b172929765ad8ba502824e82478cb9b169a23c45cf90c70b824f5c86243db88b600a601483db179a2974ae24bcd87b61acc99580290d1a2f3430094390cfe3c440c490c31d163f9c17c92f51b993c465e694390cfe0f6c0148a4b0c021acc99590c31d163f9c2ac923f05b2457c81982e120b60abc9364bcd87b600a4aa591ef1faa00a45e68f111f5a292a788cbcd07b600a47884bcd87b61acc0148bcd1fd30c0c9958fe70dfa431415980ed1e012f36181908f218a1184a584a81a3de3f5435a89570cf65844a71829d2cf50f6e0148a8100522f3401483db14db07fc2d843db80521acc7f4863f14da47b452a8a57149a296c1ed8803100e21dc4439556a3db0df42638b709fd31d3ca514a6d8d6618fc0148fe914da29527f4c6b30052131c7f4508f8d66174e2e994089fd318fc5cd8b71173e170410b92eb0e1e572a525d08f14953c467888a5524262932788c37d16e62dc45bb85c11e212a3e172955c95032d342638a4894db295c52692dd14b500a601486b326564d14723837523de3f5433f8fad247e50e45404375a9120dd4537836f14d90dd61c3837517e92a06a478302805300a4a6788c894fb17ec17e4a738bca51521aac4210b6509b68f68e1e81fb11842eb4029805203f40ff94390cfe2a0207ec0290d663f548f7932b1c8e0c0c91f966d05ce09b407e8a6f06de29b47d694ab06aa2532136c029060647bc7ea837b06d20e0453e8fad151e127438c40fd870e131c60a40298d664cac136802908d250e43aa87250cfe391c7b1923f05c203f2014cfe90d6618fc01492bf14ee29bc96e8a7b0e9e12e44b58a72a57f131c7f4c6b3265600a453a8c152b2e3104a87880510061fb443b8fe9187a07fca1c8c330cce19fc7238143257e2fe2acbc74f12d607daac9c5fb247d3fa631f960f188100a6014846928721d54392872d0e621acc9958e47247e0b8497080fd8022006422f861901663b92014c303047e1acc9958e4d04da3fa406a8fd523de391c7f5958f1e6a00a407e896b25c200fc00d8fe300b24f9c3ba8fe522c62aba07ed32b1c8e59b4136874f01fa03b47724fe99fd21acaac7c461248d3fa611f932b12d24cac9218fe8ab133a3c0b38f7aaaeb0484a94457ba30612c4259857b29c54b7689092dd2c1d2a3e1bd838106d229f491f8a8f018e55be0ad894caaaf5194387968082b34d3c131826502b2586aaa9c0b723c24d12937c5e524dd552e5a69213168553665ac85c116b9523e063894d06aa59b4a55526d8c32431252eca5d291e49b2a58d4d9296154de233846506053f061e883929eb73d6c7e08329066a4162a98d0951f2e0ca480846db8d56256436d552d8f1a46b2a90c3c129d214222e9c54b0ba55446a4d8362a9d30ae42e85099a02a3e6c1949098862f0c5c1e04f3b891a124c79d5109a9d244242478fa6a9d312342498f949e9f12342498f4e956f12e42638ab6a9cf335425e8abea9b7536c25d84bd152d536e64984c9151d294e2648a52a9ab131c5465007a00e3cf42489016a9a304940918a3a8db71b6c6d248f991f232bc25e8aa083a307440e38208835306a427754cf8d6619f4b2a907f174d412e396904aa99b0c7c2ff895aa7ef04249fb54c991fa04d283bd0d1065641da707c7571c1d53161cd83930eae530e33f86aca0ab14f42a390549497292c1b38a4c9f833f047e754b39ef63fac1949076a11f0e0484752f78ab24bdc896547da8fa52caa5dc5a9081552d65a19485169952963778662a31b52942a5918c94bb2ea452e8387165152ce5388387181944d6ab98633021b043408491350635528e4b585b0a92b16a4208548f87020dec52f548987020dec1b48a7c8d5f1d3c357547d87020dec545542f8cc638062ff89588b5316a47004dbdaac636f2936d4c9148d473eb358559285d423693691cf211a0e2caa5508da11a2dd2a08cfad07254dde377905ea5c3255c7b14beb97d613045f64c81951a130464041f7897a07da95bd5bb16fd16be3ce967e8b5716bc2d58da4a4cf54243ab86b320be45664ab839297ab0cd45ea502d9dbe03fc816507b8e1e4b827dbc7570d593da61e88fb69b7b46c439b46d5aac6103c20686d51b492a0e7b48dc51b792a0638c85b115060e1c1b784b915012ace83d8ab3157541ee25e907aa0bf1c9438d86ac9107220c82f45d38a82174a340c65b1aba1a027b3cb1d0b0e2c7a5e8cf6717a13d7e82b83291ebd39d6801908906523e3a6c0c85f22b2360228ec27d0a3914e6108853886f31cec1bc4173841a05ca5d7d553175d0b061608e748c7718ec9bb46d18426467a216c42d256d069636881a4a4571364213853f082200742a08488927f094c49f482387be208a6c3c20f1b0d14e6289941086f30de4915447d8a72) (ReplayFast.packedGroup 6 0x1dc4ba40a38156028c89f4b37820a256a59ac0152055248e49189f696631514a0d4b2b8e765432594cbf71802307c4248c2081a7006c06993f6889b11341044ac1977e52145e747078e0e2b3c04689e091fb166c47e4aab93be52144f3443988724662540c0790821299e22b917294cb2b7c04789f094bb083c4e04a4783f6012a513d3f52a7526768f7895703110d761ae818891fb15748d4824a91e33a4c19a8e388fd318d424146c98d92289c25d8a2c8e431c8419883271c951c8674183231cb90dd62e8850a83130dd452581888d93131425c8a288d171c8450244b398e2511a084c61902110f0e1d683be805354dc0144205927e4d82039c0ed2c6100a6014820500e606142309470875f11a407e4205840a0c0a136c03b12a5081630c8073840a0c0c01482a104da0814039913112be479c69b81852492074c1e191ef0d6623f47ea812d044248fc0b58d75075a35ec14f83af077d0f0e492861322ee57121d7d07f0cb219ec9e0407380e63f54359802912be0ebc8b3923f1aea0ef41e2874f0cb22a021d7c205060501ce102826d00520c0c8b3814f02a201cc5998b37166a2cb45958b3106e612fca1f407380520814181916702a20614924826d00e603b49204073a47e0b640da8029040a0c0c8b38151029e0614924826d00e624941d7436d875a0ef20dec03b2b5101ce4af8185037a01cc1139084840b081401488f1030908164ce846900520a844af826d030a479c10291311a6e249492483c3209a2ccc59b89d916562cc4594821d06da19446fb43c380520614924826d12be0a848f38d37124a44c44ce85d9247e184c16c91771d16430c7f39033218a1554015857100821fa2102c029030a4924102826d07862674136904d1dca12cc9a789248967291cae343af8c2645da102c029030a492430d923f05c209b4014820524460ebc1e1cb33250e2cb21d7c5f3133a00a4150826d030a12cc39b83af07863b7436686c9240647ac49289a88967117c0148185096600ec1f4853d0d1512ce014818502a212cc528c03b2289291e94384c516e926a6887901105663c6a4cec029030a074c234941292d32dfc25c8b7a854307d41018186837b08e40198073054244fc0de495f83e649624a7cb49140a12fc5a648fda3ce44c41108187129e4154a71426d8052061413686b311e2563c18148f18d66117c923426d91fa3544014818523ce09b44ce853d11e109b6014818506061864924923f11fa257c378830305c200a44b4826d178d25a6898941292bf0c0c47e8029030a00ec22f895f0442061c1f4853d29c5257e181845f005206144af853d2499257e47e8029030a00ec89d82689237246c7114927a49a061247ec02911fa061214fc29f05dd246e782827d1d9923f69248e4691e300ec4af47a18bfa45ac06895f48e0f024c04889c88d2f17f434b46f1a68a031e8c5827b018d1a5e06882ee84db09b4772466b8ace117c1f4462785de48fa30fc055143d109621280b28bb30b8497c446b9db6189c7e7443b81da34ea1edc0ed05450d8655185c1154d0d6e21d940a81d3537c63d40e581ca03a447e416b860605ac91f424d80aa085492e416b81ce0bba084c0ed060502668678e9104fa3fb2014c02902124dfc1269553005204249bf824d02d63a2c04c8601166e2ca459990c3231e15643dc87630b1a19aca1d424d80521c1c084c029049a042484695528213093408480990052296452a874508d226bc10e845f08ae14ac527835b14a10936014908d02120264014845f08ae0d842628029013211a4084845f08ae0d841ed8a7513822a845558091018611ac126932b0b9b39e4784446b88d227045508091047e3fac34b92b515250f6e4d78a551eca294404893950bb6201c8908a4c86c311a455e89c5154a2ab404893950bb6201c8908a96821300a4846810886b70244990410982120264234816b08be186486282b31e0258c48604109805242342648029140a0f6c11f921b013211a40148e4d098e483204cc02901324dfc084823d0e0e05aa084c02901324dfc1ad8a4714ce29942c3810921850d6e014809926fe0d6c5e8934516690d6e014809926fe04249a28b3716522ccc1ad8b3108d6532c5958865230620fc23786510246125a1adc2190e865552084c0290e0e0266014908d0131031e13c8eaa813300a40848a05018e026453b858714ea131486140998052042450280c72b7a026461e84cb2aa5026606380292b7a04245028587013208f4924958902d502660148109140a031c2c395bd2186391c74780990af6059c1448f7a8213031c014810906b656f41c18ac086b70424063823f0052336c0b541098052423490d80c7047e04242c38fea8213031c11f816b021200a41818a972922118455285d908b22ab20b5c0b723c23f9a084c4c9018e08fc084921b12d10426063823f249239340b580290606131c650846108b232dc2ec8cca818f00a48468029237e0f6c181923f016e47840148361018e2e8452b8b5b0e8a0422063c02907b60d8406394851499031e01483db060648fc1b0861f0e9202dc8f080c7021304247f482d9036a3f9c05b8095218e513419a8f771a8e3c0415682b320b6431417294370b9a1bc2084c2191fce0d6c31f81092b42520c5a94109812a26a4ab9955f0c661bf4084831b218a12a41d3891a86b7))) (q (q (ReplayFast.packedGroup 6 0x1aac70086631fee0edc4b39009167129ce113800720be0ecc1e08c2f1dc64d6c245cce522122e4c138827d1e9e39ba123c2270412053417889a104c6052c003826d059a0ae412782ab02be035453983c109161b4c6d8824694e7089c4d083950d1a08240a682f104c6052c00382cd05560d940af846901aa30bc3a78ee3048e3fdc3548967297640248f695cd14e63e8420b85551d36410402b9000848f535c4d58fdd1fa6091c1038c59091a4d121b6c3c506da30bc6654ff78dfe38047fb850ca43f143c37d83b72999139e90f907483fb112c03e84e703f9506e0338404a7f71d3c28748e191c2429c81183291f5141b680c82af20d94b6e7ee94d71fa6425c8fc523d80fa103a5e4cbc925b5139e273841082ab0ba40aa519d865203fa7fbc3c1063a53a2539cff7250e2b3459d8a7316e543c6270936891ab2e0c78388d516fd3c6680495cc92cf4e7c4b3436da47e0db436743ad877e0e541d6905f2951091e89294d71fba3f4c87893192a0e091c24f87b91e31442e2af8776a13f425c80f855b2041425e2ac85570aaa408a4a7c94f2969425660b88a1187942068898ead202a081c8735073a22a0cac84b4ff795aa2cf45b8909f17353f2e8408ff7065643b27d9d09522220cac80841179f66045a7ded3c127f64744a4285bf16e539ee8398e7b1f950af62b182bc9cf748f48394117a33a045c38687bf29ee39ec8214fb384fa09c43868e629d933ecc7de84171d913c668858f1927de403aa09d35b1356535c7ee8fd32632541c9fc849f201d3ade75b8e41066a3962a04c5bf16ed43c6a6b96011fa5122e85b94e90da6122a86fd0f121be12447c353f7829e060284fc5e524ed3e8680d8fa10652427a36fc6030dbd18de68f8636a28b347c8a28215142d4f065cd8b7f0b7e2e7a9d1c9e113d216fc4f64a5d841a2972523c4ef148e06a29b0c61503914d6e5a1928716993bbe1578eeea207440c50251459a3e18dc549429f87a252ec206840b06a60a7a272c4e50819044e9a7811297ef2fdc76d4c398d7e325a31bc21d187107268a28636816b02d401981c8a6a31194a85412f837e04ba9a2d6631ca54cae7918e2b04fa3b52990c2cd28dd4c062e8834f22dd4be6a498a3886eb0dd41e049ff93fe281297ace571d660cac73f52eb9d5e39f41958e54a5bb3c8477a832b1da5330e28885150a2e330a7a4cf4924e5008e98b8022a2f71cec8bd522da45a305206dc0db03ce22ea96cc827116927fe50084bf13fd4afe10e92e2a57730344508c22a37f46fc5024f4d8256029a71dcf4d04de38ea6b5c7570d692f265e48eb104f6395a591c4c509762c8a0dbc559036d26ce099917125765562386c2b313650d6e167835a853f032414f441380fa104a0dbc277036d0a36386828c846f08dc6b547a7841e1e9a936c3dd0a9d45ee261917a815f0d9405752658bbe17843d94c3f987e15048fe4175871a05d2542c0651a162a14148525d951e1cda92cc20f26652cbe0478b2e85fb11b48b582fc975702345d5524181222732424d485180e30dc619884917f1385670a8665029e2582053c25302fe029a916c21d13f117f62fe846ca41b0874a9751ed9e1a3c8c76a93f91c55478606683008c0f1d0c30351bf95de0e2c51a4ea5a7ee0c622d3c5a71d4a394c1388e649e773eec72593010b4d2e4e79d8c5894a7294c5c984bd14b1294e25d8a529d43169c75051a99c7a4fe47c145af8e960f64479880503d216ba8cccf3b201e123c7a2518b85ce0d8a8c3c4c5097632ba8bbc7d9101135564508d54a207308c25f8c1e9c33386c70c83351c6115e68b585789f4708a40c04f9397fe304c5fa88491821241e4838f931f4540fe7cb91110922440a067c01f019e11b261fcc3f034240fa343c68707290ea61d483c0a2cf2df45bd8b5516c21fe45a2515f869e0eac39b5145879e0c621d8c3c1079e08241d88736a27712ec4de48db91b60c6a860c64d0465423e3879264a10b1c748f54ffba2e2254c7fd8136a0ab1d5c8284a27814202a411092d911950396a9d80e5144d2f5e5eb8c0c8d0f1a1c226503fa3fa30fc2a38a3ea0671aac7004fe992f204d40a9810506c5167e3db87cd0b3d3f3e75b826f209d3d9613e82711cdd3c461388e348af3098c2bc8047089d3b964508b42819f113c065c0cb019d39ee3bd872891ab12fc5bd444d91aa0e520e6d3cb089907060e08180834b069418c41c1839a07041044979802625e273cc2152b91392e74b826f207d19562af86550495379e0a983628c731b3431c4b4b940a2d445a78b47168a2d2c32582329af7461ca4f4895912a55f26bacdf323060e5225ac151096a1a1638e86849a8f161c3044cf997c657bc6424cdb834213a2342c7250e5a1a12665c665063a052c0c04c71843a4b9262cce5d204209dc7df4c21811e03720f0c5e303c1225644a860897ef1a4476b410d821a0c725e8c66126e21a0c1b14bcf9c3609fc76b4a2d945a023c59341c9839233e25e6c53d0a8a151c70a8e7a979309e413f9018978f59042774b95abf2379c5024acb819a48fa1bbc37715952c0e566808f13bd0dde1bb838906de2c0a4f9c9f3011e2b925c7ca1f011a2c6a5adc6950d363caa46bc21d11ad2d5e91f861505dd2d26104902b00f218b24bac975140a30541b98bf894c31d1434e497594c20d9c1bf8c588157) (ReplayFast.packedGroup 6 0x1ae07695dc80d342941278fe11d0609f42ac921f05c2416416c8dab1b521634155918f059a1edc85387cd0b361204148800900d601a415385f9042a1e5c0b1909a8b1b487c1709059049e3f842c68efb10be0abc08490a690bf16341278fe11d06487c170905905b2463c3db87cd22c6217c8418843040e47dca12821525d916361278fe11d0609f42ac921f05c2416416c8dab1b52422c1568ce70f6e1ee43e68763052214d492e858ca43f3a0c90f923f055642941278fe11b5636a4928925da1063d3e8c787b722c609f40158559045a0f742b78043040e4fe48fb94250e46036406b87430bc619b4261814300c6224c43993890b2e03fc3d986bb1e9d018e42681ed00c612aa928c24f1fc2429491f82ab231e1edc8b1802b1b5636a477d82cf0576429c82c859b21060f74021820723ee509439184dd042a030c0a18796a43f48fc15590a5049e3f8474190831087156413e8843231d47de2ac827d00860a9a357c67f0d5d120616c82e10901422e0338065211618f482c4481a94e4162220c48108821c0423485d6a357147c850516da7d247dc9ec4c438d82310a832c59b0b324192365c6cb258d44fe9c08c8ea263037c9b391449a3f347c1ec508196e20da4627507f982a2ffc9168c132312304283ec0ad01520fa2836c04104de0a9a59dcb3b2b9941161dd923e8ef3007c00a801b282a1de205cc5450a7e4cb405c44a9a64e01ec0ed4101820212a26adcd5b0e0541062f190409bff37fc34d869520412ba602b839b29860e4a07ed46f0c3203f4a3780570ac21be40148ae729860e6a573c0570725146e85b939f26ad0f861f0851a95cb09346414a3f832649a2519c95722d9272e51f8ae5208a272c519860115c7015c1814ae187f249ea51fc9cb146628fc26284b915d24a6c5714add90ce07a493c49cb93962b7256fc217098619b41c59402958f1cf42df93889397119457384671396115457080c315be1d2c563504588ca2b9a563c8f3158d0b0e2f182c28e670bac3995041818608541c595692067572c404878d106a52fc06f4add95ca2b1c56e838111422b7a7fbc501026503162f291ab018a4c427dec0570e313e269b1925c9e7751f45b48a4f06fa2d12149c59b05250d761ae908c9d030e049c14e219c4231e410b8aa09c43087c9e841bd830a08a40de4db789ea4e5a4b2c737069e25926b0c3c10a1a354696091730ba1042e24391fd0216060a673c02f22590a9e01593b8854b08e489f82a7054a03344b04227844e55948724ccb86a60992561c20f011e06ca074c0e90b8a2b0a1cbc057072d215e42b888a96772cec59ecb6517122cf497f8b96967752145af8b3b16d64bfc5b740e583a6039265fc05b23ee50825edd04b06c52f4e2b19436975f3b142498f2a972741b488c4ac38b86329a51fd21315bd25a65d688a11751224665692fb17d917665e98cbf0b8232ea1b0c05708d22b0c02b846906c1150e33e920e890b3d0c7c48fa527f2390a1e8d0352bd228fa1e1c05708d241f21d6c5550909089e2b785772089027e71080ff1d01015e113958f013e0f449df93bd0c2636d46db8557013e05fc674815f01aa35441558057049e3582113c09f0406089c0c0426b878648fa123cc23250e30320b5c9691e0d045e53992da816f0ae401440a582f6410204fc0b708c2027c05292470d65029690f809f88c2091c1138181022e029404f854307d1045e12380b7044e06040a6818508c254e4233945d04d648fc08b88911ae217641748edd24a2141208bc0b7044e0604123818504d648fc16c81b528ba11a428f8b39224a052c1b291e9254e594422c84612a72119c08b801307ce2f6ca84816b00fe2e4c49b8fb1075a29cc95d9095082e2ebc79d8c2f1dc52e4e953815f17264d6a5edc6d50dfe4f9c9a18bc70a092e4e346950925b605ac1d6c3a71d49045e05b8227048e0614135923f05b206d4a2e84690a3e2ce489292a72ca21184a9c846702be03541f4914d11961504a8480611dc6332c0b58fbd075a520467289371f6229cc08b8b9284d72ce489280b7044e0604123814b030a0d948f4845908c254e42338469076a0bc416683bb06323f2413583e719ce3ef449b8fb114e64aec84a84170b7e2f6c618825117f93ef6346815f25b64d6a673d0330cc509ae05b846708c206141b28247044e060459c82ab059a0eec8f4953905e23f24135814b076a0c6489292a72ca21a340d6815f01aa0fa48a685530a82150c77188cb2826018449b8a7319ce2e4a135c46901aa42046728fbc816f091c83f846108ce089c7fb91b91672493489891e7005214f4178826b0c26391c49280b6a0ff06147fbc24720fe3fda90fc24720ff05ec11380e7208306fc1044ff7844e49f27d0c68b19c93d3e2ae929327dd091e11382470406061ca2d84611a0f491c9df436d8d6641fc3314247848e257c113826d0309091e0738247044e09b40c091e9029e0db491f45ab8ace1aac2d58d0686db0b640da8395077a0f141b69377185e1d3c1f38ccb0bf61b3c6d2829d20a12ce62308d5e848f089c12381fb04da47a2539d4d71fba09f413b94c718b1091e11380e704120bc44d0814b04da03b412782ab08d20354233846108b2091c85b9573243e241c9e94247844e08240a682f11342098c1ca814b000e09b415c824f08d2091c539856727ce)) (q (ReplayFast.packedGroup 6 0x3a742fc804321b12d5e87e8bcd2486339c87c82a31e2a400c2ae82b31f1e10548018b5721ea3a740b3802d20da436482183dd0086301483382e1092644048a6863100220054243934f04c52f360af82a31e2a43f46ec84151d3a2f348a9817d02f6357c29e855320060acc83690430383011c0e0826c979b0a8c78a8e9d19ce400c159855d21f23e3c6739003004e057c83690d920860f74021848f21ea301483382e10d0a4d0490b8e75179a021c3af4c0580ca04445e6d003045a3e3c8448e7501ea4bc25abc48f21f12cbe29686f50a1d0a8e87e80ed165e0b2c1514b2f83b243f2080c10302024fd2534c41506c2015c2348a6890b74fcc69a41998d8e066205acd91016919be3a9885a81c71cb43374047808e038a52ed1450c6f148431b44e584262972220c07d09c90b5e16b844095bb087c2908a4100ae48322d3d521078900f601e85a688c7118c7f441cd8846073248fc56720d5238e1c088e28a9315245e648ed859a4d4242dc6cd2b0516ce0f39272888f0864263919e87f3030c0c983f915861e8c4168855088e1c3c42d442595ba4df21f3c70713962cbc4ec42d3841a083c10889b6859f24ac11080a4857f0874966913085630ac43a5874119790ac663d873d18fd09768f78fd50b6503ae6c184d90a961ebc24480eb128905b616680288213391408480431f1504267d3825d1e8a156415f8ec702da3ea408482b11f4e0afc763816d1f5204241b28f9d030a1acc219912a85633b1c1588415057a3d8415685f91f3909760b682d31f51042608482d31e890426166855902120ac47c58777055a59b47b0416d9f4e05b41678f7f243609747a242cf9f4e0afc7638555004e3e2c2128f9c82db3e9c15582c51e8a0b3c7bf8f9d02da0f9a212c27f0d3605b48fc42cf980a09767c5855504b90afe7d382d105963d1401b82b101da109469d82cf1f223d847d482af231e1edc3e6963285633e9c30c8fa911da3b1c1588f61057e3d141598b5691db11a41588f61006e10d447642b18c323ea472286011f4e0ac476382d11e8a0abc48f42b18c323ea47d382b116ae30161278f44980310846af4b579c8a180448fc8431f1509761b281090eee0aac12e477784fa010c01582a7225a1ddc9fc8843042a1edc3a193df2c5517e60b68279054d097615784b11ec104267ac810904ee15c4020802b22661edc8a4825d0f7e1dec8b18f8b07ce4fe442183f5040e247c73c41098556042476382b3055a3ea42fc8f6082130aac5ab81091f512d5e07682ab055e34ec7b048db8646016a0d2c50f0a12109c85b88db25820692365c4171f1907ce0fd81f303b5109603a84248bef17dc36547598eb24e5a513cb57060506660cc933c8f07363c2808c968c4f306c1dd8aee861f1b141879336890b044c90b447580ae007c51343e79c8a47dc7c543cf85de0ae418143ad80ae0c02113cae3077606149a182272982593a113c18500ae0c0416c8ae305720eec12783e7059a0aac14e8221232a34c431f8365035a057c3468697174e35d4a2e8db10ace10c430e846d07d213d4009840d075a089c1e78fb1090a11d48b343cfa24a15741e79167225a1edc3dc87cd0ec611d43138f47294e3af2313d06d2cd6390223ac3290c4e40b21e7d1251c9224dca5387d30f06342c20b80ff065238ea1d6c3cf1686305c60d8c0d0b7e3ec2113d12518023014113848f1d763d0c7988f3708ea38ca113d0991f8e089c1d68ffe980b4d147298ff3201a300e2aa91f8980353cc805848f1e81189e1948627091e53cc6d58ef48c4f3bcc6d5909087cf015caee43cf879e31146058c29187630c4a169448879f511c3608c03180230241198c04853b3f840c2826b87723f841da964f029605349538221232a067c1359573053a0ecc393934304d2189a14ec26b04423f848ca964f076a05341e7934304d248fc172829b26c63692135c3b500ae0c0ca84905f1fc20ed4b27814b254e08848ca819f0eaa07241d9923f04d60a741f38f6aa05f53945cc4fe19fc204b4095817b12c203341da923e9fc30ed40144f4f80ae007cad4412f820604ba77dc05707353a0e749832b1ced2fde5fb8ed286b716941ad45c98b3646942e44dab805e36a613891ce8a3f0b3428f4ce7882a357a665c49d242d2f4e09081231591055e9a1946902ad2cd6280939b0cbe5494888485f8e5a1c9438e8011002a28ca342c7250e3a24fc665466f8e3a0d3c0e445d587f249ec8da92288b4327b44ed89e913d6278c4f290c113c10dce3a583c706e619bc9d8893c8ac347bc7ea92e089630b8491f4481840202d4953443f966a0fa221cc68509610a6e00e801305361c22215c55d20d910a62b095e50b4236949eb435b8ac601a621485d480b701a4817824f1fc2016c1378e8280b7420c034902f214a15c41278fe100b6429c2ae84390f721d8c3df877b0f6e458c84d8e8328ee1ca202dc4390f7e1dec034902f049e3f84741802b00820d6c06a805a86b73a0c1678efb087e093c7f08dab1b52420c8528f4f10850b3e2198619059e0d6c9c78037085650543088501019d10e685284810556217c77d80ed0872428242fc481049e3f8415990a7055618648d5443f8556093c7f0843f1df60ab41599059214e17e6219858d8c322f4a21fc2ab049e3f840768d3b20b20abc21f90a68903093c7f0918f1d05) (q (ReplayFast.packedGroup 6 0x34d62328ae29a5f535c4d58fdd1fa64c64084805b091e0ca48074d23844e197a261c2a9098523b60bd80288eb3140432f82210eb2117447691b91a43342c25d8c95182231d4648864d2af1342e5028ca918fa329432995789253140432f43a3874624a2683c7310d9a258a67ac73d255933a6024895299cf0bc40144cbf8dde1cc265ec5990b3641942478f5c98ff1f0c3304907920e40fa605c3b7060523467cd8ec105663cf2196c32d11a20424604c32900b5234619588d0910b220444287cd0f82529c82e8e71231e3f0a1d0c191074130166e6802b1ad918ee1a5863a84733af475d82711d89025604a823881d7025407540e5812a03925e6c09529910b3e04a82ce887f025421f40ab812a02aa240c095090110a604a84288873025421c4561812a15825d7c0951f11259604a8964814b0254052426d812a09b20aac09502a92e4e04a8ea496af02548af44b5812a12d25a4c0951ff5073604a81cc966f025459b47e9812a1fa2547c0951691247e04a891e840b02541024a53812a40aa524c0952929074604a81d094630254771497d812a36f22d4c0950b51258e04a94ba92bb025470046d5812a1b524adc09525c1256604a8edc92a702547b14945812a3692499c0951f9124ae04a8d36925302546974049812a012211bc095046d225e04a8962907302544ae47e3812a256a038c09500e11f0e04a89588f5702544a94007812a001a3cac09512891d9604a88968ebf02544994737812a24aa398c0950e6d082604a82088c6b0254773421384264d7c8de92748bff02542ff86348db70c8c1978f6e8ccb0cc408440d3812a533400e80d28c7b004c8ad461f8c3e0a744cf83c48c3f267c1df45fd853a0efa2fcc21b0bc6030c819893c8b731c947a945ab951601545b4459582fa0e6a2bbc20f04222a2c02b8a0e8ae702541108cf48a9f06b409094d114e114de2ca86e6862b0254a17426b862a09ac1ca44c3812a1b6c32f44a38c3e2dfa07ec0fd00d1127e39193d90986508223fc03b2915109e6ff8f6d1fcd0f4e3d58844854317cc2fe42039462049452441f58d2604220bfc3df00ce1d9204ac20303ea0f4c04a805705420604180845f1a0d02563988203096e02540bf8fc127864f346da8ce904ee294a169c2d32b1a4be2022c427008906de2b88041036d0fae25e84c916490f6e234805714ad0c4613b897c80d3169430c806885bf010c65f42a38b3249b211cc3511f9107062f282de82271d0cb414101867e0cf41b2933e816b486490740618c6651fa006c415001a357c76b4045a4560fa400980152319003603d84151e1e003476292471e56011403092471e560cac77c8113020a00ec9268b57104204d490b85411af61ebc70a40619e1e157403080431c5901867878f1d016a0fdc9268e2d0a7e00ac12587b70f9a458c1f887c307ea110c29a9173081e3bb403095df052102d624e849f1e2e47f42a0924c808b0f742ae823d045a01ec2da8415055616e473d80a722e647d47708443074e15dc0228ef90c4a153a006cf1d00f63c3c20a8e2d008600c42ae823d0b6a4ae4782800d10321df43e082f7126e02d4053c2ab0c7a39ea006c55d00f63c3c20a8e2d00864ae41fb85b5014e15b429b85770ae600341f8849d093e128c78b92171df20ca407a81010fc60c441a487f1025320a420d41018062045411e87b704962ebc73d85671a99003678785771dc238b402192b91e0a00c411e83f708860fac8b98e7b2bbe00343db80b59036092c79583290ace3be41f48633002a5072006d1731dda3c3c2bb8ee10a6e15b429a87cd10720a440068061081e103429f854b099e0fa423f8011002a3c5c134934f090d029e0b3804300620f742ae823d1a4234942da942307ea110c24e849f094645cc78b8e7b1dda485c2cd8ef9065203d4125875f0f6e1efc06184dd0f2a1e5c107812880f716d420a82a3082e040411e80a7016a07041558e7b00f63b14716802b04723c1419782790f0a1efc3bd8d651e1d08e611c8d2307b63cac8a686ff23c6004c9a18a8f0b550f6e03d8ec509263c7203dce2d1a4600ec923915303ae3c74795853f1e1e48ec03d804327ca3c14921817d125107061518417016a029c080855d047a08b42cc83df082a0f6c762803b248e454c78e8f2b0a7a15047168f0f0056010c2fc8f0517261edc8a486651df218943d985771dc238b42ae8f1d0bf23c14691924302fa05ec0e04665820a1994a0e8341126e505c7704b938aba092c5abc32b03ae208477c43db9a4608f420a8f1d09263cac8a68011002a38b4787816700860a9c95c93dd1e0a0f6c2478f1687b7159c31893e71fb64d3c26d8f630a5a1bd4b2686ab0eb507660ec82cb07b502d620a8073014f443415184171e46380c20a8b571d62029c0af80e4814f0a8c20a8b57248e446c2da8101047a105c7918b930aba03b4836904921d6010c9d390c9014e123488240a7806e041c1f4853d0a8253048fe80b5269e029c6c58268972703b41558d3b17252d5e15184171e4600dc20a8f9f07d2159c249911a8ad703b4b1a4101882a04046af901882030a8c20b8b57006e10542b58d9103aa040409b456b854615ac6898f408ad7105c5ab8875179a15ac809849320412f3620b8b57006e48925abcd131dad0a8e1518ce720050a8e5ab82a31e2a157415990b521f2) (ReplayFast.packedGroup 6 0x34240348ce08163027407d8d131a3901a607d809d1a4a09f407d809d1a4a03f40348d270ab634643488d112842458418c409d80d203f428b8037086a02746af83e90aa658f4b1f96450162123434884931aae35146968d3d01d608b4015827d29f215bc0218d410c920a8a058c5171a9637d467b8d6f05aa36fa04ec0ed01fa0274168848d1be901c607280b102f605f403842d1813a0b5c07e862305a201a428b8557091a37f46b78dbf045a010c2b7926d0b3237bc2168dd085af03f42468cf6813b02748b193fd0a2a33c46f487231b75027616880fd0a2a14443db884f27fa378c6788de91ad21a448c784cd0556057c04e42d5a8ce58ba164d63b103904c615c84b081f70b2415580fb00d203f46e48e111bfa340434893f9049e35da07dc2c9055603f4098848d01f636ec6788de51bd2344c34893f91ad104c66df8df519ee361440c87c10582093c6b740fb8a2e04c416a80fb283e207c42841318a2e33ac67f8cfb1b0a0114409947319dd03ee249855b0a2e1454288802705aa507ca0c80fb103a192c40884cd009a0fc469e803b02610b5628b851505aa1edc8b196291b7201146e141318ab6145c28a8511082e507ca0c91650c9613340af877f026206b46bf42d585aa375470284210582357c6b942d5886201146af8ddb0582359a164c06901fa0b246fe8dc91c2234046c285570d22458c43c942104fa486c6bb42c981fa145c28a82c91b8e37d467f804307e2204c40f941f1bb61084b22848d249a37a49158e04859303f4164869105aa03f42888493091a34f46dd8dc3020e10c402291531abe36e42a08d63082e121c1598bc10a322f0a16ac2c90d22156c28b85150a2236142b788151026458c429881f10f21334a0f858f092612340af921b05aa09f4678828919c50b566b38d73008a35a2164cdbf19ee361440c87c1243635bc160c2b3231d01b628b851108d20b2422b8465195a024451240698ac60b3407e843300da01a4160406d886601b46df849328e234f2036c5170a2a01b46c283f1008633fa036c4331026458c40f887900da0b5c16a858d1b390b562b782d485af16346cb42d58aae158c348858909261804a3894371a650b066e8849328e2350215ec467264108d630c82bc81fb0b0470b82351bbe0b3407e4235846a34a41608e1705ae383211ac2351af214540178d031b96384c13e8d852a0e206440987c1103e463c04884008593145c288846508ae0b345e24235846a11446af42358582385c16486190aca01a416a8d29046a119ca5742358a2e144c2888cc7178a08d465685d70126546459042358a2e14445e28513198e159411a843708c20f4451281a1011a2c82160cdcb1a060b046bc848305a234a2241c5170a2a010c1f88813103e0b046bc941f1802377a18cc5170a2a58a2160cd03005615742418d29006e384c13e83190f6e44b407682c08633384c28b83188907384c1598d030a2e463c3db8319a2c650946e542c1855e367c1608e0c861320b442a84490e1e1352167c3090d761fca0cec6c12b1503a69c3921301d101de0ce81d700ed0a9618c8de1063506666f5848280ef01dc0ce810b04425944b2792a71072053c0a686ff07721c0437986fb172606141b292a71abe449402b83952a12256c1528fb1126e29cc513907f25760a1c4508417186e066460342a582be34bc9ad419d833a00eca2e419d833a01dc11083e9229a14f42a0856324320ee4a2e920f063e00a43ac80a4833b088402b812b0ef101de27584b3025604b4926853f054a067403b82cf005113ae085850528ba13ac110924d0a7e2a0489788ed041113ae08585050442015c00f83bf033e076c095812d2b362b2c10444b382161414a2e410b88ba088469a83b5096636dc27a81a10e3a1c6c3ab84552b2213ac8be810b00f2103c2a285d5025604b47a78759915e11322eac4b31a6a068427a822128c1042e25981a109ea36dc38d84eb2b2211543ab845d044208244d0892b072a042c2a5854123664934a4d44b38baa589c25945d5896608842ea81d72406421429845d5aca212ce25981d7254e12cc0eb81850966140423281d71a4608840e8814d038e268402b83950eae31ba259ccd708aa088429887392c422ca469a83b500ae11742328501253a1d64280865f145e12cc2ea8b4a89671404259838306fe2dda517c501140a342c5d28e6709651d6628096210cbe1174232929d2a4a2cd4517911d219a1d642df837b06fe2e822eacc3b188a30c42ea8a06945f2814280865f2a4a2cd488e84bb0b7e30d2259c5010cbe12cc280865f166a44443288d0b199a28bc2fc8cde99af1194b108cc5199f088402b812b025a335a594c05708ca08845949621198a04ac0968ccf19af47840524ccf88ba140459496212882375c32f90cc998b49fcb274b298442015c00f81d71652232e008801911952ca60eb8fa30a0211940eb8d351a4611741da82210402053c5c98cc5058a2ca2662c2010a0211940eb8d2300ae1d5c0c28c6f8d5a54246b88c1f879e0c02594c3950c260cb45944a2b9d6640748fb90ec896734841eb8809100620d443b84b30976307c5158cd7198a2b846674c1faa4647cc2df8c6e8967307ca9284b2983f28bc66f8cd915c23332594ca05183e12ec5944793927a553ca27403180621e4c1254d4d843657b269bc1d72735)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30143ba832d22c62abc24290be80e73de40398f7d0c32147a039cf7900e6344c79a40739ef210c436f80731d7d1b7e7bd8555056638e47bd8f751eee1b7c3bb46ed8dee1f0a36fc69127f11abe33382d68bfb17f41e245fb8d520b5432b86590bf519ae33581e511e119ae726949d1c650626357818889b70d9426d46498dda1bd43984373a5a22fea189c313160e0dcc58d866b29090dce23286de86271b7c1b98b19062612fc32446df86e62c6418984bb163a19ac1898373163219b43468acf1ece41d4453880b160e19ac49e95db0dbe2742335c313159e0e0c578437386260dcc58d8b070cd6520c51d437388ca2c1c37d866b29260c4c3a38a3b07160f644038887101220d44e88455162e030c24e890112062c7438585e32712311ca29944f1a9a16642be85810e46019c9a7881310222c0440f87b529720dca37dc31308d22c7402b8a3b0d1a1c442338b1b2996219444f8acf0df6044a388c05714760c4c44988692996119c58d46df80ae28ea189cb070e220c4c51d86df290a0e1c56747118dbe1cd4189cb1f0dbe2c1c94d831316311b7e58d8465163e2c6c36f8a3b160e2b3c1c3846713a2015422a870b93a22c743a592a9162d1b7e58386df08ca4a6c58c8b1d0e96015c4e8821b159e178ca188b0106de55f4a2892a9100a09dca5e4701897e582237dcb1f071a18047b387130bc641d458b84cb08aa2c6a335c66b25362c7a335cb070df61d1c02b89d104360f6440488690cd62c6c26293928cd7119433546fb87122b3a335c66b29591b7e22a8b168cd7115402b89d1163a0d9449e8807110e2c5c9148ace8ccb0a5c181464988ca2c6a318d187196212e465b427584ea3efa311c2b90d2d17d649f94c08407023c51c40b3acaa18c4a804037859600da037cbd3040500de3aa845f08d223bc8ae8d0d006e34ec29e94c3016609a40378a268bab00dc6e045d38cfe4c4a2dcc7471a99163616a865e8ae71854398456582b2391a2b1c7312c82292228acebb1e86105c79c431fa7c6405218ec30700b501c60198070847711a400f83bf0b7252aa0f2c32f0cc9058610e874500aa132c1c695a726fa4c2c38b81e903ca058209cca0515ee12fc57a40d3a01216c49e940b9827218cc37b86fd0dde159c05c823b063a0054069423b8c66198411d959312ad04e637e8633076e0c7c00a80b901a711848a640b98dee18cc05c831b0dde159c06989570cc1034e09c863301720c7c00a831b0ace1bdc28a823b0bf617d40698661229a267c22e822a874f42e42478f7886ab42f42478f7c85ff291451c837f146904e631980b9063e005433540b98172005433580b9002a0e9c2b386ef047604e416a914d06aa42c209cc633076e159c11d8a7c81730edc2b38633047602e453e80b90c660c741db83a70ace534c37f86f70dde08ec4ab82d51ed21a9c1ab904b027210843d7967b05fd02e6319831d0ace1bfc37b86ef047617b44ab80b91ed1145e49f82668a2b18cc16793088a271e2cb04451188d2007c2f644eba29a00549f344db877600a2266cba9250e2eb2167c6ef0776195c32c9045036a251401441b585b206d42fd403181ee00c2030c061059d0dce030837280c7018403144b380c21b7a258c06123b9120e030930e886f01848b4442d80c21e42200c06127690ffe030879687e3018443841ed80c207b21e8c0610ee10c66030887285af018443742d58dee32fa168c04904d10b260a785728583131c1be948485470b2c014406986964c4a030c0690ace457403041e393e62f0207ec59b150903ee48e83c481d7482c09940e583960822058c4f5034208940ed406181ca01840348567016210c48a68013002e03ec07583f701fa07ac0f1823588aa13d420641e380d218fc388870b0a2a144466a86e525b2078a0f5c4392caa4ffa0f1c5150a2232bc661841908ae16fc66840fd8dfe01a2075c0690dfe01a428b85130a2a03f432d93ff0c5e10e4a14942701d503f628b85130a2a595407e80eb0a0903f603481a126862f1a07dc43100d2453400a8fdb09f62e9a058c061035a02c40348d4f01f635cc90d83bb174e37942478dee81f700b407d80fd19f6370c18c88190f82463c70240fd855a0acc6cc82351c1103ee20a8433084238246ea82b3080201b68bf8d7e80c302c40308415084210c40368dd50802207440883191b8501b62188cfa80c31c540f181eb0e16357c892806119c634f46a98d2d0632010c13e85590ade20648b1877d0f8221e402e8dcd2a7a163a030c0b101f6357c03485670a2a14440308d631ade123c18c81671ad220546b988530dfe13343468d5c80c301a40368819063201846e1406d80d2453400a80110efa01b46fa848f02ce37a43948e051fb64f9c26d8d8d165e4d3c4a9406d8f821df413e82c1231e0aac0368dc91bfa059c9ec406d80d201b437e85d281f701a467d80618ace1bfc030850f174e11546b040eb88aa3302072c0b100d2145c289851101ca491c210843108ba11446638cc325224d3ca358c6d18ae36841838c2a81cb01a49e29247082a1084072881910261f0440f84011bb633bc6ee82c1049e359a072cd85063233fa058c069016234149e292471a4e10542108d151a22349416483fe816334746898ce1224634946848d111a3209f46c281671a864f6204ec2cd240901a607d809d0162) (ReplayFast.packedGroup 6 0x5ac9ac82211a72001c1ca895e830f04ac4d1812d1366247482285ed059a10ac155815f055d05ae4d9845f1366115ca46812b137217b421589a300ae0b344d9861b112e3f8459b812d003e074cacd891d208a075c155810b0442057c0c384c31aea05ac804935b1f663f2c30892f512723bda0b5d00902d526e630a89b380ae268c095812d02160c0406682ef0542015c2f689a3025604b400f80ad0602033407284212b35268e15c85ec91db2494031442b858a17b2157c65f19ca2e5480b8eaf222e10ac82342ad93460ab415782b31dd517b6476812b025a088491f80cd0bd921c63928870927f1084a31840e9273009c98c8a2a924f1084926421f843e087450d40afa70a02bc03146b7a4321ada48ec5f30e11240e0228e64846f0b9c02482368b5f0e1c2d749018e2251320b0c58702c102560fc80948eb319ec35a448180ae1202353c74b0eb115de10685768bef159c35345cf8b9e17da47ec95d0aa1172611885c891e31cb44d948d794661cc214fd5cf053d12ce30284b281b7023c06d45af842e16ba1aec36506b90d5e3a78d5a83fb16a40fe43338862249a052c17d014907260e4835707550c9e19383331e6509d613d8274864b042402d83250659226e5d589fa8df71bec3c547bd8f2227d404989d68df71e4404989ee8bab1ef45ce86fb16ea1ef45ce88d7113617540858a59042e2e844778ba491372dd43de8b9d0a022b6410888d717421d2c89b880911361f644f548ef8b7e236e83d959e91af1ef42328b9c8043235c9af81e70042218a468c74d243a21b440585211a3d1ef69438b7487a70f4c24b45d58baa2e9456c87bd1137119c2ea47bd97422dd44f592cf0df711745c145d59b122dd22a7ca8b0a9e4a1c550454f9e761bec55385d506262a2c57d88090f5220143f384672c2a29c41e283c10a9e4dbc329833b153e0c14a7445d59e76226c2ea87bd1545226e37d8aa70baa2a8c44d8a8b149e119c4dc821b127a24ec4018aa510ee1d5c6db94e5153d226e54583c70baa2a8c37d8aa70e7a18fc3258aa50eae119c4dc845504362a6c2f1844f127a5144ae58801113612ca227c365089d227612986229137199c35647f5862604cc44e47bd8bc6115454d46fb91361ef454483b70df51ef63de87f511370eec37d47f595420c4c0c885d515461d242a790928f7b119c4dc831303221754551854f15161d2c6c346fb9e7617545518a8b0e960f5c40488690606119c5508e21224d17b60df82088bab3cec2328aa115164484404886915161194550874d08d226e410d84028a6b19f4b1c87552c1630bc32c85ed0e610e9e23283a700622e0c5bf84c51bd90e9e6af80310df61bc4014863105e605621c7d0ad0d2242ba018c5d5006235ac33c8e0f0d66491c44d8dcf030a220c1d3806280631acc9238d5f224a061434688511136533c47c80630de2236c1c78031065e23448d4438f9f3243948898eab008656b495c4031a7762034a7c85590a6a1ef474a90e71e163e0c86e92971a7e1fd40b285c1071e2a84961803091b71d9c80a8ff520263954ad691f8914f3e149fc8f9e913b153c039489b974e4e34275487387360e5411493f690e3038ca55481f8b7e33d2409c21b042a2a522f8c211043627322b1ca4506fa2c4a156cf25055a41ba227d5b9110619fc9ce42ed86a20bb410442fd8e4a3ed459b835e819f55845a440258896158a000c025000211448a6400185fa000476d802b1c61000617e80010056033c768802b091a3b4a067c00100560bf48928455004a041ca8480cf008a3b52067c45108ae11640674001a24a0bf434695091c520004065c48d1c4d00060838e1b0abe38b422180251c4a00048b18879284224e4065844f008a4caa17ec443004e00bc72e8e5908ae0bf472a8e4f1cb60004409881f283e39442468e53008a395a2a3c17b02fa08221b6c53d0a8e19ec1b645ef8be617bc2f894072ac521be71c85ff86521e5c73b44898bfe12223cad5130f29214e32087b290a3186417e484f8e825924a7248399562018a40ac5470a82099c89e46078e26181a3f9c73b113a1b923f1c7c31b611ed6396844e8f2f18cc05c86628f23023c04889ca8f170c4c92089ca8c4304cc669807287ff2b74b2f8b0e857704cc0394207826652649bf807282db197ca92810881b3352491b40639d16430c6d7816d218a00a415587910c0a180c85582bb1e021e2c013856f00860f742aa822d231e081c9fc91f70f6e035c06c91630e4619b40a18063114a0c649c085970c410aee855804307ba05b401482ab218a36bc04182c705763f9c82d802b231e081c8fb859b0f6e08548b184dd284a1c8c061814307fd1e4601482ab2156210c3c546418cd21aec320873b05ae226a3c5c2c51fcd1de67418e4c81cb06fc0724771a3624da420695cf1fb208223acc7470e82337a39ac33503ca0bda394ccc91b662fc20c4c1892119184603d911887571cc41d587e28baf4024a608bc88b4738c413e8f2a88670ae45d7435b855e23f217ec2cd08660d6c15e82fd02da0b3468785a30866175c308871780ae1c56a08839a8e230cc446d470b87960f1c1e48c488df7357c72346f594b6295c2df8a4e8dbf0304070926125f90a6618182990601147e348807b27090bde86690d11d260bdc6898fee85ef01cc8638167215e010c11e827d05ee)) (q (ReplayFast.packedGroup 6 0x175433684bb07b627a41078b4f0ca22dcc1bf940282f312645c88179173612e4ad9417982f22dcca188b5906ce2d3a0bcd62102f22d3a258c6bd1a7d05e65b9812507b627a422a845d17162e041fc808f173205e427991bb1746200ca784499896208a45b985031746149c6f9846f23720d94a788b4f100a0494329883f0931149e5b985d50a4e0dfc5a745278a4e0f6c4f484b116e6140c5d194f110121ea40bc808f08ba2e02293c125169d140e94d84b1045226645cc819307b627a44c88b81011e2dcc2ea8b4f0e8e0dfc98f44b1973656cc5cd84c509534a6c2ea43db96e6015c23394e107b612a403143db87b60df45a744a986ca015c2338b9b2242202443494e10a4d12262f1874926a91206052964e88d72c8c59384b91649089e05282268857064436084b0885311ac1598eee87a715c42b7903c875f02bc1ccc6b30ba90e262ae8e6a868f0b340148389068e1be45744389859a0eba1a3c6fd08d20b342144331979e09ec13c8e2c865b00347944327820a4dd40528136864b0c0c185c46706162f2a18ec5db18410c2e9438bba840b0ba4102430784fe09dc1a442ed8f161bec44d42db865a0c941988326854b3f3c62c428b8f2a1222140c20f011e207a0ebc3890b0e24ec1ec87132809070e22a85f9171906ce4059288833f1dcc99a82dc833b1cfc2d9936a833726540f49252823b07a44ca40bb859e1d3c28186ad11be4862055c3d30365012608e805701760c0c22f8049021602ac6508221090224ac4d0922712ea049e1ca8062823b070c02440bb85960122055c049006e042c0558c97053a31840248c9f182a04743fb88ad15c60eec0568ca3087a31e2055c4cf053a0124052822100ae007c095964f254e4ea423a80a3077e1d3c3c19519208a18d403a967280b702940c24049814a08840858049182a016c42e87fd01560a74630811d192e06843b484f909f6328c32980ba823b465c9a983052466313a055c10b0155016e085805b01570e64650405b8216016c65183b918c20124052872f021613ec08e8c9680b7042c60a8049014a088436e865300b6071c055829d18c2047464b84f9017702ec9a1819b13061b749a1810b18f20a7460a865300920884647812718c230546278d31060e556c77887eb01fe3eaa0cdc10b038e30548408221024f2fcc02389a0817713e405d411d913254d4647846f1be502ee085829d18c2305405d82a5189d02ee0528221232902ae02d810b182a1b740248057142e02941108ca10cbe02ac27c8c7901762ee41da8c61068e4cbc62740bb8ca602442e28f092a3e079490388b48157042c6508c15192e1afc8f980ab244e323c33688e48157012405282211305016e0858c150ca61b7402480a50442076c3b4818b033e325c0ce8b7109aa318444c846f191e37cc650865f07064332024c10b014a088460a84a91946194c02481db0ed2066c0cf8c97033a318402d80ab0722328447b88b70ffe54d4237890681570c7460a405b86ca197c1c8805b189d012608584a9182a0d940528221038e012432f9343053a0e4463083bf189e34c45b8830705a20b1416680ab2c9e3ec40a580ff00b613e463c40ab9dbe3be41388eca80b7325c7ed842a8093042c60a84a91946194c0528109024e04740e3836500ae08842f684f918f21a1c1c8814f1342328405d81d700b60ca435b825300923184360830b11ee22cc45687cb23820b9c5b88a1712f625fc5f187730bd2179c140828305b6013c2c2828b2429012602483b50ba202ac17694328d6f328460a865306ca34e422692270cce57dc3f985c50d822ee41da8c6083af042c2f684f90d0e0e4463c84a91946015c50b86b7076a075a35bc5ed09f21a1c254810b07223284ac08c151946194c1b28c6122fa1b0447b88b3113e35d4913913e8d0f042c60a84a91946194c6278395053a3184152c307054a016a2f6c10b182a12a4651865306ca325c2f68c4f072a0a7463083070ff2016c64795851be517b608584a91946325c35f8b71182a194c1b28391194223dc45988ad0fce1fdc2f68305232e0ce4630823f076a2ee22f6c10b0952328c64b86bf0722328447b88b70ffe08840e389a1029e17b41da8c61113254d4647846f1ae917b61df923f05ce0b8c7e294aa895312a42a4c50309f601da254c3b907760294110805703b607ec2a486f70dfa1bbc167957b095241141ca8155144d152611080a503b6066c3b4810b182a015c2a4431d989e557c18e454987762ee45b89045060608fc3a885f3112e093c79f442b9be61fe46474077877601da1ccc68d056b029466242af814a51720ebc1d70122171436e83c5021640a460a86e9116a1f5c15a8b7083bf21343c684ab03d2077a0ebc6dd1772042c1e241bf94f20e640314187877a1adc1e2416b8ade15c481d412da00a09f474f412b80ae007c46540a58bda0ae402b85ed044204b40958fe102d602940c38f4d003e03946a4959b0a7a249a0c3c1fb019a22bc2a48932814b333c0b5812b025a0294457853d08be49320b5c9b303ae06fc0b5818725361d5402b812b0442007c48e82af293e4c54a848a52855f115c3aa872723de117c0bd8a8e830f06fc7f081d7025605ac9ac842b00ae042c00f8187055e2494343949f0e4a11347234687890e152c2a086871c8d247661f8cda855f06fc7f081d70256) (ReplayFast.packedGroup 6 0x3a69a7839281a7131c9c340c5868e031413e80ed01d2002c233805701a60bc446440e9847a0acc70f81311c39034e00b80af20be542435980ef01ce03b4062827104f6002c22c846700ae1c54065854f01a64b14aed8beb100247046d98cad098232aa065c27104fa08f40658eb31cde168c04a8417041243c474f40cb8196082404a89371cd2105c24689031cc5032e07480cb082e123474b90f11d4503a6220942b2656105c74d40af847a02ba06ad34f072e339c2b240c5847a002c00b8459068e119c02b846901da02bc359950920be0d9406280d3065a105c159830b05e21c5406a83c317ca321c9a7825118a10356233805708d2228455d8bf11992337410b956725f9034e233805708d2153c2638cb4818b002c22c846700ae03142a780d323b2178c2638cac81a7015c233854f098e31e2062c01720be542435980ed001611641a3846700ae170c2df832d082e034c06a8749018a297c5df84c10a862ed2062c05705e21c545f480c51915035638a8ca281a70d9422c846700ae228406391d90e2a2afa063c5e30bca2fba057c00b1df6119c02b8e4719ce0564558400b9abe031c346800b1df61bc2005c0171abe031c346800b1df6109a005c347002e031c05780d500163aac88a90e50086442c15980ed1e39002e00b80c70d1a002c757869301a5002e1a38017018e02bc346846700ae035401580e92b5e0924ad590e92072002c349806301da0e5c8ba8f0b06820d2c9d280fe81d30d1c00b80c7015e1a3402b8efb00c62404349838503ca43a48fb836109b611fa057c68d1df602ba063cd5f002e0d1c06a80c722263ab4873901522f2425c9fc802b047e0b7a063c3471abe119c23480ed018e41340988ce502f2170c78340c781d2005c6af80c708ce05745d8846908ce0c2c82f950900c6015c2df87151581057600b80e920be54246af80c700c6119c02b846902ba33940bc871527825214a048b6882bb03a400b8d5f018e0ae400b82f100c61a1490780ef012a357c23380d515ce0d2c0ae837527a5057607381d1116903a600b8d5f018e034e77d8062818f0d940638398816716c4aff845a802f005c05982f10556159c22c846700ae11a406a86ff049e02e437b86ef12ba453433080110a2e0d740748393269e034a074c063299e391c2d840b3802e1bfc074805708ce005c6af845901aa1bbc9e9802902ba1aa48a688c9002602cc36a852681d3005c6af80ed068e1bfc4d48017068e03b46af86f70dfe00a40ae86a9229a004c21982ac802f005c07483c482bb119c02b86fa82af19f405940e985e20aac02b8467002e29042b3845908d2035412780e90a1e4f4c0ae94cf02ad0576355831482af119c02b846900622f240bc928511de421a074c2f10ace116423384690eb6196a00bc56708b2119c23480170eb603a4178865a81d3159c00b8d5d08ce491c1a3805726e2093c0748ab127fe591c21c4017974e453400b8015002203bc073856708b2119c02b81eb044650ac28282090f2e217c0ae81571aa20efa074c46708d2035446580e906161fcc139415788d20bc41da83150d56055a111d14d002a2ce40769247068e119c23480d5044651a445c88cb27a603a615580e8919742648bc48b981da491c8a68015044651a4a4d8567002e07ac0088b3901ce2534076949b08b2119c02b846905e216c418a866305524d0c35588152792391a45ac0d527a51d7626f90f1081a56643d782090032007446b447d842e0b0a202c5990ade0f742aa87b300860f748b2875d08fa565420248ad811e2bda44dc627011e27e244bc59b2a89217632f86f7123d15c601d857090b71c6c07d48338aba092a40fc01122991ff603292bd294d1fe693d883324951fce8e585bf24262efa3f5c05714d2153a3ebd0012036105c76a46298ca65454223432f8c523fb2191c32f06463dc2198c33112351e560318073091e124c85f478b852e17422b1c56315de28d41b88aec8ac7158c51c8367146d158e1be836b15fd0bfe8df82ff070a158a0e5c1cb17991e0e89d89c48ebf2aa425d8aac8e5f12f42648a288e0b47ec71f41b58e4e007c18080fb0cae06d43af46fd8fb222e237dd5031561196e4ae865a8df3086c10889d48d0f178c34346b78186178c8db8c46857f030c15f46878e861832332c30511b117b602a8e808363035c0d845e98a66224c9c445e78e0a1c3c30645b385aa0f022c2cb5710b515c605288208a4f4a4460c83bc85130a240528a508a0748d420744b1989e19dc647416d8dba05b224cc133167e01ca1edc6650d2d0de6052965085eb228456a42d185ce2684168417996e612640bc8a5709622d640a08b4f06d64e845cd83db13d2085409183790baa0bd41c98ad71a6e01ca258c499169e194c0bc8a5702460f6c4f4821516e61d049bc837d100a1f9c19d8305096217541cd955523222e42258c3db13d205e452b8499169e2dcc17a850315ad0bd61be865302464de440287e7067e200c43b88090f521d0417a951d125a237425845038a061d5c0bc8a5709322d3c5b99379100621dc3298db7205d140e24c8b4f02f2295c5cd844710da202c9bc8b7289330f6c1818ba3076e05e452b8b73169e0df45b9817914ae2e8c24c8ad702420f6c4f4821516ce584c918449987b64a820bccb7302f22b5c0859287173505e624c8b9102f2))) (q (q (ReplayFast.packedGroup 6 0x15046179055034900f606580a7007a0a540068391045201dc0d240cb814e0a540068391063630bc1e040a7852a00342b8839104420a749538b9280ef015c605403d80ee052c2408077002a00f203fd28707aa2b548bb89e680ef1d54006829507224d8201ec4310eaa0a540068571072242dc8a683e90d5a47a422b84650a7e038ca3a842e801b0a5402b801f055a02640068755086200f401d80a502f6454c144813722e2417c232850708ae14fc00e895b081e291a01ec29510a20ab402b801f0132003401e8037049e057c346912500ee3f7484b80a70de64a9c3aa839126260b842fa82f303a247a4367407780ae007c14a82ad013200343aa839108ae58b4232905f23d24a9c33d80771a924c4c17081d105e61b3a03bc2ad052a015c00f8099001a10c4123935b007a00dc12789370196289c176807f2a3201da065c6dd0776226c94388ad140100f6156829500ae007c04c800d086200f40529434807b0ab414a885100ae007c04c800d254e47a401b824f224a417cb1c803d0a82154c3aa84310722057c346845708ca143c110829d19d228c41df82f3014e4d6c1238fb119ca088c0659108814f3f747e994d714e647e201ec2ad052a214402b801f013200343aa8431006e1804127815f0d1a41448a983e92c72417c2a2845708ca4494008843f285201fc4ad823b0556045c9ad8ce5044608fc88488430079026635486ab0ace19243e182a926861542006c2950722417c06792a7035201141fb82950722417c0678431055a093c428836500ae057c3468099041608841148fdf08da449422180a70206004401f814d0e9e4c4c1f48553049603fc84a8247044608fc00684191056209c40588672afa449c60a400d8dba170c41984cd0f6e00349f6424b85b23f744708fd329ae47e42b783f304fa206417080970faa529c7ad400d8afe1784006945111350536218850e82074fec4ad40a780ae307a04cc2ad00ae307c14a839120be033c0c08d490a7a457414a839120be033c0c08d490ada14f40a682ad12b61d3c39c826300ae1a34428824f035210c4081846d08860bc41b2909501fe011489280a7062a425c1a38099049638cc72a848f1ca5092e1258968868f0424757848f1d4d092e12587b722c608b4adb8655047e14141f483dd07de1e2c75087b324ca128438585b70d7a120a18ad1091d55029e2218045044609f405390df00860fcc40c87c104960c2e2af838885e33f744708fd329ae425ca12881922c61f5443c942114e609f4098826303b2025c68b8f5a83530a541c8905f019e10c4156810300ae4a9c6954103852a417c1c880cf055a015c114875723d24a9c6748c1e81ff015c0bc82df13b62d0c5a2810b127a45dc56440cf8862093c428836500ae007c08a803b014a05f40bd9153051204dc8b880710f5614f42a9853f003a040c13482f108aa033c49f82d90352143436e80ff061605e45a3831513b617e45a2430b926e3ec418182b90556392443594a71f761f3420b87e481ff1b7416c830b126e3ec418182b905563924a53859b0f9a22042e5807b082e03fc096832b1f750c2e0bc830b062b2dac56689df16de0fe45b4430ba89220243d4883506160c54a7a87d913c90c5656989c915c22b42185c31306862df2178c46d039a10ba16fcee516990ab6a8484310ace0a5430a8727249a453411391e900261bfc5d3850f0a1a13bc22a86d4852b1acc2b3833284e72c4460b8c6318a21fec64c413f827a04fc3b64251832207b211fc23f04923e0424990e08493123c2468108847f3e0c874849121b9088e8cc900683fb002c18041eb8c964dea0aed08f275d03be10480e507520d8a076c4c70c51039e0fe923c81a759d42a740c78d261752062d56b195102be3898112801711840054099855659b470f40179db209f4794400b849e0314057800b002e0d1c23380572422015c1cb8a7901320eba062c01700ae1acc0748347002e002c05780c50d66093c1b2845908ce015c23480d31f62039c91f966d05b203bc55980ed2562119c45080c681db03b470f89a71cf609f402183dd0b0615fca2492b11db23f3440085e30bbe009c11880650fee509493688190faa003c187829481df119c7de40e784a603bc07386b306ca119c02b82ab05e2025434282090d5a1ce40ae83c31e5e07ac3058893111221a48e08cf925ce08646408db314d507ae1e180570bc63204063415d8316119c02b8469114205746688bf10e52332455d81430fbe085c8d0415d88ce031c95840d388b2119c02b846902f24adc84392851142295423e8b88818b005c06286b32a12417c7d68ae6818b03142ea815d04450316057800b002e0d1c23380570d1a4e149088396815f002c2338057015e116c057800b002e119c02b84690d66542482f8179018a4adc2df87172509031600b86b300ae03a2057c0af018a07ac11f9655049e034c0768937082e3eec022900881a707ac11f95ff03e2005c2a186b30016119c234809505e2034c3f5423f82ba07ae0f5822388ce015c558800a83d70314005801708ce015c23486b32a12417c55985bf0e2e035655b94e6818b002c233805711f2031490d80570a9e002c00b846708d203542a180d2818b015c233800b018a23e20aecd5f01a903169a78057002e03141c986b2818b0b1406a40af802e015c05786b3018a) (ReplayFast.packedGroup 6 0x334c06982d323aa20243ec85630bf228f40918af281671bfc115874f0a6207bc16780b90d9e0aac0f895ff09d615ac05b80b30d1a09a428a88a70e0909a637f822b2c420e4c018425d88ba08ae00a885104560dfc134836d0d920a64210825c8457198405b8015059e1d3c3778945030a07f4115873101a211448a6801110be0824123895b0d2d02de05b8269802a17ec0fe40b7859e45c4377874f026602e49198953002a257c7ea83cf03f902ce32c93c6802b195c32c8511002a1d3c9bb89450eb2108405b8584802b195c32c85110e9e093c8a68011002a11949bb80b90e2e25143ac834704d2235c1ae8e470165220699292d111c520564698360901f4c8c0bc4239847214547d884171c751de60af87788b0b186484e4103841e040a073c5a901cd03b609180ec8623161459b42fd8d220c420e9c71b05f901c60e98070812b07c404a47718c32203a339d4b7071116962d2877080c319cc0304779898e2202012c02512f9147e31f851e8b1717e42c542fd8e4e0bf22ecc54b1029083615585d883bb08340ee47218e421de22d5c5ab06ed236613e8c0490a70abc052800d198918d631a885314a515ce30d85728a2716fc54a44d187ee13421ffc51326cd0e8e3798add07460ffa469c471072d126632d849883930ba40e448bb84c207f245ad5b12c1117362e68b5b204d11063de831317860234220409381261e5a38ac8bb0787079c994436b8e2a22d41be836b0785234615583028c5f18bca5246d78c5e1b5c23e48cf80ae0612465c1791196149c56a8ad1159a269494648cb919613bc5b5926316e1232e94492c310122e24a96843283eb07d403948c98b7e10f48eb8d4691730ba40fe43a384360e8a0a5ce3f0eee3e1201bc06b006e15aa08bc07b2225002e005814a80ff002c03f40998016045a00fc01f01311be600586f88047007c01142bf80160afa45ac00b12450f6e00583da8933002c24c48ad80164a8210fc00b043d0a2e005828a9137007c47e40bb803e02ea2f8c00b0be1220600588d08a6b007c29a47bd80161ef2012c01f0049205600f881487ff002c1ff48538016544a14cc00b053101c600580708bf7007c2fd44a38016128a164c01f0591078e00581e287cf002c1f342d380160b4a150c00b0541068e00f81a28b43002c2d043cf80160f3a415c01f1bcd06f600f81bc904f007c5ed4821803e298a40cc00b14b918de005863689cb002c27247fb801627fa3f9c00b27451fae005922c8fcb002c69547e1801628b225ac01f09691c1e00587068f2f002c5c7478380162c0a3b4c00b14c91d7e0058a0a8e6b002c55540a3803e028a397c01f178d1ca600f904a8e2f007c9864715801627da385c01f20a11bee0058b3e8de7002cb2f46c9803e3dca349c00b1fbd19f600f93168cc3007cb0f465b801653aa32ac00b2ac11926005949682a7007c0a9422b801608aa31dc00b138518a600588d28beb002c46745d38016281a2e7c00b13f1172e0058a008b47002c4d8455f801627622a8c00b13c1150e00589da8a4f002c4e444ef8016277a266c00b13e112460058a0c8907002c4ee447f801626d223ec01f0aa111d600589e288db002c4dd446980162842233c00b138d118e00586c888c3002c50c44598016287a220c00b144110fe00589fc8873002c50144338016279a212c00b135d106600589fa87f3002c4e043f3801626f21f7c00b13890fae00589ec8787002c50443af8016273a1d4c00b13590e8e00589d28733002c4db43978016284a1c4c00b142d0e160058a1a86ff002c23643778016283a1bac00b14390d8e00589be86c3002c50a401f8016007a1aac67f08c50af65c38ad1171a50345b542518792094211ac063156211746cd800b06c20af422a85670fc20fa49238d5f09d6004c039835506c601cc22e806302d2059c20b808f1d1a3a1c11a83ea86c7536c3af848f0bf23f9485490bb1d123bfc159884286c31cbc3c1432fa1663c0a191cdad06460cba1a3d247030901a631d80688643023c1bb403980720c9a181c00b060502ce059806286371d54014943923de0bcc2e943158642098a180d0d3065641e2178c75108ae117c683424b80aa092a176c46515610bae59e8d5516750ab61bd837f0ba90a5622f84692c6a0a8c01bc03703a633141cd424b884a532a123c2b91b4508fe92a92e684774a8caad4017802e38ba0dac4050efd06a62db8852834b185430d814d933a42320a5ccb92726288a09bc3650d3650e42ea412b857248fa08bc9df250e279a086c03b064d040e047931a81ff1b0447b40e38cda08740478c2101be09fc0f381e924422b0c24884aa819f513c93b80890b7647e2053c0a50ed1015e03b8221014e05f40f7805706da47bc92384210ace007c01480cf0746173c18040cf8076208407d40a780ee05f43594077801a01dc42880cf014e417cb0380a500761eac065c1fb01f5029e05380cf00ae029401d8567248e1aac3d584511692032c33182eb0f85032e02b80ca819f2b8c095885100ee00348f480cf20be581c07d8475055d033e05386ab0d52089c2b391e900ee015c1d680cb2686198c0da87c28197007c2fd40a7830a257c01d805b0f5501de2b8800d254e465403b90b7120d01de8ca9134807b1cd4039400d801a15c495380a7052a00341c88057003e00f408691350a96)) (q (ReplayFast.packedGroup 6 0xc41c8808b1896051c1494031816e00c463e40b78d1a03fc63d837718f22da42c39605016e515a07fca7f02e603fc63c429396d219dc1b4955b0692316c12983da82e716ac2a7837718f208740b98c73235a176c43384c7031b0ddc63c821d0a4905ce63c83770a9e115c63d85ab043a05cca7e88b510ca07a43ce8f3b02ed05ce263854e827f31e40b9854f06ee25c44b68c7b098e179406083cd043a53f445a8df124de382c1ff886110da013402891c123b61dcc2cd8065027e13740a286e6827f10b41e89365027e1f1a0a2c0c1028905ce16c83ac828b06440c6819e81ff4a6c07f405d8b360194013805d0ec21dd43e687b3061e0a4a07fc4b918e902de1bb8d9510ce221c5b486dd12da25c463d85870226351cb0285df0bc2193c32188d1115502ae1bb845518e6030c08583130452266463b819308ca31ec2bb815f12da25c4238835d004a049463e84bb0cda194405584970112021441d88451082211c184878f110e12ac1f691ad2452051205ac851016900964288025016e03a600a80b4816f0094afd81ef01b604cc6698757011602dc08489070ca611bc28c86ad0d662c5454c8c950cce0d940b940b787824d0c2b394590dae03ea012c0251ad61acc33c80151b61009607180db0266334c05b875701160d94074850d078203fc9a186a909d645342b392c10026009207fc6ad0212199c3298375162a2a6464a808f02e612f42378ec10d264b02074c0db002a5312071c0db0eae25ac28c801507262e9c8c140db801a588205bc0db001a02da06dc31301160ddc2a780db18ea12f422a8c73018622045b440dba69e220c1c98620816f0c4c04581250eae57ec90481f10266153c7cb84bd2bfe31d2045c0e3182a173c06d8aef041e022c05b8c1708ba303425f808f01d1038e07184c5098e12e45028a6f25363042071c5cf01b62bbc04580b7182e0b3c60a87f901c603fc20a836d0b3210c421a8f1b011a4a5c5d482c520210db606d8aef059e30542e780b7182e496404540ff859e02dc045844306fd038e04585cf016e305c06d8aef059e30543fc83f7041e1d2420188610bc6030ca5083c3182249ac609836d01c603fa1b6c0db15de30449358c130b9e02dc60b808b041e1d2420188610fee1fe41fb8305242e4e649608bfe81ff036c57782cf182a173c05b8c17041e1d24201886510960f0c608861717ea49ac609836d00422ea443188772466281407f94e917fd0f0e1b682cf182a173c05b8c1701b62bbc10787490806219441f929b254a5494237849486db036c2e780b7182e022c57782cf182a083c3a4840310ce176c061836d14dd0b3e42880b7182e0f0c2608c1b0cbe549416791168983117425fc7530b9e036c577808b088602dc606835d011e13cc9048cd3026612962b58ec28787022c2218851016e0f0c60d845d002a19bc1ae43c38b9e036c577820f011602dc60b845d181a023c0f042cf8b7e117460640e983c2306a06dc0b701b622b460d40db8b9e02dc60b808b01b629bc0618b43264a1e3444985db10ce093450285e30e7a111c3058c150b7e13fc60640e388de1294960840117fd022e60780e308aa114405b8c0d06060b3c31387eb182a02dc60b85bf02ba18fc2e792cb0aae449c43385db10ca212c3ce91550bc2177c38982cf15de036c53787491286251c5a1805522864c94043808b03d202fc1e18c1101d21aca1e1c4c102e21e0425542cf816e305c60a87490b9e11446068161811e0f0c93940e382c2303c84680e318224d3c30940e381b62bbc50284551686038c2288c0c81c702dc60b85cf182a1c0443385db10c646ec432884b097e038a12ec587053105866078a0504ba0b3c5378c150b9e02dc60b816116850b3e22a8c0e84bb281412e8455098a305212ec5cf01b62bbc1078a05016e305c12e84cb0533381ca7e871309cd097605b8c170b0e2d0a06dc10b053102de05b8457181d02de2e782cf14de08542328c15016e306c97388670bb6030c28880e0816f119427d80db182a0b3c53780150a6a0ee426d825d26ee1c5c05b877089f70b3c53785cf09f6144602a8b4289f7119460a82cf14de2814a6588670bb6173c10a91ac81b7119460a80db140a2bbc1678a6f0b9e115c22f8c0f29963034433808f260d036e16780db002a1baa06dc465182a0b3c60d873f14de173c5a1805501b6117c60642cf88ca305427d852105322bbc2e7845f08ae3034607808f059d13ee42887450e7e281460d80152c5a003490c44cb88aa30521b6d32516850d7660685cf182e304c6078ae1105a22241ae8ac718350d762e78c13182e30346078ae1105a21849258c15106e1e3c280810315dd0d5e061882e83c3030c0f042cf81864ca214cc2990147029411081850302028c01b4299982a1fac157854918361cfc973886310ee0a6437486e50d7e1b046098bff09f20ed460685c517510a66157854918360034a92426989f6029a06dc5cf15de334c06d425d899613045028535182108ae4328b2d0fda0edcaad8b5e83c71e443cb81e2824700541ab40b789f621247c940b3901a1e147d240158dde214400a80b305720c0a059c25d0dfe08ac3a7853103de07c4aff84eb08aa4534009862d0172005432c80b312ae22e441340b38dfe08ac3a7853103de07c4aff84eb229a004c3169621002a0b3c0598a430df6) (q (ReplayFast.packedGroup 6 0x4cb428141a7a47e02541ca83c129d21b641a78572812b48fc0238391012a069c11a83c129d250d428d4235834e186402380150d9a0034b0341a7a2e6186404a80470722102caf3840d2b9e151429f854b034e25141e0800d104102560238295238a01f60528221001a076a023c39b07261d5433f85a9081e25e41cd8755072619fc2d4840f003a258c14a801b0c2a255c683916f0756137ca8883c08037011c2f79173247e006c1cd83930eaa08d200dc0470bde18641308395003601f49b484e1238a1b540c3401b84c20e54023923f22e6098c33d8d710cf2025400d941d0d9d098e0238261072a1d542f789631a0e45bc1df4261808e48fc8b983530696098404a857308261b3a04ad1c504420b42023d173052a0bcca078685012a098c1a585d104ce15142d48765008e1d541e0839b03a2029a133c2f3281e45cc131834b0ba21a142f7840f0026006403c826705920bc41e0426785e6103c00c82670a7a0254131834b0bb21a142f7839b0eaa341c33187550e150a4e162914a84cb2b44047847484c70994598826284ab0954155802884ab0aac5338295247e186c30a845704aa0e541cd829f26020ef413483be84ab299c155923f0c361854116c457045a0e4c11ac29f12ae4c0436683be845b17f400680b4841b13bc450843283b332dcb3c8458839b02fc070418da90a128a0bbd2c30625050670d84171ca1043e76086cb1f3502d600a80b4811b023406f410795260124587402f805e2144748402f805e093c726402f8282043c08385670546388c738802f05b221ac437856722a63a32017ce71020e00bc039924708be07f2017c1071d1e16d411e81770282391c742856f04a60a8c711802f1d0e0734a5395df031a471c3db91631d1a01140318d931d1107360838e8f0ade0f742cd855d045a1f3c29d861d1b9e3a32017c1071d1e16d411e8177028218fc7238e850ade094c1518e23031a471c017859e831b159c2ff402f882e166c017886b0e1a4c0c94b835b01821b1430281c1248a1f6a083c2a31c4616d411e817702823a4c08380730cd6206c3db87cd1d1e24440c68e7110d647c416c839d1d0a0f742b783e1279e3a2430e86251cee0c549a79216831b043c0a0410780763a4c1518e230b6a08f40bb81410aba08b40838e8f238e1edc193810f1cee39c4312859b1afa3a120bbc2ab23fe10ecaa641419d1a05040ec8e2282833a3c2ae93ef02ee1ee43b18141229a3a4c031869128423a120a0ce8d1d1e00ec03993ef0f721d8c2ae81410ace1bfc1998e8528421a34340823482ef10c4746414182823a4a0b9c417283505062498062821f04c44884107864e1c82057c50f179101c605786a4802f46b4a2991f70f25001e0038017004e03fc232822902be491c03b8071082e041c87f90d700f64c6413e824f2001041e20b924701fe49346af807b0a7a154c08390db0d2205cc7f8410780f6105c0138365022a057c0839319200a0acc3bb410780f604b413e8fbb091a011c7fe810f0a8d01c601d8017000e042c07f88510452057c9268d5f0a7a154c0388141203e43bc02181070e0e0a9a0a0c22908ca01dc01d885102161a442ea8107820e3ec2038cd5f248e0d9408a911f204609f487987070eed005e07f814110a201c49238f2d0452119403b832d0d22093c00b85d4828301ec114846500ee001c07f80710282482c9238f270d2208346af91ec828308a42328077248e01c4428924d1a2614fc0a08f131d9e1a440b9c27d0ba90506689855506ca0454114810b02823b6c3bb82ab085248ec13641419a261a4424682890ae22814779832b1da1001e07f8071248e001c718848d0512389a003c22908ca214403880770076491c08580ff000e3ae49268d5f29ee14f472d8691005e1ef41558da91cda041e02387aa800f2144038803b248e105c74d8e9f249a357ca7b853d0a823944348848d056636ac74b8e63020e47f408788af000d03fe038885101fe04fe74c8e29082e3ab207fc11700e2491c0af80ff1e163c7c78d8d1327c623642b892dc81ff045c92390fb0aae009c07f910f21ce344c80a827d11b219448fc40ff882e43dc86a8d1327c60acc8fb40e3a7960734b298208816f005435940ab8062115405b8c7501c631f433680ab28ae2da4018846518f6161c15884bb0d3a228c443922918e5038e071854f0062042c01240ab81c6153c05b8c75015600c2071c0ff06ee038c63980c316d2015410a80b718ea4c9425e837281ff057c01883651106383cadc40e388aa00c205bd34f0062038c05b8395295a00c205bc031016e153c22a8c73099231f4625814106ee085444185ab16d246b43c4879d0a3259fc6e98157248e04840588312816f312c0188377016e153c2d58883042a05040bb879f0bb646b422a8c72816f2da4625803101160da403180db072900c60189441011631e463e817306ee087471b8651031a37dc4328c75107e0de403183131aea0494a76403196d231e4018825301fe31d425c824f19c900c60b98031016e0bcc30f8c4b18f200a41b280ff18ea4e443f888690972063207fc173006202dc17985350bf902de018817308ae31cc5ee80b71b661f743f6929b074e31d41b283912722312a05bc17304a62fcc12a403186fe05cc05b8c7d253631d463c837718f61d2410e80ff0a5621943f6813f17ba) (ReplayFast.packedGroup 6 0x53dc00580b306ca175403c86911c61016604a80b3003a0e542328093049e002c0098619269e016403d911f203e3ec41a590a306561a2a02cc0950166002c00e82b5072a1194049824f00260a5430c909704ee09f47648353069615cc35c80e701e60164348801b082e408a02cc15f0016180422087e105e60162079c6191fe2105c7fc4059804e010c2b7858910f221f48b1877b28461ac402c84a1011e2c4c575874d0ad1039e127800b052a2fdc76d8a05091a025c1448ed0812b02cc005801d056a1194049815f049e0d9414a86190c02175403c832d153a2fdc348802b22da3c4a00ec465012602cc14a86190eaa0e4482f800d055e1c0c00e824f01660d9414a83c505e64c4c80480791c55007630c824f012611940098295001a184484b82af0d1a02cc1b2801d05be01e404a87d7048a47b200ec6190eaa1ab4a84824f0166402400e8684812b02cc0af8365052a47e403c8f0c81271194049905f001a02d405983910c36093c1b285fd05e64c4c78c40938166002c1ca934f0c6100761798186803704b4880400b8016186400981170166093c00d8295012a09f40738093056a03fc87d80f323c621cc00e40ff8c32004c00582950166093c00d81170126025413e80f3021e21cc19a954a81e7002c00980e701fe02ca073c0b301260e6a00ec01d1e35024e00586190026045c0598295049e006c2ac86150d1a180404a802b04fa0be443f87c1225a26a4006801f0dd5006e14a8619063d002e23280b30036002c1c880e718aa308c055809304360d9400980f30a6a32bc1ea880510961fb4ae986172ab632cc23792c118d503ce05980ab0722315422b8cad16fe086c1b28cb9111e20048e0879917da0bcc2fe4093816602ac1b28092801702cc055836508ca002c049d48508b1002e0598365003602ac22b84650272024c08a83c702be0a5410d9401101220048e080e716fe264c4cb8cad001604dc061815103b216e4ab6804f09020c4c0f181af010a0bcc0f68bed01e62d040a44139a90a32da09bc0b30156086c23283650e8e5004404886900164e4c657400b816602ac10d836528022024434874708ca024c9a48137001604e418980e7024a308a09cc465012602cc0558365002654641dc948510021fdc6598c6b287a308a09bc0b301560d943259348812702ac049874d0e8e119465b409388ca024c17982ab016602ac1e383650c0204dc22b948508b22dfc4cb8cb717da32b410d91df0bd620244008869238222446d9825718460eec005864d2a0a190435185550b9104de05980ab06ca0e8c1ec88012382024c07382f317da2dfc22b8cad1b66094c1628ce481cf02cc9ae80aa8127006c0738465026e024c059923f052a1864924904d05c6091c2a3409381ce04dc05980ab06260d9414a8ec1290a024a09bc2b50035039e059836508ca2ec200dc4650a9e02cc1b280ab031a02ac40c854f01660d9400d40c98322418a063c00d23c502ce1d38465002602cc06380e70a1e039c00980b3018e02dc064818523ce0a2421740e7802602cc063805b01ce032601482f30166018c6af845b0aca0bb2063c619052a0cbc86540b38166032413f8013052a186401480c70d1a1d5418d86b51faa1acc8f7867b068e039c3e1816b0cfe159c2c28a4b056e14743eb40c78166032413f846500260a5430c85d50d321a6c0639247030a043c0b28a55084a588c436880b2be22932064c0130c32184406480e788ca004c0ff86b3016e47bc275942881930a5430c832d01924d3c53c875f06f20c82064c619002601ec08b829508ca2494474824f203d031e14a861921f61acc06340b38026186414a80c929ee180404a869b1abe038c47485d505f21acc33f887f068e491c3e08a4b224a33cc05940c9852a004c30c80c911d2357c071c2950c32050472d40c9852a004c30c94f7026e025614a8619027d011e65c884f196500763c180992426023c56a401388ae004a00dc3d510121e34a42862b23ca116200cd287159a06745bb40138036004c00c802905e6007430d8615029a061492386b30c26011c2b89222808f1c948b8851680330074392871d002600bc232801b0526095401482f3074e011c03c8e470a2e004400c893e80f308343c1808f05e9011e14a86011dfa3c144218ecc803b006c30d857312c6039c26f84e312cd006e00982930036119402d81a500c6391c536845a8037004c232802906360bcc15a8159211a20e2009c0130be645cc00d8ab50b5a0bcc2b9871d008e0bbc064840d03f6007403c8395069e1b3a03cd17300260bcc2f9801b156a16b42b9871d0459011e8ac839a803b0a5413494ab077e09ac4384013852a011c04a8395029e004c8e280a50442038c0ed4013a47e011c04a8395029e45cc149801b06ca069c20595e7081a573c9b485450a7e004c00e80790b4a1cdc1058229041208d428586ff12b20edc1a7826114e633945eb87fb22061bf409c426185d6235211ac39506ca15cc1a783b3201223544a78b3d1aaa54c2104c095072a069caf386890ae5069e91f8095034e0a4c1db84650d9a1d441ca801b06ca18542b989650d1208240f78595046a478c130894f124a26aa130ca731f4108d630c921909d6259a104c095072a069c36685730d121d4430a8047029e18d411a877121e2038e07182090a7e19541f44235a3c6))))) (q (q (q (ReplayFast.packedGroup 6 0x9c0428867110e1d249db80c105ba166c0a285bb0382010498287f718ca0a342004031822e00cc03a8031070a00d46548ca1043e449c4338887118a2f9c4318877104a0244644916b07ee44e45de83b527aa3192048c117006601d401a8ca1043e449c4338887018a241203ac1a1006a32a41c281170066328427c924b10ce221c03a85e30ff251941fb8bbd09d202b423780a7152e03b4502407588a2322201ac0331942087c1c28117006a13dc03a8b1325ae546464483f70186122493d88370f1e037c04182af29b901d608b803319421d24045807503160236092909280eb00d408b803319420e1481a929907ee1fe46444035806632841c281170062091c5898035076e4a0c5de4035822e1d241c295eb18c900ce0198c65022e0e1422e8c7d006a2c4c1408ca909e6023c045812501d6129201ac11708ba14040628ca909ea027432f9525223900ce1c281170db206ac019845309e2322427680c307ee49ec41b878f006a14041db8b13177a083c0464035822e00cc2298c89070a06ac36c84f109da0fdc93d882d1112178c1ce8ca9020251945de83b5050e2c4c2e882a30682146a019c117006a32a439e8c7d070a00cc5f385e501824bbc589810b152e085446383b5177900d61db8851022e0e1463e85011626023ca058bbd0b8613cc792403398fa06ac36c8385022e32a4062829f177a481404882b10216089427a8c19054a2a5c03a9193042a59cc019803503c2099c644808b01a20c8ca2f89410a350ac65de811719521cf41c28b130fb2224c45b929f28c90a9627a8f24853f045c654838518fa0ed4589820f011e078422a8c8882030fdc08b8ca9070a114c2788c890bc649ec416888928ca2ef414381010cbe54948384101870a045c2298c890bc632a493d882d111251945de83b51626083c278878b0a36022c41b878f10621f9c06182d90e7a1adc8d6938901be529c3e687b7231e0a7c0ad86892a4a0494080429f89e20a7a151c385041e045c39e8be701824bbc0558453191249ec35b86df2bbe578441b882d26ca1e3c44487c501be4e243e791f0850f0e1408b8287052e2f9c8ed87df238220d4444927b118a322422980aa853f0ae498e41f580e604240fa86951f310a56adc87f484a30aac03441b18f5206440d882508527085c1ec88050f3a164c9454267806e02c2067c0b7019e2ddc149928704cd0a4e067805b08ba115405b83eb171a2e140618adb02f22ddc3a583eb011e4ad2135c1e300b1099e05b8b9e819f016c13580cf159a4a1c56a40cf80b609ac1d181790d1a057c06792c309de05dc5b5819d88a206740554177a6be219c44385db0e7a178c061936d240252848d693890112300a067c05b04d60e8c36e868d02f2057c2198b7102ee4a2414988090886178c9d9892f106a033c13342938f924b0c2288b8882ef09ac02d829302ee2dfa149c05b04d60e8c145c8ef02f109ae02d817908ba11541358b7915a211d49678b6a84d752b436e845d2c42016c28684cf286205e439e85e304e60f1c13585bf0b7616dc0ec8313121e244c5a28b5516f6030caf892b524ee0d9c0a38809010a018441a92f284e705e42f1873d09de2b3405580c3041e023c9f8426b82f257cc959852684cb2de413282bc8017002c4074269801622e2133c00b1195098e00588ba84c3002c46740578016015a03bc00b00ed095e005827284ab002c37c4179801605e2123c00b11590916005828a846b002c44d422d80160c92114c00b1025089e00586a6841b002c521420980161bd20ffc00b044d07f600585a083c7002c1e741db80164f020ecc00b0fe506be00587e4834f002c4ae41a580163712035c00b00d5063600589a4830f002c559416b801655c20b2c00b13110566005875a829b002c31d414980162be20a0c00b185904fe0058c868273002c2304137801610e2096c00b162104ae0058a76822f002c652410f801630f207fc00b193d03ce0058c6281cf002c64c40e380163112059c00b1301027e00589848133002c54a409580163242049c00b197501fe0058c2480f7002c653406980160c0a02cc00b03f9011e005837e803b002c2898a9880372a0c005c45f0015006656a88a11599004e62c8f650549002e059801907260e6c3aa94c3002a002c2f987e2801702cc00c8393073619fc3aa801b1262002ca618015049e004c5d392c108ca00542828ba7230616c49a185d70039006e059801907361d541c994c3002a11940098567174e006c3179428803702cc00c839b0eaa0e4ca6180150782006c14a924729360aa400ec56708fa18cc1f480110bb1006e059801907361d541c994c3002a4d0a00cc0b3003a04ac00d85670026186400c80150dde0e54394857280330a5400d80c7055e119431f824f00260f049488059074602cc1b29009008e026403f801916e10166059801b248e159c00e812b052a031c15783c100b20e443aa862f2625011e1d180ab1142011a02cc65d1a3647a4369401d80360a54179801d078a17f48f182ae803b17cc00d85670ea2005463f401b8166002c00e82b5072a1194049824f00260a5430c80590c36185407194f700f60254034801b082e3ae2034c013049e038c14a861929ee09c400580b30d222f54502844106560bcc04f8069062238d204ace1d1c620d2c3489643140901ee14a80130c32) (ReplayFast.packedGroup 6 0x1cc403888700fe026c0698313158e04aa069c07f007e4b3c071815f0136034c2d78b44820357c401f40e3807e01cc01880e3140a01fc0808a7b2862115422e8bfd186230a42fc836f16a1040603f807301c6281404d803f020228d4967812388ba153a080c0db00e501fe039809b007e00c403f40e3813600fc0398031020201fe071814908aa2bec0a088090f1a040c03f4101807e086c03980310202115461885e312762d42080c747013600fc10d81010c96075c5644101824600fc0398afb1012200c403883510ee221c0808949129623dc0f5951f08aa46bc0a2870f0d761af42f385bb010a030c9794123813600fc03985bf259e048c095c45515e5048e497803e821f19b425d9540813701cc22a8073021600c404d8a7b026e30c204dc03f0436026c0a081010279026e0878a050e8206b401f821b078e030c09185e3125e4eccaf8893b0b8216fc4048801100e1e3441a8887235a311ca278687004e010c04d8d7f0ade1dfc8b183f50cda12cc56f407f88ba01fa087c74100e6042c01f845d028a030c087868d007e086c46d812b0b7e3cea0a2c03f0436050409ec8ef183904de09b845d185104de039803101c600fc82085f9140a0d941b88e0f17f904ae01f8741127a17e4a2992a91292252c2a780550099048e3a0803f018601cc085810f825623cc0bc410188ba01ca026c0c30bc61d2c10d83c710122004403878d106a221c8d68449271201342b785bb0b6e4ce42c786bb10f20b5c8b1867107e900fe039845d00e6022c01f81370a860e1c10b80310ba6106422a82c3087d00fe039808b026e00c42e9803f11de117420c40ed815a029a044c5bf0b6e03b43a487b10f5a1df43b7808926da4ca405e83448113492c43388870bb62184416821d01124faca27922927b246b2039c08b250e01ca07ac04f039903b62be85e128a903ae2cb86bf0d8622aa05cc08f2651024e23884a681230f7c048840710461dbc23d87ac812311e423b921480eb0054466407380d2172c045810f0122308c039836500ea31049678af700b6451a03ac08b0b96086c087874b226e20240488c23077601d2048c5cb0116086c087874b00e62d3489b88090f1a024c13f91ad0121024e04585cb0436043c3a59137100e221c306810f0bc6024202ec93d101220d493d8599004e514c3c9856f0086155406188010fee1ff45428d8100ba04f429c858a80e7094403940758fb22bda039c5cb021e2d34045874b00e601d453a839300aa0a4c9a781f680eb172c0878b4d011624f4404878d10024704403888700ea2f6440287ed0f961d2c5d680b9255230ac311825301260a1450240b98b96043c5a6808b127a20243c688012382201c443807517b220143f6821b175a014c05c967118561144611889d021e022c2e5821b169a22542de9451127a20143f687cb0e9625444aa828310661edc9328093140a190c0eb4093812601ca05cc073021e161c13b8a0501270e4494d809317f101d62f28529220e09dc3b9407380ea01ca049d391186501d601785cb00ea29d402a8b4c80eb172c087808b127a201c4438075140a1d0c0528af7041e00bc5a6893b0b0e013c0eb92291a8e17842ef855b140a2544321926d215901ce0318073005e06140b38a7480eb022c130807481231144615407594ea057c2e58b4d228e0154017403f8be2086c08585a2806b1fa43998244806300fc0189243007e13f42808075006213cc22a8093000e0c4c1b2811501220e44055857700d200d41db88090f5253d49188c68812300fc29780770121024e3d790f10a8d02461ca8075807e00c403a852f0a02257c13640759fee00c2020c25b00823562037c239126e33947d88417091e392c7dd4031807e01d405b845500de13cc27e85010dfe00c424c8093076e0244502808b03ea1d1c10695f110121f6417f85f915e5024e24c91a7040e1e440b485cd15722a5c3708aac81231bfc1de82c505b645f40c48794806300fc05b806f09fa00c203ac07500de0e6a03ac0151f6e19fc1c9806f807e06140068872807f214405a8501007e1d4c904813310e500fe905803f0246423201fc03f0a0200a40998073058a391c037403f8ea6117401f80750dde207c4a940758ea6482428081330246115422e803f243219bc4b18a790fea01cc03780751abe0bdc28f86f080eb521c502403f807e053c0ad87530a0201d438186390266241a03ac753007e07c41ac81f90dde081416a403f8ea600fc1af80b90e0619bc0e99585120d00fe90c86830cfe4c2201cd26d095900d6a00957d012500c6280829480430e144c58987022e133c0198ca1043e1d2401a8ca900622c4c9af802110c2218c5de87f7237621dc03a82d9007231943d2918118861b041408213074248bc2cd8d81294e16ec372808901ea1fe43e887cf0c8a1ff4644876b0a7600fc3118ced0ada0ff201cc075006a32a41c28117006632840188b1326be219c443886310ee21943f38021177a05643a4878b0116197ca928305125a04940b6833b020a00e40e485e704ea175203ac03519520e1408b8033194200c4589935f10ce221c43191bb10c247040108749043e262c4c38be70bca030417d947905ba4edc01380850b3601d41ce819f0232022a03ac11717ce179401a8ca9070a00cc650803116264d7c43091c105f6261c4c5802128f2)) (q (ReplayFast.packedGroup 6 0x1c08b80ff02720124044812d0036028403d809d014a08840a8818306ca1642050c089048e04b204ec139043a06941258098803702240968251045a0eec08b80950cda0224096800701fe04e410e807b003622a4052822106ca4cbc0b240898092001c07f811702d600fc09c84c51b2a219444f883f0f3a08741c181250ca2238c6fb84970d42026404a846f0cce47aa039c05904d2098c0aa86d70b6500d62f19150800f001c0a24025a4e20772003c455000d006e09c807b022e08a43258168800f00d408580250092001c09c809900360154037c39b005d001e01a810b004a001c018804900de01cc0448a9880e700c4003802500de01242df8d47112601cc234853306c101ce0188007004a01bc01a810b009201cc5728a9080e700c4003802500de2324024406f882a32a40628c9b19121cf42f44035804a001c018804908aa01bc01a80731952326c1c2814d191101ce0c485bf1a8e224c3ff882900e6023c20f407388d2545c1b0406f827204b403d813f01ce545c42c85db020500d60968b15161224d45864025882a00940398031082a02740348757000e01240858225273611543ae80350142016405480119a261054923914d076a01bc008856105d2130a054c10b24cd028622a8007009208943ab8073273600d403482c703aa028405481c510ea41f402c848b0a7a08da039c0070067055c28c40078066052422a800702da00849a78072811301ec1ba824d191501ce024868d037e132403f8099147201cc5464007806652b40a880071aea13649d54033811205dc06d8032800f10547d18007246d05de0bb8149006211540248587031606242df8609111621dca8f418b8e86161c58a8b0b161219b491484bb0c96550a0c4c37500e6322a0bbc03100f605240968139011e083c04a808901b6008439d84bb0c9623d4079806900b20b2c04d91e31e410226044814902db10540124089829200c420a809d011105a602481390036026403d809500aa45ea044c0210092536c0b48587011216fc889416985a6006c04c812d00f62cac04a4149844a13d4afd8021029213d40858031082a0274024868d02da05a41c6806282db042c1cd4169803a443a0a4c4f5021601249cd8db700421ce438d845518320fdc264807f01322a342c386b681132a641ba88b119290126024808916e200c45bb814902162934264810b0d1a00fc1cd908d0c9a24a48634149811205220a6c6bf06ad051622e80aa811301a40bc84ef043a0124484890d028a0ed41db8acd007e2ddc32681cf2a8e4e2c2dd823f01561aec2288b6b01121fe20a2cb5f02f213bc024803f028a091c5bb86c10c9a4d320a2c03f16be01245ae8acc809313bc0248a4d042a05e40b48b69028a2dc40a68b770b7e4b2c0ae855722aa17842ef8909121a191499c414582f205345bb84ef028a2d7c0b48b6905022b342ea87571b6e11545b78b6b2592215c563416988ba2dc40248a4d028a2d7c263814d16ee056e92f803e829b05145af8049149a1754277817900621d3c4288b71048e1d24566819124e602ac03a957516dd05160248a4d0baa13bc0bc814d028a2ddc018874f002a21445b883b9076e23343a48bd3159a0f9c38a4145829a13bc0248a4d042a05e439e814516e2056c0b48b69224e45542df88630e1e493a0b4cb710db22934277817925aa546c5b583f7098e12220adc17909de05145b8873d029a133c566935f10c2219c41685db110e056c055845116d61fe49c49201289e4e540b985bb103a1d8ca10415ba30a05e20a2c5d5029a1d5c22e8db7028905360a68b7702b605a20a6c049149a05e40ad8b7116de1d24b3b886323760ee401f814d159905a60248a4d02f213bc5b887492cee218442a882d16de131c10a890902d202ac2288b6b0ff24ccca3d9201289e0fec2aa80512842101443c41698dba0124526817916e2131c42884150b7e1414887415b96de05e40188b7708ba2da422a893516d50536024914f1499012602484a916da17542778179019e0d941c88b53007e0534566829d16be556c3f88869097258220a6c5d5019e00fc1c88b5306ca13bc02484a916da05345b5815b033a2dda0adc4ef02f24a0c115924a829b12a45b685d5019e0e445a9814707960124428817909de08743a4815f018605dc05c8b7701561d3c03a8b6f097222f2024c04902932dc40188b7708ba051622a827316d50506329803e827b18dc526825d152d04de0738095231203ca095c383007d048e3888300821f0b6c01f41018fb2224c45b928e81c72b140188abc81a74554387957681171afc955803e80ff022c233839900fe0ea401884e507f2053489381b310d9022e03f814d011616fc1cc82d311b5026e14b931c8117022c09183f8811701fc1d492c3073101fe045807f0731022e0188467007e0e64069808b0136194ca2383651bf60daa069c03108ce1b04045847e8137026c0a685bf0245026e1cc814d08aa11b42f192b101a618fc1f9809b0eae0e6422e844f1b6e369c1b140d387e6026c3ab808b08fe1b040a6873d0dc622dc3ff88991b6e0d8a04dc08b08fe1b040a6873d07de192c37188b3113e196c087408b876a01a203fd28707f101ce08191cd245100fe045807300fe117401f407f80fe1d2c080403f90121e3401f809b00e600c40698afd1852040c22a8c3081a7) (ReplayFast.packedGroup 6 0x219c3fb88871532026447388eb14be0ed454383c90d8201b45468451015616fc8aa80870c124ebc2ef85e10b0619143d887d5001e0a440ca83d101f20e92036c21d0bc64d549998ac700da05ca030c07d00350076010801b00920184038821d0112068400e807b2a662194433879d0bb6038406e81e9010602fc03e8098803b0124010806100e202240c6947b2c1222d4432886703d21e742ed80dd0106007405584f908a2029c05f8a8c803b006c01080712c12219c2ed80dd010621943ce88b503d20124003806100b202240c6821d082a01a4023916b07ee4b8c2df801d018a003454c40c5804201247408626803b029c00e80bf9d0200fa044c18d28f60874428812d16122c5447d9609116a114443380bf0156221c04485bf22aa05742c1857f0bbe439c054c64524d901c60308375075e01c427c8ea881430e0401f40718042094426683b509221b0409c80ab0b7e495a030c061013a01c4055409d86ea04e48c2802080e3008403083750da2219c4438251099a04e400386f30092016422884690bc64ccc2a68025827215fc1ba85bb05b21b4443287e70c520094248878b007e0c143298125067a09ec19d4025a30225bc012821280c300840c6947b1e9202ac030806f88a2322a030c0070de600840c68141093600e6092803e804b191445f4021800e0084379825117720e2400d8851004a3214061803919461d3c00a83b7007e31841e481910ce61e9c3d1808f07a202ac09d88cd2bfe325c9578c8e807300fc01c8007003601240308261288501861c4802f00aa09845494039800e009401082511772006c024836500722a4c1c8929b189e0f2c1c480ff00de1cf464280c30bc61bcc4bf897b191e12c40a3842b00c23184038809d0fe21fbc3f6883503da221c1f88193031e4e2430686bd0b764bca04ec147079603fc39e8c850bc655449a3830717c60c1421b878b187101c60a383cb0712321406180ff0bc646b48e487890f0e2f8c3f683d105ae0a5c332934680730d940038389004a321406180210de601240af8055023e4c941c987890f3a4d3c0b78143191d009601081ad000e0e24024803f00722a4ca218055005e0e4c0128ca3269e323c0a181dd0f3646ec41e8575192e102438c846f2b0d009601c800728860e240248a9300aa00bc1c98021007e09445dc83b718c24d3c64786730286009201cc03f0042001c1288bb90036012494d8c8f0072328c4cf83b7189e31841b4823b0ce500e600d8007007e00841288039177101be39e85bf020100e607f873d25361bcc72f8653024a3184a938c9708a21b740d680ff071202ac28792ef01362f8a010c007020e057c1c4804900aa510c017839300424d3c38c4021800e0e24024810700aa057c5878251177200fca21802f0726008402c82c501a2188c1a8834b01ca38f472a83291cf900861c48215190a46b43c4879d269e2fec647401b800e00841c4801b041e0854083401b800e008465083890092006c083815f00aa0e34037401b800e0084650816b003601242c38071152600e4913809d190a48a4446889f269e4d04ae18667014102760038021194200e49138071152605ac00d80490b0e0e242289341269e02ac3338c4f2b86468c5f1916b07ee027445280a18d3e194401f409d811e04a201cc021000e006c0248ca112f60e2404e8c8f0cda031422180a90226351c2ef85e101422294426878d01ea114405585bd011e077c06f847303d200e2050c0070042012400d8ca1013a323c0b58587014102a60b58587015103160b58587190a48a4054c88d113e028609587ba813b00840038049269e570c0934071800e008465083890092006c0af805509920484054817508a21e7c18e80aa8043006c00380490e9200840af821929ba53f44328867113e221c04e8587071a01c204ec01b00420864003804904a20e145de80550141008600d87490092094406280db0042261c4c58385043e326c925886125ca21545f381170b0615fc04e814f269e324c44c8c6501d63224068916b12c20fdc2698b1281d711c492588670bb603d4443886110aa20b43a491ad272a1fe4570938900a6019c0758a3f09aa065ca25409d8092006c06280db043e1d241c280211936492c9728be7022e15fc2c18867110e218442a882d10ca212c4c5898704a2314c1e5813d1926054404e8c890bc62b8425b938901d61aba04ec021193609445de80d102361afc363809c822f0e140108c9b2496219c443886110aa219442592010bce3224068811718a6046c649813d8972574a08dd341254a1ed423784d0822f008464d814f269e324c44c8a3f18ca258458940db803601242c380db098a588c08b886510ce227c443813d02360dd209ec4c50c9616fc3038a608237036c262962310c646ec12884cd048e0edc1d7849123a600fa08bc01b0156114423485e3098a01242c393da821711444bb40db8092006c2c3821d01b6131414c40db82560122062c01b0e92001c02482511032537454b807f11ce23acb04813d0b0e219c70396050bb6221c2ef85e10c86192c32780f51a8e1ec44558a9909b628e405c9295011e02f402987150236003a054c3891526093464240a18042326c6508749070a492c43092e524a621545f381e7018632248b583f7184e4dcc04ecca9076e3192044c6090b7e0dd494a8b148037))) (q (q (ReplayFast.packedGroup 6 0x582445a83ff076e2184029804f160a1fdc42a95351dd211e429b402d8dba149443088670fee176c07080df011e1da40438627076e267c582935315fd003e005801b0006001c12383a30dba0084024825103ce07a400780ab0a4a219443088630f3a1fdc8dd93ad1396189c1db85ed004b2c1451c9353133e2bfa007c0030042091c0058451018604fc5848749007254a2005c0030036091c00a874f00422144005800f03ce030c09f8c8316121d244668070801f002c00d8003000e091c1d180150e9e0084428804904a2009400788cd008d003e0738b0d176e320c3a4960925ca0edc4cf84890172218401f8c5f019231346c087f7073d002e00380030036091c1d1802110a20124128800b001e009601280e71522015445a4025802a1d3c46680ab0a4a219c2ed80e1010e037a007c0150e9e1b7401288cd0156149443288670fda176c06f808f001e1da2012c0e7176e58241db929b133e219401f8c5f191a5984626400b8036000c003824707460084428804904a2079c060800b004a039c5868bb717c21d244cf862324e602d42bc84230155009600a874f0dba2334055852510ca218c3f691bb275a272c007c627076e4a6c4cf8b0516162bfc1b4955a801707a40f380150e9e1b7400588cd0156149443288630f3a46ec9d689cb147217b4313400b81ce2a443a4805501424b4a001c0250042063400380030746003c29588670bb6006c0248251005a01ec4c7898d162a32740058a9900da01be94d8c9480db219c2ed80f5110e218442a8a3f09a6024c2f386c30b3a160c2bf80eb24d900b6001800f000e1424428802d01ce01b4228910f0b7e02aa036c00f00062c3407380250042063400383a30a56219c2ed8c8328f6040c9008089015501861fd805300d900b635f8021031a001c00183a30a56218c43b892d007d002e02a819b023a002a012c021031a001c00183a3001e14ac43191bb10c2215400d837506c20ebc99d819308de20546f9860f00fd000e0d6800f004206341288061004a17d4266837506c2148c4308867105a2154443802d015a01bc22884690bc60fec305854d082a10c478d8ea921c6000c01381b480df309c0f38c4708a211a2016c021031a003c012852310c621dc1ba836100c210f4055402580c2003c010804904a25824430882d10aa00b45df8025193a01bc0558ae1191601f41fb916a80fb4dcc1da8c6680df00b41288bbf00c2008402480ad00de582443385db01864c944298a98805b01240308021001e09440168bb700fa02b404180c308a2320a041d60910ce176c9928853152101f610e80ab22aa16fc3879256805b0184010818d000e00b402c8047015616fc8b583f7257d00b6010960910ce176c0248251005a020c056939508a22eca016c415043a582443385db01ea218442a81ad08a201f40f381e9017a030c92d810b12e600b44298a8c805b5824432879d043a01540b89141005a03dca25407d882a582443385db10c22154416821d035a22d4994932500a6214c4738a8d09124ccc900944f07f601b60da8d7e80c3003c010801b027201ec073821d25ce219c2ed806108a204fc061800b01320a741bc813680c301841fb8007008e016415080d1035d01860108139043a4b9c43385db10c2215400d9373184e03cc0f3829d0016026200ec4f901d9003e010825100da01f400784cd075e0ed40ad8490801f00740248055004201f4007818d000e018415f8099151a58242288863015620942df841e80c30074024804f00a6008410e807d00da003c00d8061025a23ecb0483ff10ca218c0f480bd0186212c4128b0908a24a6c0558b0b0b7e4554a7d815d083a1c4c2ef85e10b0602a404884ae80c30684030407d80da00740248375162a01540d08a9900c3028c0304071a4e602aa036c021001e01b40c6932903ce4a02036c1ad013a02ac02c845100e1003e0078058804b063403d837517d231c4b04400f80362144007807d004a01b4047812d162a16fc006910e80db00840c68007001e0e8c00e80250a56219c4438027099e09440558451010a04b4584806d16290216010818d000e003c1d1801d00fa0094295886323760124027801b05b2009c1288085014e02cc04f822d00f619d40798297007e04643b687d3051e003483440a7801e009404280ab08a2007400383a3004e133c010818d009209440538c8b0bc64d549998e070b3205cc2c19156814f1144010818d000e0e8c2958867110e218c43b91bb003a0124012804f0112381c2f392010bc225cc4bb934b0bbe230c01f81190c8e4852044c04904fa10c41279010804b001c1d180210092094409c84cd075e02740558451004901f6007801d009201f422880ab010e02741d7408780aa080a03ec007001e0e8c16c801d099e00840c6804904a214ac430882d00e2015406b8a391532026452f8a8d0172311c999944f07ee36040b992012302207454388110f164b04665872280e3001c1d180210092094409c84cd075e009623485e326660094a2a400f803a020c2678021031a001c0248251035a0684030800f103218a42fa8139099a0dd41da849107921b04038841508a2000c234877f0a56178c999916322ca2184ad382d70b7616dc0b9882d0afe1eccae0844480e31b0409c95770155003e0d682d9004e133c0c6821d00aa013c06b852b10c2) (ReplayFast.packedGroup 6 0x1f0a009c03110b64822007c71d0e3e0a6c415400b80d6002c3198db1002a4c22005c00b10a2016403482b900ce0d3c1a6834b001e00ec0828921019a1c2496f80ef2a121652007c00b047a0164033834b06820b641288851007e44940078013004a1efc3bd806100d9003e005805900ce0d2c1a6834105b2000c1288365007e0cd4016800702f24a9c0c081e304161774007945080cf42dc1ca839300ae00344834061847a4494428830b004a1edc3df87b922c645243bd876300e201bc1e982591cdd003e19a823d224a214401287b70f721f348a4876300c2003ca5380750d22019c6d4899b1e8d01d671e825b1ea101c6823825b1d5d01be0db849f207901b6084823d222a3adc485904e80cf08f489280250f6e458c19a80671f323e547aa89171f0d003e19a823d001e3d5c17e8f9a80c308f40308e1880cf36a497b856f1e9501869b28ebc801700fc086800a80bb09ec13c8e7310d63ad202ac23d066209f4867886b20b900b611e802d04fa3c42028c5f7002a2e9a026c3351811012611e86db296500f606a85bf030d00e67af803904e2230201cd02504e2415a01acbd1072900761ea944904a900660bc874306262b6c5698ad10b7e1afc2f18533007a135a003c05502f2000c10b8007006a012400c828b23aa201c443868d02f21174487891308aa00e45bc4019800e0124001801900aa00745c2806f038605e2024c01907d6001c02a8003042e05e422e88ef0aa100d612880350abe00641f58055000617541c58007042e05e4abe880310ee012422e81d922520ed4241404980060faca778526806b05e4003805500061754024845d00d2006422a805905b20ed401a8b8520822e3201ac00302f255a44038887100621dc40488350f1a20041c58217006a41042df912916c500d63fb817900061d2c1288913121e2de45b080c30bc649ec8d6803527124ecc20080670b32160402e86691dd24bca024c0550032000c00385d5003a05e40248b85208211545c6404980aa000c00385d5003a53bc0bc831320821154568401d88ba001e00c8055000e00745cf800315aa2bec40487a904a22ccc01f9147023e15d45cb83c1100a1f9c03685d1060a194c19d401d8006085c0bc8049003a466c8ea4049a472000a00ec44707d5001e02a81ad00c2105400c807100ea4744228873502f2000c3a5829300a2484c48a8919042e47544038887101220d41e38251000e2e2400e892f276600d42f18d7f0b7601342b78048803b05e400e843280eb018400c805508b61a340bc8003042e4754403888708a201d45cf84331232245401c8b8880eb05e410b91d5101221a43a5967680e30154001806f86fa00fa030c003250e0182036c29700b1018602a8003042e00640bc81db11b62e7a00cc0550062018401f8003048e0df400c83130ef22dfa00cc00306fa05e43a5801903760b04047843280c3091c02a803f00060df40bc874b00621924abe880910d201841cd96770e9e00c4428807500062b541a18b9680c301a41db8055007e000c1be80310c9205e4abe8809048e00bc030843315aa2d9408f81b102c6018a030c055007e000c1be802f048e05e40308167023e39842934061848e015401f800306fa0aea02ac00300aa4a1c52a40558062000c22e807f0436296c0bc820911b5014e2188046809f10c40d7404983521dfa01ec2330d1e1a446fc83188073013401a402d9e823d541378e40804b0c2c8964021a316039200ed27b1711006e1cd83550725003e75c8e43066a396a005c1e50079001e0bc8003290a1cd4a278b888007008401c801b0006002c00e800f000e12e410e818d25362c2c64a81930115001e00780210072001c00d800300160074016924b10c221542638719153228e499d846f2ca9003e01080390036000c005801d005a492c43388870bb6218442a882d0972131c02980ab043a06340248251035a003c54c88e708a25354a2787f924024e548d680612711003e14e800f2a6a01ba00ec0210006006c01680210006002c02980ab004a00e410e818d003612e420188670bb6015403d801d00d10096010800b0006006c02780530156008401c800b0006006c02482512496219c2ed8055097201ec01284b92496218c8dd806d00e201ba03dd29b191901c625c924b043a0634972929b176a2f7c218809a80db0874036406fa5363172036c6c1245e124c9a640558006014c055802100721144a6a85e327c2008401c821d001606342018861105a012407a800700061c6424e805301561144a6a927b272a4804a2781730afe21ec1fa4053804200e410e800b0006006c069804f898e12e40378a988073000c010803909720e5a01cc01b0042000c263929b00fd003e05281ff0491002e0108251048e002c26683af076e00fc248819102721d24046400b8036091c001802104a2002c007802d898e12e404c929b0129003e428800f098e12e451c8025a5362c2a007c749001e0584055400f802a1d3c4668bb7076e00fc064808c8017006c12380030042001c03483a3007e0edc26784c70016492c43088630fee46ec9b7802480170edc12b899f0131000e0038003048e0e8c0108251001604e426683af29fa0edc431803f092246ec8e9400b800e000c00d82470746008400582510092003c01680390a4a218c8dd936f007d00e609689cb11fe)) (q (ReplayFast.packedGroup 6 0x529c01388050fa61f9c40b8fe307ba010c2b78aaf0ffa22fc7f2830d00a20a2419c8427030a1d9c32380e2801317547238009015e10c45e4400988ba4cc406c400180d60004005885300120f9400d800108a210c4210800b10a600241cd80bb07c60f94a4d81f3009619f400693430552014435586a928b218bc11a873100460b94040400d800210c40058853001207cc1cd950904d500060068009049e002c1cd800f008e110c000801100760a249238979249a04d482f853f01e2490c002949f0822395c7dc901b1daa40047d7822f02fd0046007800b001a00241cd80112caa57fc028820129365424022804e8023093c01f8011008e071c00983bb247e0ee43d04013808e1414009934300a2007c2b3844b0e5d004e0028223090a26ac00988e0802307cc02c82a104d5003e005800d00120e6c9cd845509ea00cc921824f006208949cd84f50eae1d740cc800f1b62007c0d382e505b244940d68069000e09440088ce51f6224dc7248cbd1509003e00280b10332088a006c85300150026127800b007e01a402c839b07260ae416c82e70cfe0d2c1a8802103a20024355803480170054005803f06ca003408a800f000a01a402c80030c46007440287e7066e0cfc182863f2a12417c0f181fb002e03ea007c00d022a01640348003002a002c01f836507360e540bd80050572188c00e88050fce0cdc182800f002f00c4029400d802e01a400a800b057200341c980190dfe007c18b8db0803301a402c8623298a014a00bc87300d2016400a800b0c46014a00ac00500d20164001800b007e0d9415c801d100a1f9c00a8115067e0cdc31f830500320e6c0bd8016803302d4a84905f01960bba00bc069057201641ca844d2432003a00ac069058a002c00a9009000d005600283650006007440287e700d20b1402c800b007e4a9c8f481e30e5a1c9c00a863f06720c1422680b501f50056002872d06ca5424226830528da0cda005c0150016005c02b8132802f0164173826907360e542ca817b06a625641d8852d02b1002e127805905c209a403480150596005c00c801f001500661a5800d0725002e892805905b200fc7ee94d7001a002c1c9401784d20054a22839510e60d4c4ac85a6802b093c0358005007e0d94001801d100a1f9c00a80b5002e045419b833f060a18fc82f80fb00ae00ec0974017807e005402c82d90262005c1c9834b0cfe0024355856700e5005e05a826923d2005c4a285670c5d005e002905f01f604441114015802a165402c82e704d9005601f839506a6511402c82d904d204c42c68009a24a3f74004800b800a025c470909f13563d6c11894a700ca1f4c40b934f1fa60f74557856f008622fc3b6861d01e20c342438fd68013395c002c851002a001c0048005030a491c004802905560054003815f007e002c11e80670e221c84359890123ee0e3c2ea40158012001401f807100ce491c0244009801201a2009c03d11f10026004803e801f0f049748fc50195002600a805900760024026839a801300540048005248e01b4144811500b2000c1b2800b014a015c6ba801d072a20243d4800f002e11aca9f8462801f029401d8031078253a4037803107824824009800f04be068a00bc0570c610056004805d00b20b6415c806b0556002c11e8567002e0e6c1c980150d561aa400c81ad006a3ec449b802d233a00aa01ac5670c5e0552015c241001608f47d8893701fa00e200cc0590572002c1e080732a921cac36b401780ba18fc1218365001608f4063957f04fa052c1948e7e801301a4004800705120d946ba8179000e057c02b800500b2000ca2488090f1a0aac2ea80a5001600ac0188455078253a4132801903fa084400b402b82f2000ca2488091052011c46a802b22d5002601f80690012001401b800723d24a9c0028059000605e400383650016031ca2482af1012004cae68829054206bc015c07907ee106a004c2ab000e057c0bc8365001608f44708fdd061606e415c860300be463c15381b71eb6000c8e187b70012225a002c06905960012012c0cf000d001615c8005047a0f940128261000e01c4723805905b20b9c02a8049039604ca012c005047a00940388e47007e012403380612612197c17486ec804b016400182b9007e0ab401282e910ba001c005823d021e0a24052863d00c615ec0de8924804b001c02c82d90baa0f8c155802500a24cb422e84b511d90096017802b007e001c0af8179001608f40878067024601d40128289008215f43db903707c240c2002c035000a10541f283e3007e0904155823d0572016416c804d00ba005435586630f8609a47248fb1126e00b42cd8125150901360058057072604cc4bc867f02a6008201ac3e3000a00fc15c8059072a0e6c0a78035009a0176005823d1fba09f40dc4005800a001c429800b001a01dc1f180e903de03ec317905e800b0f8c0038059072a053c16c85d5007e0aac20a82b9006a0014026c0a500b900d61ca865f0dee18bc0aa8034800b002c185804d02121934002405d87c6053c005817d04da0b9c2108826800b002c11e8f5b000a238202ac23d0662017402a802e80eb002c38890610656414a038c27b04fa00ba036c00b047a4bac13e806c80df1434018850680db002c839404980160122033c00b0e2241da030c00b0cbe4c2437b83bb11e2) (q (ReplayFast.packedGroup 3 0x166c44288690b8e33f42c391270fc1002e0008009016e0ae4165818500b2001401f800105b2000c156802f1fd63fb47e180631d9a529c3e98289102e3f8c5578fe48013093c034800905720b2c01f800500021acc028800300b2009416c833106f61bc40178feb1fda3f0c7f294a70fa63f8c40b8aae8013002c0ac803f0002002400282b90596000402c908d000e0b640178feb1fda3f0c7668fe31c8e155411894a70b36009c1ee80430ade1f3c3fe853b01e20c340e48fd0801300140c2865f084e00ec02d800880170ae4165803f00b20014290800105b2000c11382ad005e3fac7f68fc300c63b341eb85550462) (ReplayFast.packedGroup 1 0xd20b341278069001200041dd82b905960aac01886dd016e002c00283a30002000c02c908d000e0f5416c8feb1fda3f0c76688090aaa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31926 : (runProg 6 (evenMask 217) (s31926,get4 s31926 0) p31926).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h42 h46 h84 h88 h90 h94 h96 h98 h100 h104 h106 h108
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u34 := (R u98 Z1712 98)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u104 (R u100 (R u98 Z1845 98) 100) 104)
  have u116 := (R u104 (R u100 (R u98 Z1856 98) 100) 104)
  have u68 := (R u104 (R u100 (R u98 Z1857 98) 100) 104)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s31926 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3614,(R Z7268 u46 46),(R u1 Z3 1)⟩,⟨(R u79 Z751 79),(R Z4822 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1893,(R Z5523 u90 90),Z1893,Z1893⟩,⟨Z2859,(R Z6688 u108 108),Z2859,Z2859⟩⟩,⟨⟨Z244,Z3810,(R (R Z7601 u46 46) u99 99),Z244⟩,⟨(R Z991 u24 24),Z4985,(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z2128,(R Z5726 u96 96),Z2128,Z2128⟩,⟨(R u127 Z3056 127),(R Z6816 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4153,(R Z7816 u116 116),(R u65 Z434 65)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),Z5118,(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2390,(R Z6023 u68 68),Z2390,Z2390⟩,⟨(R u94 Z3223 94),(R Z6977 u108 108),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),(R Z4541 u96 96),(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨Z1408,(R Z5282 u84 84),Z1408,Z1408⟩,⟨Z2658,Z6246,Z2658,Z2658⟩,⟨Z3375,(R Z7139 u99 99),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3668,(R Z7291 u116 116),(R u65 Z31 65)⟩,⟨(R u79 Z785 79),Z4874,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 (R u98 Z1951 98) 104),(R Z5554 u90 90),(R u104 (R u98 Z1951 98) 104),(R u104 (R u98 Z1951 98) 104)⟩,⟨(R u49 Z2917 49),(R Z6718 u68 68),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z281,Z3861,(R Z7629 u46 46),Z281⟩,⟨Z1070,Z5025,Z1070,Z1070⟩,⟨Z2197,(R Z5748 u96 96),Z2197,Z2197⟩,⟨Z3094,(R (R Z6869 u68 68) u108 108),Z3094,Z3094⟩⟩,⟨⟨(R u42 Z472 42),(R Z4270 u96 96),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1287,Z5168,Z1287,Z1287⟩,⟨Z2454,(R Z6089 u116 116),Z2454,Z2454⟩,⟨(R u127 Z3251 127),(R Z7030 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4678,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1470 u30 30),(R Z5310 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2727 113),(R Z6415 u99 99),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3437,(R Z7168 u46 46),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3712,(R Z7373 u46 46),(R u1 Z91 1)⟩,⟨Z878,Z4917,Z878,Z878⟩,⟨Z1970,(R Z5583 u90 90),Z1970,Z1970⟩,⟨Z2966,(R (R Z6745 u68 68) u116 116),Z2966,Z2966⟩⟩,⟨⟨(R u15 Z308 15),Z3885,(R (R Z7678 u46 46) u108 108),(R u15 Z308 15)⟩,⟨(R u94 Z1110 94),Z5054,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2249,Z5823,Z2249,Z2249⟩,⟨(R u63 Z3128 63),(R Z6896 u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4374 u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1341,(R (R Z5223 u84 84) u90 90),Z1341,Z1341⟩,⟨(R u113 Z2527 113),Z6139,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3268 63),(R Z7050 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z704,Z4747,Z704,Z704⟩,⟨(R (R u94 (R Z1549 u90 90) 94) u96 96),Z5386,(R (R u94 (R Z1549 u90 90) 94) u96 96),(R (R u94 (R Z1549 u90 90) 94) u96 96)⟩,⟨Z2768,(R (R Z6584 u99 99) u108 108),Z2768,Z2768⟩,⟨Z3496,Z7189,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z194,Z3758,Z7433,Z194⟩,⟨Z961,Z4946,Z961,Z961⟩,⟨(R u104 (R u100 Z2069 100) 104),(R Z5659 u96 96),(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6767 u68 68),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4058,(R Z7786 u99 99),(R (R Z378 u24 24) u40 40)⟩,⟨(R u88 Z1156 88),Z5080,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2330,(R Z5955 u68 68),Z2330,Z2330⟩,⟨(R Z3198 u46 46),(R Z6929 u116 116),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨Z569,Z4438,Z569,Z569⟩,⟨Z1392,(R Z5249 u84 84),Z1392,Z1392⟩,⟨(R u113 Z2572 113),Z6186,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3319,Z7081,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z728 15),(R Z4775 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5459 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2811 63),Z6628,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3543,Z7226,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3618,(R Z7279 u46 46),(R u1 Z8 1)⟩,⟨(R u79 Z757 79),(R Z4827 u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1899,(R Z5529 u90 90),Z1899,Z1899⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6695 u46 46),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z258,Z3826,(R Z7609 u116 116),Z258⟩,⟨Z1025,Z4993,Z1025,Z1025⟩,⟨(R (R Z2134 u97 97) u106 106),(R Z5730 u96 96),(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨(R u127 Z3063 127),(R Z6823 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4209 u84 84) u96 96),(R Z7841 u116 116),(R u65 Z446 65)⟩,⟨Z1239,(R Z5140 u96 96),Z1239,Z1239⟩,⟨(R Z2397 u106 106),Z6035,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3234 63),Z6981,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),(R Z4546 u96 96),(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨Z1412,(R Z5288 u84 84),Z1412,Z1412⟩,⟨(R Z2668 u36 36),(R Z6280 u46 46),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3394,(R Z7143 u99 99),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3677,(R Z7328 u46 46),(R u1 Z37 1)⟩,⟨(R u79 Z791 79),Z4892,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u98 Z1956 98),(R Z5558 u90 90),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u49 Z2930 49),(R (R Z6726 u68 68) u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z290,Z3866,(R Z7654 u99 99),Z290⟩,⟨Z1075,Z5030,Z1075,Z1075⟩,⟨Z2211,(R Z5752 u96 96),Z2211,Z2211⟩,⟨Z3101,(R (R (R Z6874 u46 46) u68 68) u108 108),Z3101,Z3101⟩⟩,⟨⟨Z480,Z4306,Z480,Z480⟩,⟨Z1296,(R (R Z5194 u84 84) u90 90),Z1296,Z1296⟩,⟨(R (R Z2478 u40 40) u46 46),Z6099,(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u127 Z3255 127),(R Z7034 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4722,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u94 Z1479 94),(R (R Z5329 u90 90) u96 96),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2738 113),Z6445,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3456,Z7172,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3718,(R (R Z7392 u46 46) u116 116),(R u65 Z128 65)⟩,⟨Z888,(R (R Z4923 u84 84) u90 90),Z888,Z888⟩,⟨(R Z2002 u40 40),(R Z5587 u96 96),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u42 Z2975 42),(R Z6749 u68 68),(R u42 Z2975 42),(R u42 Z2975 42)⟩⟩,⟨⟨(R u79 Z340 79),Z3990,(R (R Z7682 u46 46) u116 116),(R u79 Z340 79)⟩,⟨(R u88 Z1115 88),(R (R Z5059 u84 84) u90 90),(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨(R u42 Z2258 42),Z5832,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u127 Z3151 127),Z6901,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z536,(R Z4385 u90 90),Z536,Z536⟩,⟨Z1366,(R (R Z5229 u84 84) u90 90),Z1366,Z1366⟩,⟨(R u113 Z2533 113),(R Z6150 u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3272 63),Z7055,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z708,(R Z4751 u84 84),Z708,Z708⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5406,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2776,(R Z6595 u99 99),Z2776,Z2776⟩,⟨Z3506,(R Z7198 u46 46),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3762,(R (R Z7479 u46 46) u108 108),(R u1 Z206 1)⟩,⟨(R Z967 u84 84),Z4951,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z5675,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u63 Z3019 63),(R (R Z6775 u46 46) u68 68),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4078 u96 96),(R (R Z7790 u99 99) u108 108),(R u88 Z393 88)⟩,⟨(R u88 Z1162 88),Z5086,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2343,(R Z5982 u68 68),Z2343,Z2343⟩,⟨(R (R Z3202 u30 30) u46 46),(R Z6941 u108 108),(R (R Z3202 u30 30) u46 46),(R (R Z3202 u30 30) u46 46)⟩⟩,⟨⟨Z581,Z4466,Z581,Z581⟩,⟨Z1396,(R (R Z5259 u84 84) u96 96),Z1396,Z1396⟩,⟨(R u113 Z2576 113),Z6211,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3323,Z7101,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z735 15),(R Z4781 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u106 106),(R Z5463 u96 96),(R (R u98 (R Z1763 u97 97) 98) u106 106),(R (R u98 (R Z1763 u97 97) 98) u106 106)⟩,⟨(R u63 Z2824 63),(R Z6663 u116 116),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3572,(R Z7234 u46 46),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,(R (R Z7283 u46 46) u108 108),(R u65 Z19 65)⟩,⟨(R u15 Z761 15),(R Z4851 u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1922 u97 97),(R (R Z5536 u90 90) u96 96),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u104 Z2888 104),(R Z6703 u116 116),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z263,Z3830,(R Z7620 u116 116),Z263⟩,⟨Z1046,(R Z5007 u96 96),Z1046,Z1046⟩,⟨(R u42 Z2146 42),(R Z5740 u96 96),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z3085,(R Z6827 u68 68),Z3085,Z3085⟩⟩,⟨⟨(R u65 Z452 65),(R Z4218 u84 84),(R (R Z7845 u46 46) u108 108),(R u65 Z452 65)⟩,⟨Z1259,(R Z5145 u96 96),Z1259,Z1259⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6067 u99 99),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3239 63),(R Z7007 u99 99),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4590,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1430,(R Z5300 u84 84),Z1430,Z1430⟩,⟨(R Z2672 u36 36),Z6286,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3403,Z7151,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3683,Z7337,(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4904 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u98 Z1961 98) 104),(R Z5565 u90 90),(R u104 (R u98 Z1961 98) 104),(R u104 (R u98 Z1961 98) 104)⟩,⟨(R u113 Z2946 113),(R Z6730 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z295,Z3875,(R Z7662 u108 108),Z295⟩,⟨Z1086,Z5043,Z1086,Z1086⟩,⟨(R (R Z2236 u99 99) u108 108),Z5805,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨(R Z3120 u108 108),(R (R (R Z6878 u46 46) u68 68) u116 116),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4326 u96 96),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1303,(R Z5202 u84 84),Z1303,Z1303⟩,⟨(R Z2503 u108 108),Z6106,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3259 127),Z7038,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4737 u90 90),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u94 Z1483 94),(R Z5364 u96 96),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2745 113),(R Z6474 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3464,(R Z7179 u99 99),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z152,Z3727,Z7397,Z152⟩,⟨(R Z915 u90 90),(R Z4929 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u104 (R u100 Z2057 100) 104),(R Z5605 u96 96),(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨(R u42 Z2981 42),(R Z6756 u68 68),(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4006 u96 96),(R Z7686 u116 116),(R u79 Z346 79)⟩,⟨(R u94 Z1119 94),(R Z5065 u84 84),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R Z2316 u46 46),Z5857,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u127 Z3162 127),Z6911,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4405 u90 90),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1375,(R (R Z5234 u84 84) u90 90),Z1375,Z1375⟩,⟨(R u113 (R Z2540 u97 97) 113),(R Z6156 u46 46),(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,⟨(R u127 Z3292 127),(R Z7063 u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u94 Z713 94),Z4759,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5415,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2796,(R Z6611 u108 108),Z2796,Z2796⟩,⟨Z3522,Z7215,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3767,(R Z7485 u46 46),(R u65 Z225 65)⟩,⟨Z974,(R Z4970 u90 90),Z974,Z974⟩,⟨(R u42 Z2084 42),Z5700,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u63 Z3030 63),(R Z6781 u68 68),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z406,Z4126,(R (R Z7795 u99 99) u116 116),Z406⟩,⟨(R u88 Z1211 88),(R Z5106 u90 90),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨Z2376,(R Z6007 u68 68),Z2376,Z2376⟩,⟨(R u94 Z3212 94),Z6959,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z587,(R Z4519 u96 96),Z587,Z587⟩,⟨Z1400,(R (R Z5264 u84 84) u96 96),Z1400,Z1400⟩,⟨(R u49 Z2598 49),(R Z6216 u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3327,Z7105,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z743 79),(R Z4788 u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1787 u36 36),Z5503,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2840 127),(R (R Z6676 u46 46) u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3578,(R Z7257 u99 99),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3651,(R (R Z7287 u46 46) u116 116),(R u65 Z24 65)⟩,⟨(R u15 Z765 15),(R Z4856 u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R (R Z1945 u34 34) u40 40) u46 46),(R (R Z5540 u90 90) u96 96),(R (R (R Z1945 u34 34) u40 40) u46 46),(R (R (R Z1945 u34 34) u40 40) u46 46)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6713 u68 68),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨Z271,Z3854,(R Z7625 u108 108),Z271⟩,⟨Z1053,(R Z5011 u96 96),Z1053,Z1053⟩,⟨(R (R u42 (R Z2161 u34 34) 42) u46 46),(R Z5744 u96 96),(R (R u42 (R Z2161 u34 34) 42) u46 46),(R (R u42 (R Z2161 u34 34) 42) u46 46)⟩,⟨Z3089,(R (R Z6858 u68 68) u108 108),Z3089,Z3089⟩⟩,⟨⟨Z465,(R Z4239 u84 84),(R (R Z7849 u46 46) u116 116),Z465⟩,⟨(R Z1282 u90 90),Z5159,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6083 u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3247 63),Z7026,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4610,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5304 u84 84),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u49 Z2706 49),(R Z6335 u46 46),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3432,(R (R Z7164 u108 108) u116 116),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3697,(R (R Z7365 u99 99) u108 108),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4910 u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z1965 104),(R Z5579 u90 90),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u113 Z2955 113),(R Z6736 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z299,Z3879,(R Z7674 u46 46),Z299⟩,⟨(R u94 (R u88 Z1104 88) 94),Z5049,(R u94 (R u88 Z1104 88) 94),(R u94 (R u88 Z1104 88) 94)⟩,⟨(R u42 Z2243 42),Z5813,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3124,(R Z6883 u68 68),Z3124,Z3124⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z4358,(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R Z1310 u30 30),(R (R Z5208 u84 84) u90 90),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u49 Z2522 49),Z6119,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3264,Z7045,Z3264,Z3264⟩⟩,⟨⟨(R (R Z696 u30 30) u46 46),Z4742,(R (R Z696 u30 30) u46 46),(R (R Z696 u30 30) u46 46)⟩,⟨(R u94 Z1536 94),(R Z5369 u96 96),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2763,(R Z6571 u99 99),Z2763,Z2763⟩,⟨Z3489,(R Z7184 u46 46),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3738,Z7422,(R Z163 u36 36)⟩,⟨Z939,(R Z4935 u84 84),Z939,Z939⟩,⟨(R u104 (R u100 Z2063 100) 104),Z5648,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨Z3002,(R (R Z6761 u68 68) u116 116),Z3002,Z3002⟩⟩,⟨⟨Z364,Z4026,(R (R Z7773 u99 99) u116 116),Z364⟩,⟨Z1129,(R Z5071 u84 84),Z1129,Z1129⟩,⟨Z2326,Z5868,Z2326,Z2326⟩,⟨(R u127 Z3166 127),Z6915,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4418 u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1387,(R Z5244 u84 84),Z1387,Z1387⟩,⟨(R u49 Z2545 49),Z6164,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3298 127),Z7067,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u94 Z717 94),(R Z4768 u84 84),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R Z1629 u30 30),(R Z5427 u90 90),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2804,(R Z6618 u116 116),Z2804,Z2804⟩,⟨Z3536,(R Z7222 u108 108),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3793,Z7576,(R u65 Z233 65)⟩,⟨Z984,(R Z4977 u90 90),Z984,Z984⟩,⟨(R u42 Z2090 42),(R Z5721 u96 96),(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R u127 Z3045 127),(R Z6810 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4142,(R (R Z7809 u108 108) u116 116),(R u1 Z420 1)⟩,⟨(R (R u88 (R Z1229 u84 84) 88) u96 96),(R Z5112 u90 90),(R (R u88 (R Z1229 u84 84) 88) u96 96),(R (R u88 (R Z1229 u84 84) 88) u96 96)⟩,⟨Z2383,(R (R Z6012 u68 68) u108 108),Z2383,Z2383⟩,⟨(R u94 Z3218 94),(R Z6968 u116 116),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨Z591,(R Z4530 u96 96),Z591,Z591⟩,⟨Z1404,(R Z5277 u84 84),Z1404,Z1404⟩,⟨(R u113 Z2633 113),Z6231,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3353,(R Z7114 u46 46),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4815 u90 90) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1873,(R Z5517 u90 90),Z1873,Z1873⟩,⟨(R u127 Z2849 127),(R Z6681 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3593,(R Z7263 u99 99),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3615,(R Z7269 u116 116),(R u1 Z4 1)⟩,⟨(R u79 Z752 79),(R Z4823 u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1894,(R Z5524 u90 90),Z1894,Z1894⟩,⟨Z2860,(R (R Z6690 u46 46) u116 116),Z2860,Z2860⟩⟩,⟨⟨Z247,Z3813,(R Z7604 u99 99),Z247⟩,⟨(R Z992 u24 24),Z4987,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R (R Z2130 u97 97) u106 106),(R Z5727 u96 96),(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨(R u127 Z3057 127),(R Z6817 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4155,(R (R Z7833 u46 46) u108 108),(R u65 Z437 65)⟩,⟨(R (R u88 (R Z1234 u84 84) 88) u96 96),Z5125,(R (R u88 (R Z1234 u84 84) 88) u96 96),(R (R u88 (R Z1234 u84 84) 88) u96 96)⟩,⟨Z2394,(R Z6027 u68 68),Z2394,Z2394⟩,⟨Z3224,(R Z6978 u46 46),Z3224,Z3224⟩⟩,⟨⟨(R Z614 u108 108),(R Z4542 u96 96),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1409,(R Z5283 u84 84),Z1409,Z1409⟩,⟨Z2660,Z6270,Z2660,Z2660⟩,⟨Z3378,(R (R Z7140 u99 99) u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3670,Z7292,(R (R u65 Z34 65) u97 97)⟩,⟨(R u79 Z786 79),Z4875,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z1952 104),(R Z5555 u90 90),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u49 Z2920 49),(R Z6719 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z282,Z3862,(R Z7630 u116 116),Z282⟩,⟨Z1071,Z5026,Z1071,Z1071⟩,⟨Z2198,(R Z5749 u96 96),Z2198,Z2198⟩,⟨Z3095,(R (R Z6870 u46 46) u68 68),Z3095,Z3095⟩⟩,⟨⟨(R u42 Z475 42),Z4290,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1290,Z5179,Z1290,Z1290⟩,⟨(R (R Z2475 u40 40) u46 46),(R Z6090 u116 116),(R (R Z2475 u40 40) u46 46),(R (R Z2475 u40 40) u46 46)⟩,⟨(R u127 Z3252 127),(R (R Z7031 u46 46) u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4698,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1471 u30 30),(R Z5311 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2731 113),(R Z6430 u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3451,(R Z7169 u46 46),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3713,(R Z7374 u116 116),(R u1 Z92 1)⟩,⟨Z879,Z4918,Z879,Z879⟩,⟨Z1977,(R Z5584 u90 90),Z1977,Z1977⟩,⟨(R u42 Z2968 42),(R Z6746 u68 68),(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R u15 Z309 15),Z3886,(R (R Z7679 u108 108) u116 116),(R u15 Z309 15)⟩,⟨(R u94 Z1111 94),Z5055,(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨Z2252,Z5824,Z2252,Z2252⟩,⟨(R u63 Z3136 63),(R Z6897 u46 46),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4377 u90 90) u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1356,(R (R (R Z5224 u84 84) u90 90) u96 96),Z1356,Z1356⟩,⟨(R u113 Z2529 113),Z6140,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3269 63),Z7051,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u94 Z705 94),Z4748,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R (R u94 Z1550 94) u96 96),Z5388,(R (R u94 Z1550 94) u96 96),(R (R u94 Z1550 94) u96 96)⟩,⟨Z2769,(R (R Z6587 u46 46) u99 99),Z2769,Z2769⟩,⟨Z3498,Z7190,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3759,(R Z7459 u99 99),(R u1 Z199 1)⟩,⟨(R Z964 u84 84),Z4948,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z2072 104),(R Z5660 u96 96),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6771 u68 68),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4062,(R (R (R Z7787 u46 46) u99 99) u108 108),(R (R Z379 u24 24) u40 40)⟩,⟨(R u88 Z1158 88),Z5082,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2338,(R Z5959 u68 68),Z2338,Z2338⟩,⟨(R Z3199 u30 30),Z6931,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z574,Z4450,Z574,Z574⟩,⟨Z1393,(R Z5250 u84 84),Z1393,Z1393⟩,⟨(R u113 (R u98 Z2573 98) 113),(R Z6199 u99 99),(R u113 (R u98 Z2573 98) 113),(R u113 (R u98 Z2573 98) 113)⟩,⟨Z3320,Z7095,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z730 15),(R Z4776 u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u100 (R u98 Z1750 98) 100),(R Z5460 u96 96),(R u100 (R u98 Z1750 98) 100),(R u100 (R u98 Z1750 98) 100)⟩,⟨(R u63 Z2814 63),(R Z6655 u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3553,(R Z7229 u99 99),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3619,(R Z7280 u116 116),(R u1 Z9 1)⟩,⟨Z758,Z4836,Z758,Z758⟩,⟨(R Z1918 u97 97),(R Z5531 u90 90),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6696 u46 46),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z260,Z3827,Z7611,Z260⟩,⟨Z1037,(R Z5003 u96 96),Z1037,Z1037⟩,⟨(R Z2135 u97 97),(R Z5731 u96 96),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3068,(R (R Z6824 u68 68) u108 108),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4210 u84 84) u96 96),Z7842,(R u65 Z447 65)⟩,⟨Z1242,(R Z5142 u96 96),Z1242,Z1242⟩,⟨Z2398,Z6038,Z2398,Z2398⟩,⟨(R u63 Z3235 63),(R (R Z7004 u99 99) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z618,(R Z4547 u96 96),Z618,Z618⟩,⟨Z1413,(R Z5289 u84 84),Z1413,Z1413⟩,⟨Z2669,(R Z6282 u116 116),Z2669,Z2669⟩,⟨Z3395,(R Z7144 u99 99),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3679,(R Z7329 u116 116),(R u1 Z38 1)⟩,⟨(R Z810 u96 96),Z4893,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u98 Z1957 98),(R Z5562 u90 90),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u49 Z2932 49),(R (R Z6727 u46 46) u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z291,Z3868,(R (R Z7655 u99 99) u108 108),Z291⟩,⟨Z1076,Z5032,Z1076,Z1076⟩,⟨Z2212,Z5790,Z2212,Z2212⟩,⟨Z3110,(R (R (R Z6875 u68 68) u108 108) u116 116),Z3110,Z3110⟩⟩,⟨⟨Z486,(R Z4314 u90 90),Z486,Z486⟩,⟨Z1297,(R Z5195 u84 84),Z1297,Z1297⟩,⟨(R Z2479 u40 40),Z6100,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3256 127),(R Z7035 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4726,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u94 Z1480 94),(R Z5331 u90 90),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2739 113),Z6447,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3458,Z7173,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),Z3719,(R Z7394 u46 46),(R (R Z139 u68 68) u99 99)⟩,⟨Z889,(R Z4924 u84 84),Z889,Z889⟩,⟨(R u104 Z2006 104),(R Z5599 u96 96),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u42 Z2977 42),(R Z6751 u68 68),(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u79 Z341 79),(R Z3994 u90 90),(R Z7683 u46 46),(R u79 Z341 79)⟩,⟨(R u94 (R u88 Z1116 88) 94),(R Z5060 u84 84),(R u94 (R u88 Z1116 88) 94),(R u94 (R u88 Z1116 88) 94)⟩,⟨Z2261,Z5833,Z2261,Z2261⟩,⟨(R u127 Z3152 127),Z6904,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4387 u90 90),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1369,(R (R Z5230 u84 84) u90 90),Z1369,Z1369⟩,⟨(R u113 Z2534 113),(R Z6151 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3273 63),(R Z7059 u99 99),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u94 Z709 94),Z4752,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5412,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2778,(R Z6599 u99 99),Z2778,Z2778⟩,⟨Z3510,(R Z7199 u116 116),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3763,(R Z7481 u108 108),(R u1 Z211 1)⟩,⟨Z969,(R Z4955 u96 96),Z969,Z969⟩,⟨(R u104 Z2076 104),Z5676,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u63 Z3023 63),(R (R Z6776 u68 68) u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4079 u96 96),(R (R (R Z7791 u46 46) u99 99) u116 116),(R u104 Z394 104)⟩,⟨(R u88 Z1165 88),Z5100,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2344,(R (R Z5995 u68 68) u99 99),Z2344,Z2344⟩,⟨(R (R Z3203 u30 30) u46 46),(R Z6942 u46 46),(R (R Z3203 u30 30) u46 46),(R (R Z3203 u30 30) u46 46)⟩⟩,⟨⟨Z583,Z4502,Z583,Z583⟩,⟨Z1397,(R (R Z5260 u84 84) u96 96),Z1397,Z1397⟩,⟨(R u113 (R u98 Z2577 98) 113),Z6212,(R u113 (R u98 Z2577 98) 113),(R u113 (R u98 Z2577 98) 113)⟩,⟨Z3324,(R Z7102 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z737 15),(R Z4782 u84 84),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1782,Z5475,Z1782,Z1782⟩,⟨(R u63 Z2826 63),(R Z6664 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3574,(R Z7235 u116 116),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3645,(R (R Z7284 u108 108) u116 116),(R u65 Z20 65)⟩,⟨(R u15 Z762 15),(R Z4853 u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1923 u97 97),(R (R Z5537 u90 90) u96 96),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u88 Z2889 88),(R Z6707 u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z267,Z3831,Z7622,Z267⟩,⟨Z1048,(R Z5008 u96 96),Z1048,Z1048⟩,⟨(R u42 Z2152 42),(R Z5741 u96 96),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨Z3086,(R Z6828 u68 68),Z3086,Z3086⟩⟩,⟨⟨Z455,(R Z4219 u84 84),(R (R Z7846 u108 108) u116 116),Z455⟩,⟨Z1261,(R Z5146 u96 96),Z1261,Z1261⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6068 u99 99),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3241 63),(R Z7008 u99 99),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4605,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R Z5301 u84 84),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R Z2673 u36 36),Z6290,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3417,(R Z7159 u46 46),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3684,(R Z7338 u108 108),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4905,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u98 Z1962 98) 104),(R Z5573 u90 90),(R u104 (R u98 Z1962 98) 104),(R u104 (R u98 Z1962 98) 104)⟩,⟨(R u113 Z2947 113),(R Z6731 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z296,Z3876,(R Z7663 u46 46),Z296⟩,⟨Z1095,Z5044,Z1095,Z1095⟩,⟨(R (R Z2237 u99 99) u108 108),Z5807,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R Z6880 u46 46) u68 68),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4346,(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1304,(R Z5204 u84 84),Z1304,Z1304⟩,⟨(R u49 Z2509 49),Z6111,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3260 127),Z7040,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z693 u46 46),Z4738,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1499,(R Z5365 u96 96),Z1499,Z1499⟩,⟨Z2750,(R Z6476 u108 108),Z2750,Z2750⟩,⟨Z3465,Z7180,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z153,Z3729,Z7411,Z153⟩,⟨Z917,(R Z4931 u84 84),Z917,Z917⟩,⟨(R u104 Z2058 104),(R Z5606 u96 96),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u42 Z2984 42),(R Z6758 u68 68),(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨Z349,(R Z4007 u96 96),Z7687,Z349⟩,⟨(R u94 Z1120 94),(R Z5068 u84 84),(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨(R Z2317 u46 46),Z5858,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u127 Z3163 127),(R Z6912 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4406 u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1376,(R (R Z5236 u84 84) u96 96),Z1376,Z1376⟩,⟨Z2541,(R Z6159 u116 116),Z2541,Z2541⟩,⟨(R u127 Z3293 127),(R Z7064 u46 46),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u94 Z714 94),Z4764,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5417,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2801,(R Z6612 u108 108),Z2801,Z2801⟩,⟨Z3524,(R Z7218 u99 99),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3769,(R Z7486 u116 116),(R u65 Z226 65)⟩,⟨Z978,(R Z4973 u90 90),Z978,Z978⟩,⟨(R u42 Z2086 42),(R Z5717 u96 96),(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u63 Z3031 63),(R (R Z6790 u68 68) u116 116),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4130,(R Z7796 u99 99),(R u1 Z408 1)⟩,⟨(R u88 Z1212 88),(R Z5107 u90 90),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2377,(R Z6008 u68 68),Z2377,Z2377⟩,⟨(R u94 Z3213 94),Z6965,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z588,(R Z4521 u96 96),Z588,Z588⟩,⟨Z1401,(R (R Z5265 u84 84) u96 96),Z1401,Z1401⟩,⟨(R u49 Z2608 49),(R Z6219 u46 46),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3328,Z7106,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z744 79),Z4795,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1788 u36 36),(R Z5509 u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2841 127),(R (R Z6678 u108 108) u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3579,(R Z7259 u99 99),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3661,(R Z7288 u46 46),(R u65 Z25 65)⟩,⟨(R u15 Z766 15),(R Z4857 u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R (R Z1946 u34 34) u40 40) u46 46),(R (R Z5541 u90 90) u96 96),(R (R (R Z1946 u34 34) u40 40) u46 46),(R (R (R Z1946 u34 34) u40 40) u46 46)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6714 u68 68),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z272,Z3858,(R Z7626 u108 108),Z272⟩,⟨Z1063,Z5021,Z1063,Z1063⟩,⟨(R (R u42 (R Z2162 u34 34) 42) u46 46),(R Z5745 u96 96),(R (R u42 (R Z2162 u34 34) 42) u46 46),(R (R u42 (R Z2162 u34 34) 42) u46 46)⟩,⟨Z3091,(R (R Z6859 u46 46) u68 68),Z3091,Z3091⟩⟩,⟨⟨(R u42 Z466 42),(R Z4242 u84 84),(R (R Z7850 u46 46) u116 116),(R u42 Z466 42)⟩,⟨(R Z1283 u90 90),Z5161,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6084 u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3248 127),(R (R Z7027 u46 46) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4634,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R Z5307 u84 84),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R u49 Z2707 49),(R Z6336 u46 46),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3433,(R Z7165 u108 108),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3707,(R (R Z7366 u46 46) u99 99),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4912,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z1966 104),(R Z5580 u90 90),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u113 Z2956 113),(R Z6740 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z300,Z3880,(R Z7675 u116 116),Z300⟩,⟨(R u88 Z1105 88),Z5051,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u42 Z2245 42),Z5814,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u63 Z3125 63),Z6884,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z512,Z4362,Z512,Z512⟩,⟨(R Z1311 u30 30),(R (R Z5211 u84 84) u96 96),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u49 Z2524 49),Z6120,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3265 63),Z7047,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z697 u30 30) u46 46),Z4743,(R (R Z697 u30 30) u46 46),(R (R Z697 u30 30) u46 46)⟩,⟨(R u94 Z1546 94),(R Z5370 u96 96),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2764,(R Z6579 u99 99),Z2764,Z2764⟩,⟨Z3491,(R Z7185 u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3739,(R Z7429 u108 108),(R Z164 u36 36)⟩,⟨Z940,(R Z4936 u84 84),Z940,Z940⟩,⟨(R u104 Z2066 104),(R Z5654 u96 96),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R Z3012 u106 106),(R Z6762 u68 68),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z375 u40 40),Z4034,(R Z7775 u99 99),(R Z375 u40 40)⟩,⟨(R Z1150 u24 24),(R Z5072 u84 84),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2327,Z5869,Z2327,Z2327⟩,⟨Z3175,Z6916,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z557 79),Z4422,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1388,(R Z5245 u84 84),Z1388,Z1388⟩,⟨(R u49 Z2546 49),Z6168,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R Z3316 u96 96),Z7069,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨Z719,(R (R Z4770 u84 84) u90 90),Z719,Z719⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5430 u90 90),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2805,(R Z6619 u116 116),Z2805,Z2805⟩,⟨Z3538,(R Z7223 u46 46),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3794,(R Z7597 u99 99),(R u65 Z237 65)⟩,⟨Z985,(R Z4978 u90 90),Z985,Z985⟩,⟨(R u42 Z2093 42),(R Z5722 u96 96),(R u42 Z2093 42),(R u42 Z2093 42)⟩,⟨(R u127 Z3049 127),(R Z6812 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4145 u96 96),(R Z7811 u108 108),(R u1 Z424 1)⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u96 96),(R Z5113 u90 90),(R (R u88 (R Z1230 u84 84) 88) u96 96),(R (R u88 (R Z1230 u84 84) 88) u96 96)⟩,⟨Z2384,(R (R Z6015 u46 46) u68 68),Z2384,Z2384⟩,⟨(R u94 Z3219 94),Z6970,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z594,(R Z4537 u96 96),Z594,Z594⟩,⟨Z1405,(R Z5279 u84 84),Z1405,Z1405⟩,⟨(R u113 Z2635 113),Z6232,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3357,(R Z7115 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z748 79),(R Z4817 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1886,(R Z5519 u90 90),Z1886,Z1886⟩,⟨(R u127 Z2850 127),(R Z6682 u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3595,(R Z7264 u99 99),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3616,Z7271,(R u1 Z6 1)⟩,⟨(R u79 Z753 79),(R Z4824 u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1896,(R Z5527 u90 90),Z1896,Z1896⟩,⟨Z2870,(R (R Z6691 u46 46) u116 116),Z2870,Z2870⟩⟩,⟨⟨Z249,Z3817,Z7606,Z249⟩,⟨(R Z995 u24 24),Z4989,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R (R Z2131 u97 97) u106 106),(R Z5728 u96 96),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨(R u127 Z3061 127),(R (R Z6820 u68 68) u99 99),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4178,(R (R Z7837 u46 46) u116 116),(R u65 Z440 65)⟩,⟨Z1235,(R Z5127 u96 96),Z1235,Z1235⟩,⟨(R Z2395 u106 106),Z6031,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u63 Z3232 63),(R Z6979 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R Z4543 u96 96),(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨Z1410,(R Z5284 u84 84),Z1410,Z1410⟩,⟨Z2662,(R Z6274 u108 108),Z2662,Z2662⟩,⟨Z3380,(R (R Z7141 u46 46) u99 99),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z35,Z3672,Z7294,Z35⟩,⟨(R u79 Z788 79),Z4879,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z1954 104),(R Z5556 u90 90),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u49 Z2921 49),(R (R Z6722 u68 68) u99 99),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z284,Z3863,(R Z7631 u116 116),Z284⟩,⟨Z1072,Z5027,Z1072,Z1072⟩,⟨Z2203,(R Z5750 u96 96),Z2203,Z2203⟩,⟨Z3096,(R (R Z6871 u68 68) u116 116),Z3096,Z3096⟩⟩,⟨⟨(R u42 Z478 42),Z4294,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1291,Z5181,Z1291,Z1291⟩,⟨(R (R Z2476 u40 40) u46 46),(R Z6091 u116 116),(R (R Z2476 u40 40) u46 46),(R (R Z2476 u40 40) u46 46)⟩,⟨(R u127 Z3253 127),(R Z7032 u46 46),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4710,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1473,(R Z5312 u84 84),Z1473,Z1473⟩,⟨(R u113 Z2732 113),(R Z6432 u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3452,(R Z7170 u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3715,(R (R Z7389 u108 108) u116 116),(R u1 Z104 1)⟩,⟨Z881,Z4919,Z881,Z881⟩,⟨(R Z1998 u40 40),(R Z5585 u90 90),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u42 Z2971 42),(R Z6747 u68 68),(R u42 Z2971 42),(R u42 Z2971 42)⟩⟩,⟨⟨(R u15 Z320 15),Z3963,(R Z7680 u108 108),(R u15 Z320 15)⟩,⟨(R u94 (R u88 Z1113 88) 94),Z5056,(R u94 (R u88 Z1113 88) 94),(R u94 (R u88 Z1113 88) 94)⟩,⟨(R u42 Z2254 42),Z5827,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u63 Z3137 63),(R Z6898 u116 116),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4378 u90 90) u96 96),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1362,(R (R Z5226 u84 84) u90 90),Z1362,Z1362⟩,⟨(R u113 Z2530 113),Z6147,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3270 63),Z7052,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z706,Z4749,Z706,Z706⟩,⟨(R (R u94 (R Z1552 u90 90) 94) u96 96),Z5393,(R (R u94 (R Z1552 u90 90) 94) u96 96),(R (R u94 (R Z1552 u90 90) 94) u96 96)⟩,⟨Z2773,(R (R Z6588 u46 46) u99 99),Z2773,Z2773⟩,⟨Z3501,(R Z7193 u99 99),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3760,Z7462,(R u1 Z200 1)⟩,⟨(R Z965 u84 84),Z4949,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z5661 u96 96),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6773 u68 68),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4066 u90 90),(R (R (R Z7788 u99 99) u108 108) u116 116),(R u88 Z382 88)⟩,⟨(R u88 Z1159 88),Z5084,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2339,(R Z5962 u68 68),Z2339,Z2339⟩,⟨(R (R Z3200 u30 30) u46 46),Z6934,(R (R Z3200 u30 30) u46 46),(R (R Z3200 u30 30) u46 46)⟩⟩,⟨⟨Z579,Z4454,Z579,Z579⟩,⟨Z1394,(R Z5254 u84 84),Z1394,Z1394⟩,⟨(R u113 Z2574 113),(R Z6200 u99 99),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3321,(R Z7098 u99 99),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z731 15),(R Z4779 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 (R u98 Z1751 98) 100),(R Z5461 u96 96),(R u100 (R u98 Z1751 98) 100),(R u100 (R u98 Z1751 98) 100)⟩,⟨(R u63 Z2815 63),(R Z6659 u46 46),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3559,Z7232,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3620,Z7281,(R u1 Z12 1)⟩,⟨(R u15 Z759 15),(R Z4838 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1919 u97 97),(R (R Z5533 u90 90) u96 96),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6699 u46 46),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z261,Z3828,(R Z7618 u108 108),Z261⟩,⟨Z1038,(R Z5004 u96 96),Z1038,Z1038⟩,⟨(R u42 Z2139 42),(R Z5738 u96 96),(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨Z3071,(R (R Z6825 u46 46) u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4211 u84 84) u96 96),(R (R (R Z7843 u46 46) u108 108) u116 116),(R u65 Z449 65)⟩,⟨Z1245,(R Z5143 u96 96),Z1245,Z1245⟩,⟨(R Z2399 u106 106),Z6040,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 Z3237 63),(R (R Z7005 u46 46) u99 99),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4549 u96 96),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1414,(R Z5291 u84 84),Z1414,Z1414⟩,⟨(R Z2670 u36 36),(R Z6283 u116 116),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3397,(R Z7147 u108 108),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3680,Z7330,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4899,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1959,(R Z5563 u90 90),Z1959,Z1959⟩,⟨(R u113 Z2940 113),(R (R Z6728 u68 68) u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z293,Z3873,(R (R Z7657 u99 99) u116 116),Z293⟩,⟨Z1082,Z5034,Z1082,Z1082⟩,⟨Z2214,Z5792,Z2214,Z2214⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R Z6876 u68 68) u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z496,Z4318,Z496,Z496⟩,⟨Z1298,(R (R Z5197 u84 84) u96 96),Z1298,Z1298⟩,⟨(R u104 Z2494 104),Z6103,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3257 127),Z7036,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z671,Z4733,Z671,Z671⟩,⟨(R u94 Z1481 94),(R Z5336 u90 90),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2743 113),Z6448,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3460,Z7175,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z146,Z3722,(R Z7395 u116 116),Z146⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4926 u84 84) u96 96),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u104 Z2007 104),(R Z5603 u96 96),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2978,(R Z6752 u68 68),Z2978,Z2978⟩⟩,⟨⟨(R u79 Z343 79),Z3998,(R Z7684 u46 46),(R u79 Z343 79)⟩,⟨(R u94 (R u88 Z1117 88) 94),(R (R Z5062 u84 84) u96 96),(R u94 (R u88 Z1117 88) 94),(R u94 (R u88 Z1117 88) 94)⟩,⟨(R Z2267 u36 36),Z5837,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u127 Z3153 127),Z6905,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4390 u90 90),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1370,(R (R Z5231 u84 84) u90 90),Z1370,Z1370⟩,⟨(R u113 Z2536 113),(R Z6152 u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3274 63),Z7060,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z710,(R Z4754 u90 90),Z710,Z710⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5413,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2787,(R Z6600 u99 99),Z2787,Z2787⟩,⟨Z3517,Z7200,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3764,(R (R Z7483 u46 46) u116 116),(R u1 Z213 1)⟩,⟨Z972,(R Z4966 u90 90),Z972,Z972⟩,⟨(R u104 Z2080 104),Z5683,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u63 Z3024 63),(R Z6777 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4106,(R (R Z7793 u46 46) u99 99),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1167,(R Z5102 u90 90),Z1167,Z1167⟩,⟨Z2345,(R (R Z5996 u68 68) u99 99),Z2345,Z2345⟩,⟨Z3209,(R Z6943 u116 116),Z3209,Z3209⟩⟩,⟨⟨Z585,(R Z4517 u96 96),Z585,Z585⟩,⟨Z1398,(R (R Z5262 u84 84) u96 96),Z1398,Z1398⟩,⟨Z2594,(R Z6214 u108 108),Z2594,Z2594⟩,⟨Z3325,(R Z7103 u46 46),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z741 15),(R Z4783 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1783,Z5477,Z1783,Z1783⟩,⟨(R u127 Z2834 127),(R (R Z6674 u46 46) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3575,Z7236,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,(R Z7285 u108 108),(R u65 Z21 65)⟩,⟨(R u15 Z763 15),(R Z4854 u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1924,(R (R Z5538 u90 90) u96 96),Z1924,Z1924⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6708 u116 116),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z268,Z3832,(R (R Z7623 u46 46) u108 108),Z268⟩,⟨Z1049,(R Z5009 u96 96),Z1049,Z1049⟩,⟨(R (R u42 (R Z2157 u34 34) 42) u46 46),(R Z5742 u96 96),(R (R u42 (R Z2157 u34 34) 42) u46 46),(R (R u42 (R Z2157 u34 34) 42) u46 46)⟩,⟨Z3087,(R (R (R Z6851 u68 68) u99 99) u108 108),Z3087,Z3087⟩⟩,⟨⟨Z459,(R Z4237 u84 84),(R (R Z7847 u108 108) u116 116),Z459⟩,⟨Z1273,(R Z5147 u96 96),Z1273,Z1273⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6071,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3242 63),(R Z7013 u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4606,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5302 u84 84),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2700,(R Z6330 u108 108),Z2700,Z2700⟩,⟨Z3418,(R Z7160 u116 116),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3686,(R Z7340 u116 116),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4907 u90 90),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 (R u98 Z1963 98) 104),(R Z5574 u90 90),(R u104 (R u98 Z1963 98) 104),(R u104 (R u98 Z1963 98) 104)⟩,⟨(R u113 Z2952 113),(R Z6732 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z297,Z3877,(R Z7664 u116 116),Z297⟩,⟨(R (R Z1102 u24 24) u30 30),Z5045,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R Z2238 u108 108),Z5811,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3122 u108 108) u116 116),(R (R Z6881 u68 68) u116 116),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4350,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1308,(R Z5205 u84 84),Z1308,Z1308⟩,⟨(R u49 Z2514 49),Z6112,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3261 127),Z7041,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R Z694 u30 30) u46 46),Z4739,(R (R Z694 u30 30) u46 46),(R (R Z694 u30 30) u46 46)⟩,⟨(R u94 Z1534 94),(R Z5367 u96 96),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2753,(R Z6482 u116 116),Z2753,Z2753⟩,⟨Z3467,Z7182,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z158,Z3733,(R Z7418 u108 108),Z158⟩,⟨Z922,(R Z4933 u84 84),Z922,Z922⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5621,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨Z2987,(R (R Z6759 u68 68) u108 108),Z2987,Z2987⟩⟩,⟨⟨Z353,Z4014,(R (R Z7771 u99 99) u108 108),Z353⟩,⟨Z1121,(R Z5069 u84 84),Z1121,Z1121⟩,⟨(R Z2318 u46 46),Z5859,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u127 Z3164 127),(R Z6913 u46 46),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4407 u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1381,(R Z5238 u84 84),Z1381,Z1381⟩,⟨(R u49 Z2542 49),(R Z6160 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3295 127),(R Z7065 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z715,Z4765,Z715,Z715⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5418 u90 90),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨Z2802,(R Z6615 u46 46),Z2802,Z2802⟩,⟨Z3525,Z7219,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3773,(R Z7573 u108 108),(R u65 Z227 65)⟩,⟨Z979,(R Z4975 u90 90),Z979,Z979⟩,⟨(R u42 Z2087 42),(R Z5719 u96 96),(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R u63 Z3036 63),(R Z6791 u68 68),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4134 u90 90),(R Z7805 u116 116),(R u1 Z414 1)⟩,⟨(R u88 Z1218 88),(R Z5109 u90 90),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2378,(R (R Z6010 u68 68) u108 108),Z2378,Z2378⟩,⟨Z3215,(R Z6966 u108 108),Z3215,Z3215⟩⟩,⟨⟨Z589,(R Z4522 u96 96),Z589,Z589⟩,⟨Z1402,(R (R Z5266 u84 84) u96 96),Z1402,Z1402⟩,⟨(R u49 Z2609 49),(R Z6220 u46 46),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3351,(R Z7109 u99 99),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z745 79),Z4797,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1789 u36 36),(R (R Z5510 u90 90) u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2846 127),(R (R Z6679 u108 108) u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3585,(R (R Z7260 u99 99) u108 108),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3663,(R Z7289 u46 46),(R u65 Z28 65)⟩,⟨(R u15 Z767 15),(R Z4858 u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z5551 u90 90),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨Z2912,(R Z6715 u68 68),Z2912,Z2912⟩⟩,⟨⟨Z273,Z3859,(R (R Z7627 u46 46) u116 116),Z273⟩,⟨Z1064,Z5023,Z1064,Z1064⟩,⟨Z2189,(R Z5746 u96 96),Z2189,Z2189⟩,⟨Z3092,(R (R Z6860 u68 68) u116 116),Z3092,Z3092⟩⟩,⟨⟨(R u42 Z469 42),(R Z4258 u90 90),(R Z7851 u46 46),(R u42 Z469 42)⟩,⟨(R Z1285 u90 90),Z5162,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6087 u46 46),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3249 127),(R (R Z7028 u108 108) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4638,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1447,(R Z5308 u84 84),Z1447,Z1447⟩,⟨(R u49 Z2717 49),(R Z6339 u116 116),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3434,(R Z7166 u108 108),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3708,(R Z7369 u99 99),(R u98 (R u65 Z71 65) 98)⟩,⟨Z864,Z4913,Z864,Z864⟩,⟨(R u98 Z1968 98),(R Z5581 u90 90),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u113 Z2958 113),(R (R Z6743 u68 68) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3881,Z7676,(R u15 Z302 15)⟩,⟨(R u88 Z1106 88),Z5052,(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R u42 Z2246 42),Z5815,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u63 Z3126 63),Z6885,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4366,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1313 u30 30),(R Z5218 u84 84),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u113 Z2525 113),(R Z6135 u99 99),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3266 63),(R Z7048 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z702,Z4745,Z702,Z702⟩,⟨(R (R u94 (R Z1547 u90 90) 94) u96 96),(R Z5371 u96 96),(R (R u94 (R Z1547 u90 90) 94) u96 96),(R (R u94 (R Z1547 u90 90) 94) u96 96)⟩,⟨Z2765,(R Z6580 u99 99),Z2765,Z2765⟩,⟨Z3493,Z7186,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3741,(R Z7431 u116 116),(R Z165 u36 36)⟩,⟨Z941,(R Z4938 u90 90),Z941,Z941⟩,⟨(R u104 (R u100 Z2067 100) 104),(R Z5657 u96 96),(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R Z3013 u90 90),(R Z6763 u68 68),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4038,(R (R Z7782 u99 99) u108 108),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1153 u24 24),(R Z5074 u90 90),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2328,Z5870,Z2328,Z2328⟩,⟨Z3177,Z6917,Z3177,Z3177⟩⟩,⟨⟨Z562,(R Z4426 u96 96),Z562,Z562⟩,⟨Z1389,(R Z5246 u84 84),Z1389,Z1389⟩,⟨(R u49 Z2548 49),Z6170,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3317,Z7074,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z726 15),(R Z4772 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5455 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2806,Z6623,Z2806,Z2806⟩,⟨Z3539,(R Z7224 u116 116),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3799,(R Z7599 u99 99),(R u65 Z238 65)⟩,⟨Z986,(R Z4980 u96 96),Z986,Z986⟩,⟨Z2099,(R Z5723 u96 96),Z2099,Z2099⟩,⟨(R u127 Z3050 127),(R (R Z6813 u68 68) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4146 u96 96),(R (R Z7812 u46 46) u116 116),(R u1 Z426 1)⟩,⟨(R u88 (R Z1231 u84 84) 88),(R Z5114 u90 90),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2388,(R (R Z6016 u46 46) u68 68),Z2388,Z2388⟩,⟨(R u94 Z3221 94),(R Z6973 u99 99),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨Z603,(R Z4538 u96 96),Z603,Z603⟩,⟨Z1406,(R Z5280 u84 84),Z1406,Z1406⟩,⟨Z2652,Z6234,Z2652,Z2652⟩,⟨Z3359,Z7116,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z749 79),(R Z4818 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1887,(R Z5520 u90 90),Z1887,Z1887⟩,⟨(R u127 Z2852 127),(R Z6683 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3596,Z7266,Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3617,(R Z7278 u108 108),(R u1 Z7 1)⟩,⟨(R u79 Z754 79),(R Z4825 u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1897,(R Z5528 u90 90),Z1897,Z1897⟩,⟨(R Z2880 u40 40),(R (R Z6692 u46 46) u116 116),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z251,Z3823,(R Z7607 u108 108),Z251⟩,⟨Z1023,(R Z4991 u96 96),Z1023,Z1023⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z5729 u96 96),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R u127 Z3062 127),(R Z6821 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4190 u84 84),(R Z7839 u46 46),(R u65 Z441 65)⟩,⟨Z1236,(R Z5139 u96 96),Z1236,Z1236⟩,⟨(R Z2396 u106 106),Z6032,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u63 Z3233 63),Z6980,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),(R Z4545 u96 96),(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨Z1411,(R Z5287 u84 84),Z1411,Z1411⟩,⟨Z2665,(R Z6278 u46 46),Z2665,Z2665⟩,⟨Z3392,(R (R Z7142 u99 99) u116 116),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3675,(R Z7304 u116 116),(R u1 Z36 1)⟩,⟨(R u79 Z789 79),Z4890,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u98 Z1955 98),(R Z5557 u90 90),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u49 Z2927 49),(R Z6725 u68 68),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z287,Z3864,Z7632,Z287⟩,⟨Z1074,Z5028,Z1074,Z1074⟩,⟨Z2210,(R Z5751 u96 96),Z2210,Z2210⟩,⟨Z3097,(R Z6873 u68 68),Z3097,Z3097⟩⟩,⟨⟨(R u42 Z479 42),Z4298,(R u42 Z479 42),(R u42 Z479 42)⟩,⟨Z1292,Z5188,Z1292,Z1292⟩,⟨(R Z2477 u46 46),Z6095,(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨(R u127 Z3254 127),(R Z7033 u46 46),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4714,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u94 Z1478 94),(R Z5327 u90 90),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2733 113),(R Z6436 u46 46),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3455,(R Z7171 u116 116),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3716,(R Z7391 u108 108),(R u65 Z126 65)⟩,⟨Z887,(R Z4921 u84 84),Z887,Z887⟩,⟨(R Z2001 u40 40),(R Z5586 u90 90),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2972,(R Z6748 u68 68),Z2972,Z2972⟩⟩,⟨⟨(R u79 Z334 79),Z3978,(R Z7681 u108 108),(R u79 Z334 79)⟩,⟨(R u88 Z1114 88),(R Z5057 u84 84),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R u42 Z2255 42),Z5828,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u63 Z3140 63),Z6900,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4379 u90 90) u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1364,(R (R Z5227 u84 84) u90 90),Z1364,Z1364⟩,⟨(R u113 Z2531 113),Z6148,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3271 63),Z7053,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u94 Z707 94),Z4750,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5404,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2775,(R (R Z6591 u99 99) u116 116),Z2775,Z2775⟩,⟨Z3505,(R Z7197 u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3761,(R Z7465 u116 116),(R u1 Z201 1)⟩,⟨(R Z966 u84 84),Z4950,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z5662 u96 96),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨Z3018,(R (R Z6774 u68 68) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4077 u96 96),(R (R Z7789 u99 99) u108 108),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u88 Z1161 88),Z5085,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2341,(R Z5966 u68 68),Z2341,Z2341⟩,⟨(R (R Z3201 u30 30) u46 46),(R Z6937 u99 99),(R (R Z3201 u30 30) u46 46),(R (R Z3201 u30 30) u46 46)⟩⟩,⟨⟨Z580,Z4458,Z580,Z580⟩,⟨Z1395,(R Z5255 u84 84),Z1395,Z1395⟩,⟨(R u113 (R u98 Z2575 98) 113),Z6203,(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩,⟨Z3322,Z7099,Z3322,Z3322⟩⟩,⟨⟨(R u15 Z732 15),(R Z4780 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 (R u98 Z1754 98) 100),(R Z5462 u96 96),(R u100 (R u98 Z1754 98) 100),(R u100 (R u98 Z1754 98) 100)⟩,⟨(R u63 Z2821 63),(R Z6660 u46 46),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3566,(R Z7233 u108 108),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,Z7282,(R u1 Z18 1)⟩,⟨(R u15 Z760 15),(R Z4850 u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1920 u97 97),(R (R Z5534 u90 90) u96 96),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6700 u46 46),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z262,Z3829,(R Z7619 u46 46),Z262⟩,⟨Z1044,(R Z5006 u96 96),Z1044,Z1044⟩,⟨(R u42 Z2140 42),(R Z5739 u96 96),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨Z3073,(R (R Z6826 u68 68) u116 116),Z3073,Z3073⟩⟩,⟨⟨(R u65 Z450 65),(R Z4217 u84 84),(R (R Z7844 u46 46) u108 108),(R u65 Z450 65)⟩,⟨Z1254,(R Z5144 u96 96),Z1254,Z1254⟩,⟨(R Z2400 u106 106),Z6052,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u63 Z3238 63),(R (R Z7006 u99 99) u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4551 u96 96),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1420,(R Z5299 u84 84),Z1420,Z1420⟩,⟨(R Z2671 u36 36),(R Z6284 u116 116),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3399,(R Z7149 u116 116),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3682,Z7331,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4903,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1960,(R Z5564 u90 90),Z1960,Z1960⟩,⟨(R u113 Z2943 113),(R Z6729 u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z294,Z3874,(R Z7659 u99 99),Z294⟩,⟨Z1083,Z5042,Z1083,Z1083⟩,⟨Z2215,Z5803,Z2215,Z2215⟩,⟨(R Z3119 u116 116),(R (R Z6877 u68 68) u108 108),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R Z506 u90 90),Z4322,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1302,(R Z5199 u84 84),Z1302,Z1302⟩,⟨(R u104 Z2495 104),Z6104,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3258 127),Z7037,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z676,(R Z4734 u84 84),Z676,Z676⟩,⟨(R u94 Z1482 94),(R Z5339 u90 90),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2744 113),(R Z6473 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3462,Z7176,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z147,Z3725,(R Z7396 u116 116),Z147⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4928 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z2029 u99 99),(R Z5604 u96 96),(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R u42 Z2979 42),(R (R Z6755 u68 68) u99 99),(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4005 u96 96),(R Z7685 u116 116),(R u79 Z344 79)⟩,⟨(R u88 Z1118 88),(R Z5064 u84 84),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2295,Z5856,Z2295,Z2295⟩,⟨(R u127 Z3154 127),(R Z6908 u99 99),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4398 u90 90),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1371,(R (R Z5232 u84 84) u90 90),Z1371,Z1371⟩,⟨(R u113 Z2538 113),(R Z6155 u46 46),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3291 127),Z7062,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z712,(R Z4757 u96 96),Z712,Z712⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5414,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2788,(R Z6610 u108 108),Z2788,Z2788⟩,⟨Z3521,Z7201,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3765,(R Z7484 u46 46),(R u65 Z221 65)⟩,⟨Z973,(R (R Z4968 u90 90) u96 96),Z973,Z973⟩,⟨Z2083,Z5699,Z2083,Z2083⟩,⟨(R u63 Z3025 63),(R Z6778 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4110,(R (R Z7794 u99 99) u116 116),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1181,(R (R Z5104 u90 90) u96 96),Z1181,Z1181⟩,⟨Z2347,(R Z5999 u68 68),Z2347,Z2347⟩,⟨(R u94 Z3210 94),Z6945,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z586,(R Z4518 u96 96),Z586,Z586⟩,⟨Z1399,(R (R Z5263 u84 84) u96 96),Z1399,Z1399⟩,⟨(R u49 Z2597 49),(R Z6215 u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3326,(R Z7104 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z742 79),(R Z4785 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1786 u36 36),Z5484,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z2837 127),(R (R Z6675 u46 46) u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3577,Z7237,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3649,(R Z7286 u108 108),(R u65 Z22 65)⟩,⟨(R u15 Z764 15),(R Z4855 u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1934,(R (R Z5539 u90 90) u96 96),Z1934,Z1934⟩,⟨(R u88 Z2900 88),Z6711,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z270,Z3847,(R (R Z7624 u108 108) u116 116),Z270⟩,⟨Z1051,(R Z5010 u96 96),Z1051,Z1051⟩,⟨(R (R u42 Z2159 42) u46 46),(R Z5743 u96 96),(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,⟨Z3088,(R Z6857 u68 68),Z3088,Z3088⟩⟩,⟨⟨(R u42 Z463 42),(R Z4238 u84 84),(R Z7848 u108 108),(R u42 Z463 42)⟩,⟨Z1274,Z5157,Z1274,Z1274⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6082 u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3245 63),(R Z7024 u116 116),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u15 Z631 15),Z4607,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5303 u84 84),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u49 Z2705 49),(R Z6331 u108 108),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3427,(R (R Z7163 u46 46) u108 108),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3688,Z7342,(R u98 (R u65 Z68 65) 98)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4908,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z1964 104),(R Z5577 u90 90),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u113 Z2953 113),(R Z6735 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z298,Z3878,(R Z7673 u108 108),Z298⟩,⟨(R u88 Z1103 88),Z5046,(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R (R Z2240 u99 99) u108 108),Z5812,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R Z6882 u68 68) u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4354,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R Z1309 u30 30),(R Z5206 u84 84),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R u49 Z2515 49),Z6117,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3263 127),(R Z7044 u99 99),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z695 u30 30) u46 46),(R Z4740 u96 96),(R (R Z695 u30 30) u46 46),(R (R Z695 u30 30) u46 46)⟩,⟨(R u94 Z1535 94),(R Z5368 u96 96),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2755,Z6490,Z2755,Z2755⟩,⟨Z3488,(R Z7183 u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z162,Z3735,(R Z7420 u116 116),Z162⟩,⟨Z924,(R Z4934 u84 84),Z924,Z924⟩,⟨(R u104 (R u100 Z2062 100) 104),Z5628,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨Z2992,(R (R Z6760 u46 46) u68 68),Z2992,Z2992⟩⟩,⟨⟨Z354,Z4018,(R (R Z7772 u46 46) u99 99),Z354⟩,⟨(R u94 Z1122 94),(R Z5070 u84 84),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨(R Z2319 u46 46),Z5861,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u127 Z3165 127),(R Z6914 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4410 u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1382,(R Z5243 u84 84),Z1382,Z1382⟩,⟨(R u49 Z2543 49),Z6163,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3296 127),Z7066,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u94 Z716 94),Z4766,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z5420 u90 90) u96 96),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨Z2803,(R Z6616 u46 46),Z2803,Z2803⟩,⟨Z3531,Z7221,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3774,(R Z7575 u116 116),(R u65 Z232 65)⟩,⟨Z980,(R Z4976 u90 90),Z980,Z980⟩,⟨(R u42 Z2089 42),(R Z5720 u96 96),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u63 Z3037 63),(R Z6806 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4138,(R (R Z7808 u46 46) u108 108),(R u1 Z415 1)⟩,⟨(R u88 Z1224 88),(R Z5111 u90 90),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2382,(R (R Z6011 u68 68) u108 108),Z2382,Z2382⟩,⟨(R u94 Z3216 94),(R Z6967 u46 46),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨Z590,(R Z4523 u96 96),Z590,Z590⟩,⟨Z1403,(R (R Z5267 u84 84) u96 96),Z1403,Z1403⟩,⟨(R u49 Z2610 49),Z6227,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3352,(R Z7113 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z746 79),(R Z4813 u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1871,(R Z5512 u90 90),Z1871,Z1871⟩,⟨(R u127 Z2847 127),(R (R Z6680 u108 108) u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3589,(R (R Z7261 u46 46) u99 99),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3665,(R Z7290 u116 116),(R u65 Z29 65)⟩,⟨(R u15 Z768 15),Z4872,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R (R Z1950 u34 34) u40 40) u46 46),(R Z5553 u90 90),(R (R (R Z1950 u34 34) u40 40) u46 46),(R (R (R Z1950 u34 34) u40 40) u46 46)⟩,⟨(R u49 Z2914 49),(R Z6716 u68 68),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z275,Z3860,(R Z7628 u46 46),Z275⟩,⟨Z1065,Z5024,Z1065,Z1065⟩,⟨Z2191,(R Z5747 u96 96),Z2191,Z2191⟩,⟨Z3093,(R Z6862 u68 68),Z3093,Z3093⟩⟩,⟨⟨Z471,Z4262,(R Z7852 u116 116),Z471⟩,⟨(R Z1286 u90 90),Z5163,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6088 u46 46),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3250 127),(R Z7029 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4642,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1468 u30 30),(R Z5309 u84 84),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2719 49),Z6347,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3436,(R (R Z7167 u46 46) u116 116),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z88,Z3710,Z7371,Z88⟩,⟨Z875,Z4915,Z875,Z875⟩,⟨(R u98 Z1969 98),(R Z5582 u90 90),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2965,(R (R Z6744 u46 46) u68 68),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z305 15),Z3883,Z7677,(R u15 Z305 15)⟩,⟨(R u94 Z1107 94),Z5053,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2248,Z5816,Z2248,Z2248⟩,⟨(R u63 Z3127 63),Z6889,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4370 u90 90),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1314 u30 30),(R (R Z5222 u84 84) u90 90),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u113 Z2526 113),(R Z6136 u99 99),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3267 63),(R Z7049 u46 46),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u94 Z703 94),Z4746,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R (R u94 (R Z1548 u90 90) 94) u96 96),(R Z5372 u96 96),(R (R u94 (R Z1548 u90 90) 94) u96 96),(R (R u94 (R Z1548 u90 90) 94) u96 96)⟩,⟨Z2767,(R (R Z6583 u99 99) u108 108),Z2767,Z2767⟩,⟨Z3495,Z7187,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3756,Z7432,(R Z167 u36 36)⟩,⟨Z960,(R Z4941 u96 96),Z960,Z960⟩,⟨(R u104 (R u100 Z2068 100) 104),(R Z5658 u96 96),(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6764 u68 68),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4042,(R (R Z7784 u99 99) u116 116),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1154 u24 24),(R Z5077 u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2329,Z5872,Z2329,Z2329⟩,⟨Z3182,Z6919,Z3182,Z3182⟩⟩,⟨⟨Z565,Z4434,Z565,Z565⟩,⟨Z1390,(R (R Z5247 u84 84) u96 96),Z1390,Z1390⟩,⟨(R u49 Z2550 49),Z6184,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3318,(R Z7079 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4773 u84 84) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5458 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2808 63),Z6627,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3542,Z7225,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3800,(R (R Z7600 u99 99) u108 108),(R u65 Z239 65)⟩,⟨Z990,Z4982,Z990,Z990⟩,⟨Z2109,(R Z5724 u96 96),Z2109,Z2109⟩,⟨(R u127 Z3051 127),(R (R Z6814 u46 46) u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z429,(R Z4147 u96 96),(R Z7814 u46 46),Z429⟩,⟨(R (R u88 Z1232 88) u96 96),(R Z5116 u96 96),(R (R u88 Z1232 88) u96 96),(R (R u88 Z1232 88) u96 96)⟩,⟨Z2389,(R (R Z6019 u68 68) u116 116),Z2389,Z2389⟩,⟨(R u94 Z3222 94),Z6976,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R Z612 u68 68),(R Z4539 u96 96),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1407,(R Z5281 u84 84),Z1407,Z1407⟩,⟨Z2654,Z6242,Z2654,Z2654⟩,⟨Z3372,Z7117,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z750 79),(R Z4820 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1892,(R (R Z5521 u90 90) u96 96),Z1892,Z1892⟩,⟨Z2855,(R Z6686 u108 108),Z2855,Z2855⟩,⟨Z3613,(R Z7267 u108 108),Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31926 ok31926)
