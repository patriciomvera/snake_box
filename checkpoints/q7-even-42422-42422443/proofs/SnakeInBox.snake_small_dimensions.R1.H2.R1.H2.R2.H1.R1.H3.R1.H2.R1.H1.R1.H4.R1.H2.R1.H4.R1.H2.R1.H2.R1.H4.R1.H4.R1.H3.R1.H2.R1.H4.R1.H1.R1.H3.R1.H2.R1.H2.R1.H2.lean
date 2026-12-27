import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s33491 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162451) (lf 1062942977796276266) (lf 57349)) (node (lf 1564815) (lf 900799095143497744) (lf 1564815) (lf 1564815)) (node (lf 130305886822541) (lf 918834384642506806) (lf 130305886822541) (lf 130305886822541)) (node (lf 7718199347) (lf 882782497342062600) (lf 7718199347) (lf 7718199347))) (node (node (lf 10403029131) (lf 3539325) (lf 129755928952906) (lf 10403029131)) (node (lf 1974447) (lf 9150395792063801491480) (lf 1974447) (lf 1974447)) (node (lf 1108007568553951382) (lf 9150566957436944203852) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140754200477940) (lf 134148203937800) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 87970662170764) (lf 4496818220) (lf 87970662170764) (lf 87970662170764)) (node (lf 12550824107) (lf 8855247889082935050268) (lf 12550824107) (lf 12550824107)) (node (lf 942183) (lf 1004396185324437524) (lf 942183) (lf 942183)) (node (lf 1056893) (lf 882786895388770324) (lf 1056893) (lf 1056893))) (node (node (lf 87971199107220) (lf 131952334995520) (lf 87971199107220) (lf 87971199107220)) (node (lf 127008023044231) (lf 1080976068271767596) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040943819) (lf 14966734898) (lf 16040943819) (lf 16040943819)) (node (lf 3309863) (lf 107759119400996) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335431) (lf 3408225) (lf 11946229810) (lf 1335431)) (node (lf 88521156264080) (lf 981863889644290064) (lf 88521156264080) (lf 88521156264080)) (node (lf 1071978770998050958) (lf 9150566947541339553850) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13724936103172250681396) (lf 93461307228168) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 42334217805837) (lf 89619861864464) (lf 16375513192) (lf 42334217805837)) (node (lf 8929043885775664726162) (lf 7600959361861928157208) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 51133398212635) (lf 105012755791880) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846119099) (lf 882782497342259212) (lf 16846119099) (lf 16846119099))) (node (node (lf 7748434236364146507923) (lf 918829992434565166) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138550948823196) (lf 7600977378459460927516) (lf 138550948823196) (lf 138550948823196)) (node (lf 1925283) (lf 1099000914557960212) (lf 1925283) (lf 1925283)) (node (lf 3260675) (lf 7231925398996240449556) (lf 3260675) (lf 3260675))) (node (node (lf 14698373275) (lf 1117002671837872200) (lf 14698373275) (lf 14698373275)) (node (lf 12101532535098123534404) (lf 1080959575597252654) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 110016824881924623630630988) (lf 1004423676336767044) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3375413) (lf 115454627168292) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630814725) (lf 3309929) (lf 909834882774548548) (lf 4630814725)) (node (lf 10847144912192639614982) (lf 9150666003643397701648) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8929206034056095482002) (lf 1080981565829988416) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023543) (lf 882803388063301640) (lf 2023543) (lf 2023543))) (node (node (lf 918813498284261508) (lf 837759151089598488) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1482901) (lf 8855401009271242670104) (lf 1482901) (lf 1482901)) (node (lf 6241869853) (lf 122609640030216) (lf 6241869853) (lf 6241869853)) (node (lf 17249050869) (lf 765688908372852748) (lf 17249050869) (lf 17249050869))) (node (node (lf 12147990677) (lf 1116991674574110772) (lf 12147990677) (lf 12147990677)) (node (lf 581699) (lf 810743593928343596) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 122606955348006) (lf 16443547845) (lf 16443547845)) (node (lf 3440913) (lf 9932832788) (lf 3440913) (lf 3440913))) (node (node (lf 121506572230797) (lf 1080981569252753494) (lf 121506572230797) (lf 121506572230797)) (node (lf 99740291233316286277107722) (lf 927840484519837748) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1135037413930598604) (lf 111063493050442) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3473729) (lf 107758045659174) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13745036271623) (lf 3195253) (lf 1098986069003403332) (lf 13745036271623)) (node (lf 59926403915789) (lf 963853888912719896) (lf 59926403915789) (lf 59926403915789)) (node (lf 134155184144532) (lf 8855401035659521736776) (lf 134155184144532) (lf 134155184144532)) (node (lf 9150697582724241866934) (lf 108857557303304) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11745222795) (lf 783715955829489692) (lf 11745222795) (lf 11745222795)) (node (lf 12282405017) (lf 963856087935975452) (lf 12282405017) (lf 12282405017)) (node (lf 16980353181) (lf 1004410478438940684) (lf 16980353181) (lf 16980353181)) (node (lf 2105591) (lf 115458116829196) (lf 2105591) (lf 2105591))) (node (node (lf 12282159239) (lf 963877535123947578) (lf 12282159239) (lf 12282159239)) (node (lf 15369609413) (lf 112155286831148) (lf 15369609413) (lf 15369609413)) (node (lf 108807751488355205487820872) (lf 1004410480452206634) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3473693) (lf 5905891364) (lf 3473693) (lf 3473693))) (node (node (lf 221199) (lf 684626312492679184) (lf 221199) (lf 221199)) (node (lf 59929625469003) (lf 9150503893848021368884) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040714415) (lf 122609640079442) (lf 16040714415) (lf 16040714415)) (node (lf 3424585) (lf 7305793452179133595690) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 548869) (lf 3359063) (lf 1098971775352242218) (lf 548869)) (node (lf 2214830097) (lf 810727102059282448) (lf 2214830097) (lf 2214830097)) (node (lf 1062962225558880396) (lf 8855401025763917086774) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16443662515) (lf 76972793364488) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624270987) (lf 3506559) (lf 9003074068540780544074) (lf 13624270987)) (node (lf 1466419) (lf 7527091320773662916632) (lf 1466419) (lf 1466419)) (node (lf 8120901719) (lf 9298276018015710412876) (lf 8120901719) (lf 8120901719)) (node (lf 8389615675) (lf 134148204068872) (lf 8389615675) (lf 8389615675))) (node (node (lf 3422724115) (lf 113260637044780) (lf 3422724115) (lf 3422724115)) (node (lf 16845856939) (lf 963856087936139292) (lf 16845856939) (lf 16845856939)) (node (lf 106994141370981130044981282) (lf 1004410478975811604) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034753) (lf 81370840072212) (lf 8658034753) (lf 8658034753))) (node (node (lf 3959644179) (lf 918844286085726280) (lf 3959644179) (lf 3959644179)) (node (lf 8486466154191170060422) (lf 1117010363385823276) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15772246187) (lf 1004423675128807474) (lf 15772246187) (lf 15772246187)) (node (lf 3326251) (lf 108857557303332) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1597587) (lf 3514795) (lf 990889780731117618) (lf 1597587)) (node (lf 352291) (lf 7600959357463881646096) (lf 352291) (lf 352291)) (node (lf 63228026216531) (lf 981894675969933376) (lf 63228026216531) (lf 63228026216531)) (node (lf 139104933028083) (lf 294920) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 81000834017453136398098442) (lf 927831143100301328) (lf 1062970465587003480) (lf 81000834017453136398098442)) (node (lf 29140480991253) (lf 9150485864056349065240) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510733439179) (lf 12818087944) (lf 121510733439179) (lf 121510733439179)) (node (lf 70926889558125) (lf 76972793561100) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 83417800140907063963435012) (lf 981880387217866798) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 516155) (lf 9150503880653881835548) (lf 516155) (lf 516155)) (node (lf 7315726437) (lf 107764957872164) (lf 7315726437) (lf 7315726437)) (node (lf 3326211) (lf 801722104512135188) (lf 3326211) (lf 3326211))) (node (node (lf 51129237069845) (lf 1135017070347386952) (lf 51129237069845) (lf 51129237069845)) (node (lf 13490503876) (lf 8855337970971087274030) (lf 13490503876) (lf 13490503876)) (node (lf 110016824868412175078228012) (lf 1098986074036666436) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3424567) (lf 134148203937828) (lf 3424567) (lf 3424567)))) (node (node (node (lf 107762072780933) (lf 3244397) (lf 13154189380) (lf 107762072780933)) (node (lf 90068884532266470469812234) (lf 702645109048705048) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16443400389) (lf 1117024657037197376) (lf 16443400389) (lf 16443400389)) (node (lf 8121147447) (lf 97862440861704) (lf 8121147447) (lf 8121147447))) (node (node (lf 1171471) (lf 900827138058944536) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 9150566928849641881624) (lf 1499191) (lf 1499191)) (node (lf 8389369933) (lf 129757338238984) (lf 8389369933) (lf 8389369933)) (node (lf 16980549869) (lf 97865930522636) (lf 16980549869) (lf 16980549869))) (node (node (lf 1677910023) (lf 100066497396790) (lf 1677910023) (lf 1677910023)) (node (lf 1630403) (lf 98960341893164) (lf 1630403) (lf 1630403)) (node (lf 7986815079) (lf 122609103093798) (lf 7986815079) (lf 7986815079)) (node (lf 3178773) (lf 134150351650836) (lf 3178773) (lf 3178773))) (node (node (lf 10805813389) (lf 1080983768276009050) (lf 10805813389) (lf 10805813389)) (node (lf 129207314784459) (lf 1116991671687970868) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584211023) (lf 14094426194) (lf 7584211023) (lf 7584211023)) (node (lf 3178821) (lf 14093533222) (lf 3178821) (lf 3178821)))) (node (node (node (lf 79791760533807327459983364) (lf 3252619) (lf 13288276038) (lf 79791760533807327459983364)) (node (lf 1351139264859242508) (lf 1134990677302935576) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 48934106488855) (lf 9150566955237920948296) (lf 48934106488855) (lf 48934106488855)) (node (lf 70926621122665) (lf 14093533192) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 13892968591) (lf 900827138327379996) (lf 13892968591) (lf 13892968591)) (node (lf 16711606425) (lf 1134992876326191132) (lf 16711606425) (lf 16711606425)) (node (lf 1827031) (lf 1004418175020449804) (lf 1827031) (lf 1827031)) (node (lf 2056439) (lf 129751768203276) (lf 2056439) (lf 2056439))) (node (node (lf 1253401) (lf 1135009371618508858) (lf 1253401) (lf 1253401)) (node (lf 1630279) (lf 131948912050220) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860044872) (lf 1004418177033715754) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3440927) (lf 909820588183601188) (lf 3440927) (lf 3440927))) (node (node (lf 1319067) (lf 7895891089861657165840) (lf 1319067) (lf 1319067)) (node (lf 51132458639373) (lf 8855364995867386429492) (lf 51132458639373) (lf 51132458639373)) (node (lf 70926084186217) (lf 1099000918718709842) (lf 70926084186217) (lf 70926084186217)) (node (lf 3162443) (lf 882798992432857130) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 882803390479368242) (lf 77978150488493595035746308)) (node (lf 4362346521) (lf 8043591143241168617488) (lf 4362346521) (lf 4362346521)) (node (lf 1695823) (lf 1080966172667019322) (lf 1695823) (lf 1695823)) (node (lf 16846315699) (lf 765693303332175880) (lf 16846315699) (lf 16846315699))) (node (node (lf 7453250302387237781643) (lf 138549404860483) (lf 14764703832) (lf 7453250302387237781643)) (node (lf 63225878470707) (lf 918817891968090136) (lf 63225878470707) (lf 63225878470707)) (node (lf 8120901705) (lf 8855419057754612645974) (lf 8120901705) (lf 8120901705)) (node (lf 16980599027) (lf 6567707499954620760076) (lf 16980599027) (lf 16980599027))) (node (node (lf 10403094675) (lf 136350381572140) (lf 10403094675) (lf 10403094675)) (node (lf 12550840477) (lf 1134992876326354972) (lf 12550840477) (lf 12550840477)) (node (lf 1876163) (lf 1004418175557320724) (lf 1876163) (lf 1876163)) (node (lf 17249050873) (lf 882786895388786708) (lf 17249050873) (lf 17249050873))) (node (node (lf 10537361555) (lf 963880284506996808) (lf 10537361555) (lf 10537361555)) (node (lf 40136939708425) (lf 1117024657037197356) (lf 40136939708425) (lf 40136939708425)) (node (lf 68726792478797) (lf 1098983324385181746) (lf 68726792478797) (lf 68726792478797)) (node (lf 3359023) (lf 13556596772) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1409359877) (lf 3228003) (lf 1062947375842918450) (lf 1409359877)) (node (lf 55528894341157) (lf 9150485859658302554128) (lf 55528894341157) (lf 55528894341157)) (node (lf 12470512451469747699730) (lf 927853678659469376) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16980582645) (lf 134148203511816) (lf 16980582645) (lf 16980582645))) (node (node (lf 112709673787531) (lf 1116982327450206224) (lf 1099008059235991640) (lf 112709673787531)) (node (lf 1387172460461703204) (lf 8043699234030272217112) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 9224371956933029675210) (lf 105015306240008) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14020102025499227553884) (lf 882782497342275596) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10182836931262867980292) (lf 837768497676632116) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1564855) (lf 8855401011470265925660) (lf 1564855) (lf 1564855)) (node (lf 7852630117) (lf 1826852) (lf 7852630117) (lf 7852630117)) (node (lf 3260681) (lf 8707745989688981749780) (lf 3260681) (lf 3260681))) (node (node (lf 51129237020685) (lf 1080976071694614604) (lf 51129237020685) (lf 51129237020685)) (node (lf 1646788) (lf 8043708253324154880046) (lf 1646788) (lf 1646788)) (node (lf 139104127639757) (lf 122608834773062) (lf 139104127639757) (lf 139104127639757)) (node (lf 3391803) (lf 11408850982) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2617319431) (lf 3375473) (lf 8707809066472044118084) (lf 2617319431)) (node (lf 837765199679471754) (lf 8043483061248158040088) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14832672917) (lf 8855355999663247949896) (lf 14832672917) (lf 14832672917)) (node (lf 16712130791) (lf 1098976173398310920) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301739535) (lf 963877532842246168) (lf 5301739535) (lf 5301739535)) (node (lf 11437512784544503578662) (lf 9298275989428408090648) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14832853197) (lf 1004384090159480844) (lf 14832853197) (lf 14832853197)) (node (lf 1056891) (lf 107761535320076) (lf 1056891) (lf 1056891))) (node (node (lf 3691175943) (lf 1116999922186387510) (lf 3691175943) (lf 3691175943)) (node (lf 11953940561512800755778) (lf 963869282075574316) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7986798631) (lf 122609640030246) (lf 7986798631) (lf 7986798631)) (node (lf 3326229) (lf 1062930883168370708) (lf 3326229) (lf 3326229))) (node (node (lf 121506572181645) (lf 1117024659922944112) (lf 121506572181645) (lf 121506572181645)) (node (lf 8043708269824413548682) (lf 7896107282434980642868) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194347) (lf 14765514844) (lf 16175194347) (lf 16175194347)) (node (lf 3293509) (lf 15838576678) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9740205143287027277828) (lf 3506553) (lf 945864779305205830) (lf 9740205143287027277828)) (node (lf 11142328850567594852366) (lf 8043564126041450856472) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12618104419557713788950) (lf 9298276015816687157320) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 113643749955258445950943320) (lf 15838576648) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 18143082815497) (lf 981874339434151964) (lf 18143082815497) (lf 18143082815497)) (node (lf 2039961) (lf 7527055294175667142684) (lf 2039961) (lf 2039961)) (node (lf 193520221224992) (lf 122604942589964) (lf 193520221224992) (lf 193520221224992)) (node (lf 2023663) (lf 990868890010189836) (lf 2023663) (lf 2023663))) (node (node (lf 48929945329673) (lf 112155286831139) (lf 48929945329673) (lf 48929945329673)) (node (lf 118211393167559) (lf 927851479636181036) (lf 118211393167559) (lf 118211393167559)) (node (lf 8255283307) (lf 1062972119015325738) (lf 8255283307) (lf 8255283307)) (node (lf 3178789) (lf 1098971775351734308) (lf 3178789) (lf 3178789))) (node (node (lf 1826977) (lf 9297843639466133225488) (lf 1826977) (lf 1826977)) (node (lf 12249124504285601103884) (lf 9150548929844295155764) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1657395039200723048) (lf 1062972122370768988) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3342667) (lf 9002920928561263624234) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1335429) (lf 3277149) (lf 9002902918560800620594) (lf 1335429)) (node (lf 532513) (lf 7379535378184181071888) (lf 532513) (lf 532513)) (node (lf 131405532717255) (lf 9150485882748046737466) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727597867123) (lf 81369766199304) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 15944059559941) (lf 783715955024183312) (lf 14764802140) (lf 15944059559941)) (node (lf 133603213631667) (lf 1080947480969347096) (lf 133603213631667) (lf 133603213631667)) (node (lf 1794139) (lf 9298276023513268551766) (lf 1794139) (lf 1794139)) (node (lf 16846315739) (lf 666609717644263436) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161207443) (lf 837765199141748782) (lf 14161207443) (lf 14161207443)) (node (lf 12483723420) (lf 8043681221830785957916) (lf 12483723420) (lf 12483723420)) (node (lf 1892547) (lf 105013293416468) (lf 1892547) (lf 1892547)) (node (lf 3162371) (lf 1062930883167961108) (lf 3162371) (lf 3162371))) (node (node (lf 12550627475) (lf 1080973874818842696) (lf 12550627475) (lf 12550627475)) (node (lf 57730333745221) (lf 8855247898978539700270) (lf 57730333745221) (lf 57730333745221)) (node (lf 68727060930637) (lf 13154902084) (lf 68727060930637) (lf 68727060930637)) (node (lf 3522863) (lf 14764703780) (lf 3522863) (lf 3522863)))) (node (node (node (lf 2483134469) (lf 3178857) (lf 891820484265033796) (lf 2483134469)) (node (lf 88255274414894044026257412) (lf 9150503874056812068880) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14430134419) (lf 1117004865827602496) (lf 14430134419) (lf 14430134419)) (node (lf 139104664461493) (lf 11408850952) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 112710479126669) (lf 783715955561054232) (lf 112710479126669) (lf 112710479126669)) (node (lf 16443154611) (lf 8043708241229526974488) (lf 16443154611) (lf 16443154611)) (node (lf 9224371956382669815962) (lf 122609103093768) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067180253) (lf 1098955282677284876) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10537345173) (lf 963869287243235380) (lf 10537345173) (lf 10537345173)) (node (lf 1441222253865320480) (lf 9298140883638609985564) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7852564517) (lf 12818645028) (lf 7852564517) (lf 7852564517)) (node (lf 3195149) (lf 9002902902068126203924) (lf 3195149) (lf 3195149))) (node (node (lf 10478164982626875768844) (lf 1080977171206242382) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 58829979623499) (lf 8855256909476329340980) (lf 58829979623499) (lf 58829979623499)) (node (lf 139104127590605) (lf 14966931530) (lf 139104127590605) (lf 139104127590605)) (node (lf 3350935) (lf 97862440861734) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4765048839) (lf 3482023) (lf 1098986069003272260) (lf 4765048839)) (node (lf 8633913991695749628042) (lf 810731499300421656) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120960373522580) (lf 8855365006862502707272) (lf 120960373522580) (lf 120960373522580)) (node (lf 16577880247) (lf 990899676335603720) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731956875) (lf 1134996726496591896) (lf 9731956875) (lf 9731956875)) (node (lf 16577388723) (lf 85766202294300) (lf 16577388723) (lf 16577388723)) (node (lf 121510733389981) (lf 1004396184787566604) (lf 121510733389981) (lf 121510733389981)) (node (lf 1007727) (lf 7453376395475658784780) (lf 1007727) (lf 1007727))) (node (node (lf 12282175639) (lf 900822190994817082) (lf 12282175639) (lf 12282175639)) (node (lf 11953940561512599404548) (lf 1135006070465789996) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 135255904018630) (lf 134155384815654) (lf 135255904018630) (lf 135255904018630)) (node (lf 3522841) (lf 1098959680724336660) (lf 3522841) (lf 3522841))) (node (node (lf 270359) (lf 684626311150501904) (lf 270359) (lf 270359)) (node (lf 1679437) (lf 9298059832039456702516) (lf 1679437) (lf 1679437)) (node (lf 16040943823) (lf 1826920) (lf 16040943823) (lf 16040943823)) (node (lf 3227975) (lf 134148204068902) (lf 3227975) (lf 3227975)))) (node (node (node (lf 5033287691) (lf 3375485) (lf 1098987168515031110) (lf 5033287691)) (node (lf 16040452267) (lf 7527082313574408159256) (lf 16040452267) (lf 16040452267)) (node (lf 135804116164759) (lf 8855401037858544992332) (lf 135804116164759) (lf 135804116164759)) (node (lf 13872528070710259417176) (lf 1098993765584617480) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 1224996691971784712) (lf 95668450738220) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 11584834533905444192282) (lf 7527082315773431414812) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 843877) (lf 105013292859412) (lf 843877) (lf 843877)) (node (lf 1958079) (lf 990868890815528972) (lf 1958079) (lf 1958079))) (node (node (lf 10330573015638421454856) (lf 113260637044800) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 118210990497927) (lf 1117002666804314156) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040960235) (lf 1004410480989077554) (lf 16040960235) (lf 16040960235)) (node (lf 3309861) (lf 97862440861732) (lf 3309861) (lf 3309861))) (node (node (lf 1826971) (lf 7379400270195359711248) (lf 1826971) (lf 1826971)) (node (lf 130306960629963) (lf 9298140896832749518900) (lf 130306960629963) (lf 130306960629963)) (node (lf 140753663541484) (lf 666609712007053320) (lf 140753663541484) (lf 140753663541484)) (node (lf 3440975) (lf 11409358890) (lf 3440975) (lf 3440975)))))) (node (node (node (node (node (lf 90117) (lf 3227987) (lf 1098971775352111146) (lf 90117)) (node (lf 1826959) (lf 927820693310373904) (lf 1826959) (lf 1826959)) (node (lf 130306960629901) (lf 1080963973643763766) (lf 130306960629901) (lf 130306960629901)) (node (lf 16577896691) (lf 9395339272) (lf 16577896691) (lf 16577896691))) (node (node (lf 11476770955) (lf 3359103) (lf 134153975529546) (lf 11476770955)) (node (lf 16174669969) (lf 9297969744653746339864) (lf 16174669969) (lf 16174669969)) (node (lf 1108007568553853078) (lf 9298140910026889052236) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056315) (lf 120953259130888) (lf 2056315) (lf 2056315))) (node (node (lf 1204243) (lf 109962102112300) (lf 1204243) (lf 1204243)) (node (lf 12550824091) (lf 9150395794262824747036) (lf 12550824091) (lf 12550824091)) (node (lf 843843) (lf 860285395295158292) (lf 843843) (lf 843843)) (node (lf 8658067521) (lf 891794094777729044) (lf 8658067521) (lf 8658067521))) (node (node (lf 1269787) (lf 131948912074816) (lf 1269787) (lf 1269787)) (node (lf 8486466157489772093634) (lf 1117004865827602476) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040943787) (lf 1004418177570586674) (lf 16040943787) (lf 16040943787)) (node (lf 3326247) (lf 1062957271447273508) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1204363) (lf 3440993) (lf 129754318340146) (lf 1204363)) (node (lf 1335331) (lf 1116971880478670864) (lf 1335331) (lf 1335331)) (node (lf 1071978770998018190) (lf 918844280247222336) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13724918087124272316468) (lf 97859890610184) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 80999653353768227677749252) (lf 900809545336029200) (lf 134156257230956) (lf 80999653353768227677749252)) (node (lf 8929061900174174208146) (lf 7896107267041817853976) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 67626072694811) (lf 122604941836296) (lf 67626072694811) (lf 67626072694811)) (node (lf 2072701) (lf 891789696731217932) (lf 2072701) (lf 2072701))) (node (node (lf 1220629) (lf 927837191689322542) (lf 1220629) (lf 1220629)) (node (lf 16912908444) (lf 7896125283639350624284) (lf 16912908444) (lf 16912908444)) (node (lf 1990851) (lf 14965588004) (lf 1990851) (lf 1990851)) (node (lf 3285391) (lf 7305712375291212873748) (lf 3285391) (lf 3285391))) (node (node (lf 8043618171440365453450) (lf 1135017065582231587) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12101460469257547055112) (lf 1116988373153087534) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 110016824881924623630630956) (lf 107764958167108) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3391797) (lf 120952453791780) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10000375941) (lf 3342697) (lf 115461874925636) (lf 10000375941)) (node (lf 1400875) (lf 9298275985030361579536) (lf 1400875) (lf 1400875)) (node (lf 14832787653) (lf 1080983764853276736) (lf 14832787653) (lf 14832787653)) (node (lf 8121147507) (lf 891810587452260360) (lf 8121147507) (lf 8121147507))) (node (node (lf 918820095555379338) (lf 878304192119652376) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 2007221) (lf 9150548914451132366872) (lf 2007221) (lf 2007221)) (node (lf 68725718605901) (lf 14965997576) (lf 68725718605901) (lf 68725718605901)) (node (lf 141304224653533) (lf 765688909446594572) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6641530511650192507012) (lf 1116999922052169780) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 614467) (lf 95661806960684) (lf 614467) (lf 614467)) (node (lf 134156258156740) (lf 122607492284454) (lf 134156258156740) (lf 134156258156740)) (node (lf 3457297) (lf 120956211920916) (lf 3457297) (lf 3457297))) (node (node (lf 14832345243) (lf 1117010366271782998) (lf 14832345243) (lf 14832345243)) (node (lf 120410416455883) (lf 963869282075672628) (lf 120410416455883) (lf 120410416455883)) (node (lf 1135039063399366860) (lf 1062972121162809418) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3506497) (lf 1062957271447273510) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13745036271621) (lf 3277173) (lf 9003074065242245660740) (lf 13745036271621)) (node (lf 1351104630041640972) (lf 981868287690637336) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1761367) (lf 9150548940839411433544) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 1098987168514752520) (lf 2039929) (lf 2039929))) (node (node (lf 13892706443) (lf 810737553593761820) (lf 13892706443) (lf 13892706443)) (node (lf 16711606453) (lf 981870486713892892) (lf 16711606453) (lf 16711606453)) (node (lf 139103053652125) (lf 1004413776973873164) (lf 139103053652125) (lf 139103053652125)) (node (lf 2105583) (lf 9395961868) (lf 2105583) (lf 2105583))) (node (node (lf 14429642887) (lf 1080966176089964602) (lf 14429642887) (lf 14429642887)) (node (lf 13758931077) (lf 113254932676652) (lf 13758931077) (lf 13758931077)) (node (lf 13282196226605860044900) (lf 1004413778987139114) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3490077) (lf 129749620146212) (lf 3490077) (lf 3490077))) (node (node (lf 188431) (lf 7379382255796850196496) (lf 188431) (lf 188431)) (node (lf 51132458688525) (lf 9298077846437966217268) (lf 51132458688525) (lf 51132458688525)) (node (lf 8855513644349823500462) (lf 1004423677276291154) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3457353) (lf 107763548586026) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 90119) (lf 3424599) (lf 9003074050948594499626) (lf 90119)) (node (lf 4362346525) (lf 7379508356586416799760) (lf 4362346525) (lf 4362346525)) (node (lf 1062970472097464460) (lf 9150666024534118629430) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16577880275) (lf 1062926485121237000) (lf 16577880275) (lf 16577880275))) (node (node (lf 11476885643) (lf 3539327) (lf 14093582418) (lf 11476885643)) (node (lf 32439284441139) (lf 837753097870065688) (lf 32439284441139) (lf 32439284441139)) (node (lf 5973401625) (lf 9150548944137946316878) (lf 5973401625) (lf 5973401625)) (node (lf 8255332411) (lf 1099008059235991560) (lf 8255332411) (lf 8255332411))) (node (node (lf 5570207763) (lf 117658683621420) (lf 5570207763) (lf 5570207763)) (node (lf 16845856923) (lf 981870486714056732) (lf 16845856923) (lf 16845856923)) (node (lf 1892581) (lf 1004413777510744084) (lf 1892581) (lf 1892581)) (node (lf 1056881) (lf 1062930883167944724) (lf 1056881) (lf 1056881))) (node (node (lf 6107127827) (lf 927851485340483656) (lf 6107127827) (lf 6107127827)) (node (lf 8486466157489704943750) (lf 1135024762163740716) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9224444023324234301610) (lf 105015306682418) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3375405) (lf 108858631045156) (lf 3375405) (lf 3375405)))) (node (node (node (lf 7158066364012550996100) (lf 3539297) (lf 97863514914866) (lf 7158066364012550996100)) (node (lf 417827) (lf 7896107262643771342864) (lf 417827) (lf 417827)) (node (lf 50033618214931) (lf 1080973869248479296) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712114419) (lf 5905874952) (lf 16712114419) (lf 16712114419))) (node (node (lf 81000834017453136196747268) (lf 963859940119330832) (lf 1098999263142838360) (lf 81000834017453136196747268)) (node (lf 64324987412517) (lf 9298059816646293913624) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510733439131) (lf 14965571592) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727329366109) (lf 1098955282677268492) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10182728842672787832836) (lf 1080959579020197934) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 516151) (lf 9298077833243826683932) (lf 516151) (lf 516151)) (node (lf 7852597349) (lf 122608700391460) (lf 7852597349) (lf 7852597349)) (node (lf 3350935) (lf 107762072190996) (lf 3350935) (lf 3350935))) (node (node (lf 51129237069837) (lf 927853684363739212) (lf 51129237069837) (lf 51129237069837)) (node (lf 13490503876) (lf 9298059828740921819182) (lf 13490503876) (lf 13490503876)) (node (lf 110016824881924623227781164) (lf 1099000917779185732) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3506487) (lf 129749620686884) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1105927) (lf 3260781) (lf 129755526299716) (lf 1105927)) (node (lf 102816082649227) (lf 7379400274593406222360) (lf 102816082649227) (lf 102816082649227)) (node (lf 14161584277) (lf 1135039055815114816) (lf 14161584277) (lf 14161584277)) (node (lf 7986798647) (lf 990889780730806280) (lf 7986798647) (lf 7986798647))) (node (node (lf 1140973579) (lf 918823944382414872) (lf 1140973579) (lf 1140973579)) (node (lf 30239992635415) (lf 9298140881439586730008) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241755165) (lf 134153237331976) (lf 6241755165) (lf 6241755165)) (node (lf 16980549853) (lf 801717705391882252) (lf 16980549853) (lf 16980549853))) (node (node (lf 3691192343) (lf 900827140072210486) (lf 3691192343) (lf 3691192343)) (node (lf 1663171) (lf 900818886352863276) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 516134) (lf 7047274567) (lf 7047274567)) (node (lf 3195157) (lf 945837291514511380) (lf 3195157) (lf 3195157))) (node (node (lf 121506840682637) (lf 1117012565295038554) (lf 121506840682637) (lf 121506840682637)) (node (lf 120410282221707) (lf 1135006070465888308) (lf 120410282221707) (lf 120410282221707)) (node (lf 7584210991) (lf 14966997074) (lf 7584210991) (lf 7584210991)) (node (lf 3195205) (lf 720934) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9740205138888510980100) (lf 3375481) (lf 120959567364166) (lf 9740205138888510980100)) (node (lf 1433647) (lf 783709902341521432) (lf 1433647) (lf 1433647)) (node (lf 65426781003847) (lf 9298140907827865796680) (lf 65426781003847) (lf 65426781003847)) (node (lf 70926621122649) (lf 720904) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 7600842263877932630150) (lf 918823944650850332) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1482905) (lf 6641611578635998052380) (lf 1482905) (lf 1482905)) (node (lf 1827023) (lf 122604942458892) (lf 1827023) (lf 1827023)) (node (lf 2056431) (lf 134149814779916) (lf 2056431) (lf 2056431))) (node (node (lf 48929945346069) (lf 1135014320964337722) (lf 48929945346069) (lf 48929945346069)) (node (lf 47834058006599) (lf 136347495432236) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282196226605860028488) (lf 122606955724842) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3473695) (lf 11408850980) (lf 3473695) (lf 3473695))) (node (node (lf 1319063) (lf 8043465042451602014224) (lf 1319063) (lf 1319063)) (node (lf 59928551661581) (lf 9150512901047276126260) (lf 59928551661581) (lf 59928551661581)) (node (lf 13577380161132323242088) (lf 122610311200856) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3195211) (lf 9002893906963499352106) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1106053) (lf 3391835) (lf 9002893911361545863218) (lf 1106053)) (node (lf 270361) (lf 8855247882485865283600) (lf 270361) (lf 270361)) (node (lf 1504245711217672206) (lf 1116994970222854202) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 16309182643) (lf 801722100888010760) (lf 16309182643) (lf 16309182643))) (node (node (lf 1155085) (lf 734170311808974864) (lf 852056) (lf 1155085)) (node (lf 92487031301390908245950482) (lf 927825091357048856) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5973286937) (lf 9150566962934502342742) (lf 5973286937) (lf 5973286937)) (node (lf 16980599019) (lf 7231790286609372577804) (lf 16980599019) (lf 16980599019))) (node (node (lf 12013707411) (lf 138549404860460) (lf 12013707411) (lf 12013707411)) (node (lf 16980074677) (lf 7527172387765978988572) (lf 16980074677) (lf 16980074677)) (node (lf 1876131) (lf 122605479329812) (lf 1876131) (lf 1876131)) (node (lf 17249050865) (lf 9932423188) (lf 17249050865) (lf 17249050865))) (node (node (lf 10537361547) (lf 981894680869027912) (lf 10537361547) (lf 10537361547)) (node (lf 57730333745223) (lf 1135039055815114796) (lf 57730333745223) (lf 57730333745223)) (node (lf 68726792478765) (lf 1099000916571226162) (lf 68726792478765) (lf 68726792478765)) (node (lf 3408175) (lf 111056580591652) (lf 3408175) (lf 3408175)))) (node (node (node (lf 2483101701) (lf 3260771) (lf 1098976173398753330) (lf 2483101701)) (node (lf 10773132750418740527108) (lf 9298059812248247402512) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12470512453668770955282) (lf 963882476215304256) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712114405) (lf 311304) (lf 16712114405) (lf 16712114405))) (node (node (lf 112710479093899) (lf 1134996725959720976) (lf 1062970465587101788) (lf 112710479093899)) (node (lf 1387172460461703188) (lf 8855355973274968883224) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 8191345281055680184474) (lf 122607492284424) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14020102025498824900700) (lf 9395552268) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 10182836931263069331460) (lf 98966985769012) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1564847) (lf 9150548916650155622428) (lf 1564847) (lf 1564847)) (node (lf 7315693637) (lf 122609640030244) (lf 7315693637) (lf 7315693637)) (node (lf 3293449) (lf 9002893894868871446548) (lf 3293449) (lf 3293449))) (node (node (lf 10477894764999764770828) (lf 1135019267223158860) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1663051) (lf 8043744282121173909550) (lf 1663051) (lf 1663051)) (node (lf 139104396091621) (lf 1004423676470984774) (lf 139104396091621) (lf 139104396091621)) (node (lf 3440955) (lf 1062942977795899430) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4764803079) (lf 3408241) (lf 990899676335767620) (lf 4764803079)) (node (lf 1053944579064422562) (lf 8855139800492854706200) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16443482261) (lf 9150503904843137646664) (lf 16443482261) (lf 16443482261)) (node (lf 16712130775) (lf 891820483057057800) (lf 16712130775) (lf 16712130775))) (node (node (lf 3154239499) (lf 981874339165716504) (lf 3154239499) (lf 3154239499)) (node (lf 11437512784544503578646) (lf 783712100156801052) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16980353243) (lf 105012755988492) (lf 16980353243) (lf 16980353243)) (node (lf 1056887) (lf 7748515293456293724172) (lf 1056887) (lf 1056887))) (node (node (lf 5838921751) (lf 1135007172595253302) (lf 5838921751) (lf 5838921751)) (node (lf 11953832472922519257092) (lf 981883680853491756) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 6912794663) (lf 14965997606) (lf 6912794663) (lf 6912794663)) (node (lf 3375385) (lf 1098959680724205588) (lf 3375385) (lf 3375385))) (node (node (lf 14832345237) (lf 1135039058432458864) (lf 14832345237) (lf 14832345237)) (node (lf 8634004080183119200394) (lf 8043681235024925491252) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194343) (lf 14967079004) (lf 16175194343) (lf 16175194343)) (node (lf 3342661) (lf 16375513126) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1138699) (lf 3539321) (lf 990900775847395398) (lf 1138699)) (node (lf 11142328850567594819598) (lf 8855220865286147522584) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12618104419557713690646) (lf 8043708269816829296716) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 13872528070710259515496) (lf 16375513096) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10035172900632860393480) (lf 1080953531236483100) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 136351657132184) (lf 7600842270470639566876) (lf 136351657132184) (lf 136351657132184)) (node (lf 1585337443753328672) (lf 1062972117002059788) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 2023647) (lf 76972793987084) (lf 2023647) (lf 2023647))) (node (node (lf 48930482233353) (lf 112161125400640) (lf 48930482233353) (lf 48930482233353)) (node (lf 127007486189767) (lf 963880277192015916) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315742795) (lf 1098983323848310826) (lf 7315742795) (lf 7315742795)) (node (lf 3195173) (lf 882803388063301668) (lf 3195173) (lf 3195173))) (node (node (lf 1269911) (lf 702640709660016656) (lf 1269911) (lf 1269911)) (node (lf 121509793849541) (lf 9298122882434240004148) (lf 121509793849541) (lf 121509793849541)) (node (lf 1657395039200706664) (lf 134153237332072) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3391821) (lf 115460130095146) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1597573) (lf 3293533) (lf 115460666966066) (lf 1597573)) (node (lf 10805813401) (lf 900799095143661584) (lf 10805813401) (lf 10805813401)) (node (lf 113813078204559) (lf 9298059835337991585850) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867061) (lf 81370839941128) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 24740957921293) (lf 810737552788455440) (lf 129757136912476) (lf 24740957921293)) (node (lf 133603213598867) (lf 1116976278525181976) (lf 133603213598867) (lf 133603213598867)) (node (lf 51133398278219) (lf 9150666044325327929434) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315707) (lf 8707529812508821061644) (lf 16846315707) (lf 16846315707))) (node (node (lf 12013756563) (lf 95668450885678) (lf 12013756563) (lf 12013756563)) (node (lf 16912957620) (lf 8855337961075482624028) (lf 16912957620) (lf 16912957620)) (node (lf 1892515) (lf 1062954525352886292) (lf 1892515) (lf 1892515)) (node (lf 3187075) (lf 93468420816916) (lf 3187075) (lf 3187075))) (node (node (lf 14698111123) (lf 1117002666804314147) (lf 14698111123) (lf 14698111123)) (node (lf 48933166948361) (lf 9150395804158429397038) (lf 48933166948361) (lf 48933166948361)) (node (lf 68727060930605) (lf 14966882372) (lf 68727060930605) (lf 68727060930605)) (node (lf 3162419) (lf 852004) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4630618117) (lf 3211625) (lf 8707755023276515573828) (lf 4630618117)) (node (lf 56628540203047) (lf 9298077826646756917264) (lf 56628540203047) (lf 56628540203047)) (node (lf 16309248211) (lf 1135019264605519936) (lf 16309248211) (lf 16309248211)) (node (lf 16980549813) (lf 945849385739436040) (lf 16980549813) (lf 16980549813))) (node (node (lf 112710479093893) (lf 878300893584719896) (lf 112710479093893) (lf 112710479093893)) (node (lf 12148170901) (lf 8855364980474223640600) (lf 12148170901) (lf 12148170901)) (node (lf 1810525) (lf 516104) (lf 1810525) (lf 1810525)) (node (lf 16980599021) (lf 6567806579146423091212) (lf 16980599021) (lf 16980599021))) (node (node (lf 10268876933) (lf 963877534721294388) (lf 10268876933) (lf 10268876933)) (node (lf 1441222253865320480) (lf 9150666010240467468316) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 6778560549) (lf 129757338239012) (lf 6778560549) (lf 6778560549)) (node (lf 3293453) (lf 111060607123476) (lf 3293453) (lf 3293453))) (node (node (lf 86322065875085) (lf 1135020366734786638) (lf 86322065875085) (lf 86322065875085)) (node (lf 58829979639883) (lf 9150422829054728552500) (lf 58829979639883) (lf 58829979639883)) (node (lf 1135039063399416036) (lf 1004418179181199434) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3375425) (lf 97863514603558) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355835527) (lf 3506545) (lf 990899677141106756) (lf 13355835527)) (node (lf 24741897609229) (lf 83567179038744) (lf 24741897609229) (lf 24741897609229)) (node (lf 134155184259220) (lf 9150512912042392404040) (lf 134155184259220) (lf 134155184259220)) (node (lf 16577781975) (lf 1062957271447273480) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731956871) (lf 85764860043292) (lf 9731956871) (lf 9731956871)) (node (lf 16577388695) (lf 900805692213264412) (lf 16577388695) (lf 16577388695)) (node (lf 139103053766813) (lf 860285394758287372) (lf 139103053766813) (lf 139103053766813)) (node (lf 974959) (lf 8707754992490189996044) (lf 974959) (lf 974959))) (node (node (lf 14429659287) (lf 900827140340645946) (lf 14429659287) (lf 14429659287)) (node (lf 13758963909) (lf 100059853537324) (lf 13758963909) (lf 13758963909)) (node (lf 66528037642343) (lf 860285396771553322) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375389) (lf 93461307244580) (lf 3375389) (lf 3375389))) (node (node (lf 270351) (lf 6641512492847125954576) (lf 270351) (lf 270351)) (node (lf 51132458688581) (lf 7600977391653600460852) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040943791) (lf 15839518828) (lf 16040943791) (lf 16040943791)) (node (lf 3260743) (lf 1099008059235991590) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2885902347) (lf 3391869) (lf 13556711498) (lf 2885902347)) (node (lf 16040452239) (lf 7896017195049270280216) (lf 16040452239) (lf 16040452239)) (node (lf 135804116066455) (lf 9150548943038434689100) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872528070710125199448) (lf 120952453791752) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 1224996691971768328) (lf 98966985670700) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 11585104751532957909034) (lf 7600869292068403839004) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 876645) (lf 122605478903828) (lf 876645) (lf 876645)) (node (lf 9445859000902036996286) (lf 8707854071681992327180) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10330573015638421438472) (lf 117658683621440) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 127008023109831) (lf 1135017065582231596) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846266603) (lf 1004411580500721714) (lf 16846266603) (lf 16846266603)) (node (lf 3326245) (lf 97863514603556) (lf 3326245) (lf 3326245))) (node (node (lf 1237135) (lf 7526974222785304559632) (lf 1237135) (lf 1237135)) (node (lf 130305886871693) (lf 9150666023434607001652) (lf 130305886871693) (lf 130305886871693)) (node (lf 1990771) (lf 76968229961736) (lf 1990771) (lf 1990771)) (node (lf 3457359) (lf 129753781469226) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 155653) (lf 3277139) (lf 9003001993354556440618) (lf 155653)) (node (lf 8191210140627507527822) (lf 1080943082922672144) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1062970472097464516) (lf 7896107283534492270646) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16846332147) (lf 76971719622664) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624254603) (lf 3383707) (lf 8707809069770579001418) (lf 13624254603)) (node (lf 1974417) (lf 819738699360550936) (lf 1974417) (lf 1974417)) (node (lf 9076798001593970114710) (lf 9150666036628746534988) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615731) (lf 1062970465587003400) (lf 8389615731) (lf 8389615731))) (node (node (lf 1543675923) (lf 109964249595948) (lf 1543675923) (lf 1543675923)) (node (lf 16845856947) (lf 900805692213428252) (lf 16845856947) (lf 16845856947)) (node (lf 843811) (lf 1004400583371014164) (lf 843811) (lf 843811)) (node (lf 8658034801) (lf 9932406804) (lf 8658034801) (lf 8658034801))) (node (node (lf 3959660571) (lf 136350381572160) (lf 3959660571) (lf 3959660571)) (node (lf 7896134315035445444742) (lf 1135019264605519916) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16846250187) (lf 122607492595762) (lf 16846250187) (lf 16846250187)) (node (lf 3162411) (lf 1098986069003108388) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335435) (lf 3473761) (lf 134152364916786) (lf 1335435)) (node (lf 303139) (lf 1134986279256588304) (lf 303139) (lf 303139)) (node (lf 8781650092016033906830) (lf 927851479636181056) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936101522781798452) (lf 107756703219720) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 81000833945388945089052676) (lf 900827137522073616) (lf 1098993765584666706) (lf 81000833945388945089052676)) (node (lf 8929061901273685835922) (lf 8043681219631762702360) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12765696388745191374874) (lf 105013292728328) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 68727732084829) (lf 9395535884) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 29138736029715) (lf 963865988708352046) (lf 29138736029715) (lf 29138736029715)) (node (lf 1564735) (lf 8043699236229295472668) (lf 1564735) (lf 1564735)) (node (lf 1990819) (lf 122606955348004) (lf 1990819) (lf 1990819)) (node (lf 3293443) (lf 97866467393556) (lf 3293443) (lf 3293443))) (node (node (lf 1286173) (lf 1135017068199903304) (lf 1286173) (lf 1286173)) (node (lf 12101532526851584983048) (lf 7527172397661583638574) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 110016382146554406048989228) (lf 1062957277017636932) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3359031) (lf 6980042788) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221601413) (lf 3178861) (lf 13154058308) (lf 13221601413)) (node (lf 32438747504683) (lf 702645107706527768) (lf 32438747504683) (lf 32438747504683)) (node (lf 16443482323) (lf 1117012562409111616) (lf 16443482323) (lf 16443482323)) (node (lf 8121147495) (lf 11945787400) (lf 8121147495) (lf 8121147495))) (node (node (lf 918820095354028164) (lf 89620398735384) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 16443154581) (lf 9298122867041077215256) (lf 16443154581) (lf 16443154581)) (node (lf 51133398229021) (lf 12818645000) (lf 51133398229021) (lf 51133398229021)) (node (lf 17249050861) (lf 9002776796880513089548) (lf 17249050861) (lf 17249050861))) (node (node (lf 1237015) (lf 1135006073083625524) (lf 1237015) (lf 1237015)) (node (lf 680003) (lf 900815587817930796) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 122608700391462) (lf 1892455) (lf 1892455)) (node (lf 3490065) (lf 9932963860) (lf 3490065) (lf 3490065))) (node (node (lf 88521223348365) (lf 1117010368419266646) (lf 88521223348365) (lf 88521223348365)) (node (lf 129206509478091) (lf 981883680853590068) (lf 129206509478091) (lf 129206509478091)) (node (lf 1957999) (lf 1098989372571549770) (lf 1957999) (lf 1957999)) (node (lf 3522881) (lf 1098986069003108390) (lf 3522881) (lf 3522881)))) (node (node (node (lf 40133852274697) (lf 3309941) (lf 909835982286176326) (lf 40133852274697)) (node (lf 1351139264859291684) (lf 1080947480969183256) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 48934106587207) (lf 9298122893429356281928) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528440393817) (lf 13556596744) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 11745222791) (lf 837759151358033948) (lf 11745222791) (lf 11745222791)) (node (lf 1499289) (lf 1080949679992438812) (lf 1499289) (lf 1499289)) (node (lf 1135028616763637916) (lf 12818939916) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2105567) (lf 120955675049996) (lf 2105567) (lf 2105567))) (node (node (lf 14429905047) (lf 1116994973108994106) (lf 14429905047) (lf 14429905047)) (node (lf 15369543813) (lf 117653516058668) (lf 15369543813) (lf 15369543813)) (node (lf 13282160193960349040712) (lf 12819185706) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3522845) (lf 801734195516096548) (lf 3522845) (lf 3522845))) (node (node (lf 516119) (lf 7526956208386795044880) (lf 516119) (lf 516119)) (node (lf 59928551710733) (lf 7896134304032744914996) (lf 59928551710733) (lf 59928551710733)) (node (lf 1974385) (lf 1062972121699680338) (lf 1974385) (lf 1974385)) (node (lf 3490121) (lf 7748515309948968140842) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 155655) (lf 3490135) (lf 107764085456946) (lf 155655)) (node (lf 270365) (lf 7527082309176361648144) (lf 270365) (lf 270365)) (node (lf 8707854107422429315212) (lf 900822184887844922) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577880243) (lf 1098955282677071880) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624369291) (lf 89619861889040) (lf 14093713490) (lf 13624369291)) (node (lf 30240126951443) (lf 7527109335172172431384) (lf 30240126951443) (lf 30240126951443)) (node (lf 66526426882121) (lf 9150566958536455831630) (lf 66526426882121) (lf 66526426882121)) (node (lf 8255266875) (lf 666609713080860684) (lf 8255266875) (lf 8255266875))) (node (node (lf 5570453523) (lf 119857706909740) (lf 5570453523) (lf 5570453523)) (node (lf 102816351084699) (lf 1080949679992602652) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925349) (lf 12819005460) (lf 1925349) (lf 1925349)) (node (lf 8657969217) (lf 765693303332323348) (lf 8657969217) (lf 8657969217))) (node (node (lf 3959644171) (lf 927851487487967304) (lf 3959644171) (lf 3959644171)) (node (lf 1646665) (lf 1080983764853276716) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 1062954527366152242) (lf 1941613) (lf 1941613)) (node (lf 3391789) (lf 1062958370958917668) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1089541) (lf 3162467) (lf 1062947375842787378) (lf 1089541)) (node (lf 1400995) (lf 8043681215233716191248) (lf 1400995) (lf 1400995)) (node (lf 63228026183699) (lf 1117002666804314176) (lf 63228026183699) (lf 63228026183699)) (node (lf 16980549875) (lf 6979616776) (lf 16980549875) (lf 16980549875))) (node (node (lf 81000834017453136398098436) (lf 981874338628845584) (lf 129749620686936) (lf 81000834017453136398098436)) (node (lf 64324987412501) (lf 7600977376260437671960) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510733373595) (lf 14965587976) (lf 121510733373595) (lf 121510733373595)) (node (lf 14020102025499227619436) (lf 765688905285812236) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10182836931263069331474) (lf 1116988376039227438) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 516143) (lf 9150512887853136592924) (lf 516143) (lf 516143)) (node (lf 7047258181) (lf 122609103093796) (lf 7047258181) (lf 7047258181)) (node (lf 3178761) (lf 882786896731209748) (lf 3178761) (lf 3178761))) (node (node (lf 18143888187405) (lf 981896879892283468) (lf 18143888187405) (lf 18143888187405)) (node (lf 13490503876) (lf 8043699246124900122670) (lf 13490503876) (lf 13490503876)) (node (lf 139104396091627) (lf 1004413780866187334) (lf 139104396091627) (lf 139104396091627)) (node (lf 3522871) (lf 134148204068900) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1006706695) (lf 3342701) (lf 134153572876356) (lf 1006706695)) (node (lf 129205167055019) (lf 7526974227183351070744) (lf 129205167055019) (lf 129205167055019)) (node (lf 16443400341) (lf 7896125307828606435400) (lf 16443400341) (lf 16443400341)) (node (lf 7986667575) (lf 97863514603528) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140973575) (lf 927831143637172248) (lf 1140973575) (lf 1140973575)) (node (lf 65424633159703) (lf 9150666008041444212760) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389369885) (lf 134155384815624) (lf 8389369885) (lf 8389369885)) (node (lf 16980484317) (lf 801717706465624076) (lf 16980484317) (lf 16980484317))) (node (node (lf 5838675991) (lf 927841589735833654) (lf 5838675991) (lf 5838675991)) (node (lf 1728707) (lf 918833285130780716) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 1564710) (lf 7047274535) (lf 7047274535)) (node (lf 3277077) (lf 990873288056700948) (lf 3277077) (lf 3277077))) (node (node (lf 14832378013) (lf 1135026963804553306) (lf 14832378013) (lf 14832378013)) (node (lf 129207314800843) (lf 7527172400960118521908) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449927727) (lf 1564760) (lf 7449927727) (lf 7449927727)) (node (lf 3227973) (lf 14764703782) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9740205143286557491204) (lf 3424633) (lf 13288407110) (lf 9740205143286557491204)) (node (lf 61026049810471) (lf 7527055291976643887128) (lf 61026049810471) (lf 61026049810471)) (node (lf 47834326425623) (lf 9150666034429723279432) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528306077785) (lf 14764703752) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1187857) (lf 927831143905607708) (lf 1187857) (lf 1187857)) (node (lf 2039989) (lf 783712101364776988) (lf 2039989) (lf 2039989)) (node (lf 6241853473) (lf 1004423672578670604) (lf 6241853473) (lf 6241853473)) (node (lf 2056415) (lf 945832894541742092) (lf 2056415) (lf 2056415))) (node (node (lf 48929945346057) (lf 109962102112320) (lf 48929945346057) (lf 48929945346057)) (node (lf 98531217785703672605851654) (lf 138546787123244) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925227) (lf 990896932791222314) (lf 1925227) (lf 1925227)) (node (lf 3490079) (lf 93464394285092) (lf 3490079) (lf 3490079))) (node (node (lf 1319055) (lf 8855121781696298680336) (lf 1319055) (lf 1319055)) (node (lf 59929625468941) (lf 8043744285419708792884) (lf 59929625468941) (lf 59929625468941)) (node (lf 1657386792662171752) (lf 129757338239064) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3244363) (lf 8707755008982864412714) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1138821) (lf 3490139) (lf 891810588660383794) (lf 1138821)) (node (lf 4362346513) (lf 9150395787665754980368) (lf 4362346513) (lf 4362346513)) (node (lf 1504262753983479822) (lf 7527172404258653405242) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 9224480056519836713138) (lf 882786895388639240) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15944059559947) (lf 734172510832263184) (lf 15838576728) (lf 15944059559947)) (node (lf 92487031319405306755432466) (lf 963853888912883736) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8120901657) (lf 9298140915524447191126) (lf 8120901657) (lf 8120901657)) (node (lf 16980599003) (lf 81373255860236) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161191059) (lf 810743601377476654) (lf 14161191059) (lf 14161191059)) (node (lf 16980074653) (lf 7600959364060951412764) (lf 16980074653) (lf 16980074653)) (node (lf 1925351) (lf 990896931314827284) (lf 1925351) (lf 1925351)) (node (lf 17249018097) (lf 81369766346772) (lf 17249018097) (lf 17249018097))) (node (node (lf 12550643867) (lf 981894683016511560) (lf 12550643867) (lf 12550643867)) (node (lf 48933166964745) (lf 810743594733699118) (lf 48933166964745) (lf 48933166964745)) (node (lf 68727060930661) (lf 1004413780731969604) (lf 68727060930661) (lf 68727060930661)) (node (lf 3457327) (lf 14093533220) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4630585349) (lf 3309923) (lf 7453376426261984362564) (lf 4630585349)) (node (lf 10773348923200854310916) (lf 7600977371862391160848) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14698602707) (lf 981896874993221696) (lf 14698602707) (lf 14698602707)) (node (lf 16712114357) (lf 5905891336) (lf 16712114357) (lf 16712114357))) (node (node (lf 86321394720901) (lf 89620398571544) (lf 1099008059235991656) (lf 86321394720901)) (node (lf 1482931) (lf 9150503878454858579992) (lf 1482931) (lf 1482931)) (node (lf 9224371956933029675162) (lf 107764957872136) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067245805) (lf 76971719835660) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10268876947) (lf 900827139937992756) (lf 10268876947) (lf 10268876947)) (node (lf 175926223028256) (lf 8855419025868775440412) (lf 175926223028256) (lf 175926223028256)) (node (lf 7315693605) (lf 14965997604) (lf 7315693605) (lf 7315693605)) (node (lf 3326217) (lf 108861583835156) (lf 3326217) (lf 3326217))) (node (node (lf 10478164982626875818004) (lf 963883580894396494) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 50033081294923) (lf 9150566940944269787182) (lf 50033081294923) (lf 50033081294923)) (node (lf 132507057823949) (lf 1099000917913403462) (lf 132507057823949) (lf 132507057823949)) (node (lf 3506491) (lf 882803388063301670) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2617368583) (lf 3441009) (lf 107759119564868) (lf 2617368583)) (node (lf 1053937981793255562) (lf 9150287705672744402968) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16443285653) (lf 9298077857433082495048) (lf 16443285653) (lf 16443285653)) (node (lf 16712130743) (lf 13153894408) (lf 16712130743) (lf 16712130743))) (node (node (lf 3154239495) (lf 1080953530968047640) (lf 3154239495) (lf 3154239495)) (node (lf 11437512784544503480342) (lf 810733698323677212) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14832853149) (lf 122604942032908) (lf 14832853149) (lf 14832853149)) (node (lf 1056879) (lf 882782498684698636) (lf 1056879) (lf 1056879))) (node (node (lf 10268893331) (lf 1135014320695902262) (lf 10268893331) (lf 10268893331)) (node (lf 97926681079912863791333380) (lf 1080962874132037676) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911047) (lf 122610311200806) (lf 16040911047) (lf 16040911047)) (node (lf 3424537) (lf 990873288862040084) (lf 3424537) (lf 3424537))) (node (node (lf 14832345229) (lf 1135043456478969976) (lf 14832345229) (lf 14832345229)) (node (lf 8634058123378647646346) (lf 8855337974269622157364) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175194319) (lf 852031) (lf 16175194319) (lf 16175194319)) (node (lf 3162439) (lf 129749620555814) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2885787659) (lf 3187075) (lf 108858631192646) (lf 2885787659)) (node (lf 91277957943849737030778894) (lf 810731500105793560) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 135804116164807) (lf 9298086866831360507980) (lf 135804116164807) (lf 135804116164807)) (node (lf 13872528070710259515480) (lf 115454627168264) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 1224988445433233416) (lf 1116982328255512604) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1531963) (lf 810733699129049116) (lf 1531963) (lf 1531963)) (node (lf 193522637176864) (lf 1098983321835044876) (lf 193522637176864) (lf 193522637176864)) (node (lf 2023615) (lf 1062926485121859596) (lf 2023615) (lf 2023615))) (node (node (lf 10330320810210796666888) (lf 112155286855744) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 113812943986823) (lf 981894675969933356) (lf 113812943986823) (lf 113812943986823)) (node (lf 7315742763) (lf 1099000916034355242) (lf 7315742763) (lf 7315742763)) (node (lf 3227941) (lf 891810587452260388) (lf 3227941) (lf 3227941))) (node (node (lf 1269903) (lf 6641530507245635469328) (lf 1269903) (lf 1269903)) (node (lf 130305886871749) (lf 8855419039062914973748) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175194349) (lf 1099008064269221996) (lf 16175194349) (lf 16175194349)) (node (lf 3359055) (lf 11409227818) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 11946098738) (lf 1138823)) (node (lf 10805813393) (lf 918813493921579024) (lf 10805813393) (lf 10805813393)) (node (lf 1071978770998051014) (lf 9150512904345811009594) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13724936103172250681444) (lf 1062930883167813640) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 42333143965709) (lf 819744752043212816) (lf 134155183489116) (lf 42333143965709)) (node (lf 6863008549520194945170) (lf 1134990677303099416) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 67626206978131) (lf 9298239996915272777818) (lf 67626206978131) (lf 67626206978131)) (node (lf 16846250203) (lf 76968364376076) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161240211) (lf 900815593925050414) (lf 14161240211) (lf 14161240211)) (node (lf 138550948823196) (lf 9150485866255372320796) (lf 138550948823196) (lf 138550948823196)) (node (lf 1990891) (lf 1062972117538930708) (lf 1990891) (lf 1990891)) (node (lf 3195139) (lf 765693306419363860) (lf 3195139) (lf 3195139))) (node (node (lf 12550627467) (lf 1117002669690388552) (lf 12550627467) (lf 12550627467)) (node (lf 57729259970569) (lf 900815587818078254) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129722466349) (lf 1004418178778546244) (lf 62129722466349) (lf 62129722466349)) (node (lf 3277107) (lf 15838576676) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2483200005) (lf 3228009) (lf 111063828348996) (lf 2483200005)) (node (lf 10846928735012479320070) (lf 9150548910053085855760) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14698569875) (lf 1080977167783411776) (lf 14698569875) (lf 14698569875)) (node (lf 16443547829) (lf 1062942977795899400) (lf 16443547829) (lf 16443547829))) (node (node (lf 702640716170477700) (lf 819744752580083736) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16443154611) (lf 9150512885654113337368) (lf 16443154611) (lf 16443154611)) (node (lf 6241869901) (lf 1564680) (lf 6241869901) (lf 6241869901)) (node (lf 16980599005) (lf 7305676342096147333132) (lf 16980599005) (lf 16980599005))) (node (node (lf 12147957909) (lf 981883685752750132) (lf 12147957909) (lf 12147957909)) (node (lf 1597507) (lf 9298239962830412316700) (lf 1597507) (lf 1597507)) (node (lf 16443613413) (lf 134153237332004) (lf 16443613413) (lf 16443613413)) (node (lf 3326221) (lf 909808494495481876) (lf 3326221) (lf 3326221))) (node (node (lf 10537361557) (lf 981902377450422358) (lf 10537361557) (lf 10537361557)) (node (lf 50033081278475) (lf 900818886352961588) (lf 50033081278475) (lf 50033081278475)) (node (lf 1080994218402152652) (lf 122609103208522) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3408193) (lf 1062947375842476070) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355901063) (lf 3539313) (lf 8707854102468317904964) (lf 13355901063)) (node (lf 59926403964965) (lf 900803493190008856) (lf 59926403964965) (lf 59926403964965)) (node (lf 134154513055892) (lf 9298086864632337252424) (lf 134154513055892) (lf 134154513055892)) (node (lf 16577781943) (lf 1098986069003108360) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745239183) (lf 89620667007004) (lf 11745239183) (lf 11745239183)) (node (lf 1107989974220161174) (lf 918820090991181852) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16980353229) (lf 1004400582834143244) (lf 16980353229) (lf 16980353229)) (node (lf 14093889000144529899582) (lf 111060070252556) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 12282159251) (lf 918836589504331834) (lf 12282159251) (lf 12282159251)) (node (lf 15369576645) (lf 102258876825644) (lf 15369576645) (lf 15369576645)) (node (lf 66528037642341) (lf 1004400584847409194) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391773) (lf 108856349081636) (lf 3391773) (lf 3391773))) (node (node (lf 516129) (lf 6715299469142098378768) (lf 516129) (lf 516129)) (node (lf 59928551710789) (lf 8043699249423435006004) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911055) (lf 16376127604) (lf 16040911055) (lf 16040911055)) (node (lf 3293511) (lf 97867943788586) (lf 3293511) (lf 3293511)))) (node (node (node (lf 5033517067) (lf 3416479) (lf 120959835799626) (lf 5033517067)) (node (lf 1071961176664260750) (lf 8043591147639215128600) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1108007568553951430) (lf 9298122895628379537484) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712130805) (lf 6980042760) (lf 16712130805) (lf 16712130805))) (node (node (lf 9731956877) (lf 102265520603180) (lf 9731956877) (lf 9731956877)) (node (lf 11585104751532957909018) (lf 7896017197248293535772) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 942181) (lf 122605478920212) (lf 942181) (lf 942181)) (node (lf 8658067577) (lf 1062926485121990668) (lf 8658067577) (lf 8658067577))) (node (node (lf 10268893333) (lf 119857706909760) (lf 10268893333) (lf 10268893333)) (node (lf 118211393151111) (lf 963882476215304236) (lf 118211393151111) (lf 118211393151111)) (node (lf 15906726091) (lf 1004413779524010034) (lf 15906726091) (lf 15906726091)) (node (lf 3162407) (lf 13153894436) (lf 3162407) (lf 3162407))) (node (node (lf 1564823) (lf 810727101253910544) (lf 1564823) (lf 1564823)) (node (lf 130306960629957) (lf 9298239976024551850036) (lf 130306960629957) (lf 130306960629957)) (node (lf 7852679251) (lf 765688905285599240) (lf 7852679251) (lf 7852679251)) (node (lf 3490127) (lf 134151828045866) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 286725) (lf 3293523) (lf 1062942977796407338) (lf 286725)) (node (lf 2214830105) (lf 783705504295010320) (lf 2214830105) (lf 2214830105)) (node (lf 990904631520952460) (lf 9298059833138968330294) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16443662547) (lf 990868890009567240) (lf 16443662547) (lf 16443662547))) (node (node (lf 11476787339) (lf 3441023) (lf 1098989367538155594) (lf 11476787339)) (node (lf 16107552912) (lf 7379517368183718068248) (lf 16107552912) (lf 16107552912)) (node (lf 5973401673) (lf 9298239989218691383372) (lf 5973401673) (lf 5973401673)) (node (lf 8389615707) (lf 129749620686856) (lf 8389615707) (lf 8389615707))) (node (node (lf 1812111379) (lf 112161125400620) (lf 1812111379) (lf 1812111379)) (node (lf 12550758555) (lf 918820090991345692) (lf 12550758555) (lf 12550758555)) (node (lf 942187) (lf 882810540257738772) (lf 942187) (lf 942187)) (node (lf 1056889) (lf 81369766330388) (lf 1056889) (lf 1056889))) (node (node (lf 6107144219) (lf 138549404860480) (lf 6107144219) (lf 6107144219)) (node (lf 8486430125394151096454) (lf 1080981565829988396) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846250155) (lf 990896933328093234) (lf 16846250155) (lf 16846250155)) (node (lf 3195179) (lf 13288128548) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335443) (lf 3490145) (lf 945853784188928050) (lf 1335443)) (node (lf 319523) (lf 7527172381168909221904) (lf 319523) (lf 319523)) (node (lf 1728595) (lf 963880277192015936) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250566708) (lf 108856349065224) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 81000834017446539126980612) (lf 918823943845543952) (lf 120953259130968) (lf 81000834017446539126980612)) (node (lf 1482805) (lf 8855337958876459368472) (lf 1482805) (lf 1482805)) (node (lf 12765696388745191309338) (lf 122605478772744) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 68727732019293) (lf 76971719819276) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 29139004497941) (lf 963877534318641198) (lf 29139004497941) (lf 29139004497941)) (node (lf 532543) (lf 8855355975473992138780) (lf 532543) (lf 532543)) (node (lf 8929278100447367282850) (lf 122607492284452) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3318163) (lf 801722103438393364) (lf 3318163) (lf 3318163))) (node (node (lf 15944730714125) (lf 1135017065582231619) (lf 15944730714125) (lf 15944730714125)) (node (lf 12101532535098123534344) (lf 7896107279136445759534) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 110016824881924623630434348) (lf 1062972120760156228) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3408183) (lf 129749620555812) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221666949) (lf 3195245) (lf 120959433146436) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 6641530511643681980440) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14832787605) (lf 1135026961187029056) (lf 14832787605) (lf 14832787605)) (node (lf 8121147479) (lf 945853783786012680) (lf 8121147479) (lf 8121147479))) (node (node (lf 918820095555379332) (lf 900809545872900120) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16443154581) (lf 8855419023669752184856) (lf 16443154581) (lf 16443154581)) (node (lf 68725718605853) (lf 129755190755336) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050845) (lf 7231925394598193938444) (lf 17249050845) (lf 17249050845))) (node (node (lf 1677910035) (lf 1135014320561684532) (lf 1677910035) (lf 1677910035)) (node (lf 1614019) (lf 837768490630152236) (lf 1614019) (lf 1614019)) (node (lf 7449944167) (lf 122608834625574) (lf 7449944167) (lf 7449944167)) (node (lf 3522833) (lf 129752305074196) (lf 3522833) (lf 3522833))) (node (node (lf 10805813397) (lf 1135024766928781398) (lf 10805813397) (lf 10805813397)) (node (lf 113813212455051) (lf 1080962874132135988) (lf 113813212455051) (lf 113813212455051)) (node (lf 7584211047) (lf 1099000918181838922) (lf 7584211047) (lf 7584211047)) (node (lf 3547567) (lf 13556596774) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9739988966106397196292) (lf 3342709) (lf 8707773038774536716358) (lf 9739988966106397196292)) (node (lf 1351139264859291660) (lf 1116976278525018136) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 65426915254343) (lf 8855419050058031251528) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528440295513) (lf 111056580591624) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 13892706439) (lf 89620667170844) (lf 13892706439) (lf 13892706439)) (node (lf 2039991) (lf 1116978477548273692) (lf 2039991) (lf 2039991)) (node (lf 1827035) (lf 14966423564) (lf 1827035) (lf 1827035)) (node (lf 2105535) (lf 9396092940) (lf 2105535) (lf 2105535))) (node (node (lf 7896026202252887867526) (lf 1116999922454822970) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8412634141899923931268) (lf 119852807749676) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282196222757368004680) (lf 14966669354) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3359007) (lf 891806189405683748) (lf 3359007) (lf 3359007))) (node (node (lf 10551816850932691550222) (lf 7600743184681767469072) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 59929625468997) (lf 8043708256622689763380) (lf 59929625468997) (lf 59929625468997)) (node (lf 62129856946281) (lf 1098993770618060882) (lf 62129856946281) (lf 62129856946281)) (node (lf 3539273) (lf 882798991359115306) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 155659) (lf 3539287) (lf 882803389405626418) (lf 155659)) (node (lf 2214797329) (lf 7896017190651223769104) (lf 2214797329) (lf 2214797329)) (node (lf 1062970472097415308) (lf 918836583665762362) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16846315731) (lf 81366276538376) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624500363) (lf 109964249595939) (lf 134154512400466) (lf 13624500363)) (node (lf 32439284424723) (lf 900803493190172696) (lf 32439284424723) (lf 32439284424723)) (node (lf 66526426882073) (lf 9298140911126400680014) (lf 66526426882073) (lf 66526426882073)) (node (lf 8255135803) (lf 666609713215078412) (lf 8255135803) (lf 8255135803))) (node (node (lf 10134659219) (lf 131952334995500) (lf 10134659219) (lf 10134659219)) (node (lf 9224227823600260169882) (lf 1116978477548437532) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990885) (lf 14966489108) (lf 1990885) (lf 1990885)) (node (lf 1056833) (lf 801722100888158228) (lf 1056833) (lf 1056833))) (node (node (lf 6107389979) (lf 963880282359513160) (lf 6107389979) (lf 6107389979)) (node (lf 57729259987013) (lf 1135026961187029036) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129722712109) (lf 1062972119552196658) (lf 62129722712109) (lf 62129722712109)) (node (lf 3457325) (lf 1098987168514752548) (lf 3457325) (lf 3457325)))) (node (node (node (lf 872488965) (lf 3195235) (lf 1098976173398622258) (lf 872488965)) (node (lf 1466531) (lf 8855337954478412857360) (lf 1466531) (lf 1466531)) (node (lf 12470404365078690807826) (lf 1135017065582231616) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16443662517) (lf 129749620129800) (lf 16443662517) (lf 16443662517))) (node (node (lf 86321394720907) (lf 1080953530431176720) (lf 134148204068952) (lf 86321394720907)) (node (lf 64324987297813) (lf 7896125281440327368728) (lf 64324987297813) (lf 64324987297813)) (node (lf 120410684874907) (lf 105014769303560) (lf 120410684874907) (lf 120410684874907)) (node (lf 14020102025499227619420) (lf 801717702841647116) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10182836929063844724740) (lf 1135002774548742190) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1564859) (lf 8043744272225569259548) (lf 1564859) (lf 1564859)) (node (lf 7047258149) (lf 1564708) (lf 7047258149) (lf 7047258149)) (node (lf 3211529) (lf 882786897804951572) (lf 3211529) (lf 3211529))) (node (node (lf 51129505521685) (lf 981896882039767116) (lf 51129505521685) (lf 51129505521685)) (node (lf 1646790) (lf 9298077843139431333934) (lf 1646790) (lf 1646790)) (node (lf 132507057873101) (lf 14966898758) (lf 132507057873101) (lf 132507057873101)) (node (lf 3359035) (lf 1099008059235991588) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1543577607) (lf 3285391) (lf 945863679793578052) (lf 1543577607)) (node (lf 129204361715851) (lf 7895909108658213191704) (lf 129204361715851) (lf 129204361715851)) (node (lf 16443482309) (lf 8043699260418551283784) (lf 16443482309) (lf 16443482309)) (node (lf 16712130803) (lf 1062947375842476040) (lf 16712130803) (lf 16712130803))) (node (node (lf 3154255887) (lf 963859940656201752) (lf 3154255887) (lf 3154255887)) (node (lf 11437260579116744491030) (lf 9298239960631389061144) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12839492372788972978204) (lf 860268902083624972) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 9445872513900345131228) (lf 7305793435686459179020) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3691175955) (lf 963877534855512118) (lf 3691175955) (lf 3691175955)) (node (lf 1613893) (lf 927840484519739436) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 1826854) (lf 7449927719) (lf 7449927719)) (node (lf 3293461) (lf 81370840498196) (lf 3293461) (lf 3293461))) (node (node (lf 10537312397) (lf 1135026965952036954) (lf 10537312397) (lf 10537312397)) (node (lf 8634058124478226456770) (lf 7600959377255090946100) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7449731119) (lf 1826904) (lf 7449731119) (lf 7449731119)) (node (lf 3260741) (lf 852006) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9740205143287027277830) (lf 3449251) (lf 129755660517446) (lf 9740205143287027277830)) (node (lf 11142112669538808283150) (lf 7895990173451506008088) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12617969311018801217558) (lf 9298239987019668127816) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 70926621024345) (lf 851976) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 9346855575561) (lf 963877533110681628) (lf 9346855575561) (lf 9346855575561)) (node (lf 16711590041) (lf 7379481341585722294300) (lf 16711590041) (lf 16711590041)) (node (lf 193522637176920) (lf 105012756545548) (lf 193522637176920) (lf 193522637176920)) (node (lf 2056383) (lf 8707809035685718540300) (lf 2056383) (lf 2056383))) (node (node (lf 18143619751945) (lf 109964249595968) (lf 18143619751945) (lf 18143619751945)) (node (lf 98531217821732469624815622) (lf 918844280247222316) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449976939) (lf 1004423674591936554) (lf 7449976939) (lf 7449976939)) (node (lf 3522847) (lf 93465468026916) (lf 3522847) (lf 3522847))) (node (node (lf 1564833) (lf 9150269686876188377104) (lf 1564833) (lf 1564833)) (node (lf 12249124504285601153036) (lf 8855401024664405458996) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1657395039200723052) (lf 134155384815704) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3260747) (lf 111062083518506) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1204357) (lf 3244381) (lf 891810589734125618) (lf 1204357)) (node (lf 270353) (lf 837748699823554576) (lf 270353) (lf 270353)) (node (lf 1504262753983447054) (lf 8855337977568157040698) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 2007157) (lf 9932275720) (lf 2007157) (lf 2007157))) (node (node (lf 24740152582155) (lf 89619861700624) (lf 16375513176) (lf 24740152582155)) (node (lf 102816619585683) (lf 981868287690801176) (lf 102816619585683) (lf 102816619585683)) (node (lf 66526426767385) (lf 9150666042126304673878) (lf 66526426767385) (lf 66526426767385)) (node (lf 16980598971) (lf 666609716570521612) (lf 16980598971) (lf 16980598971))) (node (node (lf 12013723795) (lf 819750800632234030) (lf 12013723795) (lf 12013723795)) (node (lf 16980025501) (lf 7896107269240841109532) (lf 16980025501) (lf 16980025501)) (node (lf 1990887) (lf 1004423673115541524) (lf 1990887) (lf 1990887)) (node (lf 141304157634800) (lf 81370840088596) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 14698127515) (lf 1080973872671359048) (lf 14698127515) (lf 14698127515)) (node (lf 57729259986953) (lf 7527082325669036064814) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129722662957) (lf 13153894463) (lf 62129722662957) (lf 62129722662957)) (node (lf 3506479) (lf 720932) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1409392645) (lf 3342691) (lf 108864805060676) (lf 1409392645)) (node (lf 10773348927598900822020) (lf 8043699229632225706000) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 16309215443) (lf 1080976068271767616) (lf 16309215443) (lf 16309215443)) (node (lf 16980549861) (lf 882798990016725000) (lf 16980549861) (lf 16980549861))) (node (node (lf 112709673787525) (lf 107212584615960) (lf 112709673787525) (lf 112709673787525)) (node (lf 12148170901) (lf 9298077831044803428376) (lf 12148170901) (lf 12148170901)) (node (lf 9224371956933029609626) (lf 122608700391432) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599029) (lf 1062926485121449996) (lf 16980599029) (lf 16980599029))) (node (node (lf 10537312403) (lf 918833290969448500) (lf 10537312403) (lf 10537312403)) (node (lf 1441222253865320480) (lf 9150566931048665137180) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7852564549) (lf 122610311200804) (lf 7852564549) (lf 7852564549)) (node (lf 3178765) (lf 8707754996888236507156) (lf 3178765) (lf 3178765))) (node (node (lf 10478164982626875817996) (lf 981897979403911246) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 58829174317131) (lf 819754092523339828) (lf 58829174317131) (lf 58829174317131)) (node (lf 139104396091597) (lf 13557555274) (lf 139104396091597) (lf 139104396091597)) (node (lf 3522875) (lf 11945787430) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2617434119) (lf 3457393) (lf 1062957271447437380) (lf 2617434119)) (node (lf 1053944578863022218) (lf 9297861658262689251352) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 134155184259268) (lf 7896134315027861192776) (lf 134155184259268) (lf 134155184259268)) (node (lf 16577880279) (lf 107758045659144) (lf 16577880279) (lf 16577880279))) (node (node (lf 5301985295) (lf 1116982327987077144) (lf 5301985295) (lf 5301985295)) (node (lf 12282388631) (lf 819740897712635932) (lf 12282388631) (lf 12282388631)) (node (lf 139103053766861) (lf 122604942049292) (lf 139103053766861) (lf 139103053766861)) (node (lf 1007735) (lf 882782499758440460) (lf 1007735) (lf 1007735))) (node (node (lf 10268893319) (lf 102265520652346) (lf 10268893319) (lf 10268893319)) (node (lf 11953940559313576148996) (lf 1116991671687872556) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577781959) (lf 129757338239014) (lf 16577781959) (lf 16577781959)) (node (lf 3490073) (lf 1062930883168501780) (lf 3490073) (lf 3490073))) (node (node (lf 8117288054694580748428) (lf 5756068777307456864272) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8634058124478159274122) (lf 9150485879449511854132) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194287) (lf 1564776) (lf 16175194287) (lf 16175194287)) (node (lf 3211591) (lf 134148203937830) (lf 3211591) (lf 3211591)))) (node (node (node (lf 5033271307) (lf 3219847) (lf 1098987168514900038) (lf 5033271307)) (node (lf 11745452175) (lf 7379508360984463310872) (lf 11745452175) (lf 11745452175)) (node (lf 118211661586583) (lf 8043744298613848326220) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872496543863466164312) (lf 115455700910088) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1224996691971784716) (lf 1134996726765027356) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 67623924949035) (lf 7379508363183486566428) (lf 67623924949035) (lf 67623924949035)) (node (lf 193522637144096) (lf 1099000914021089292) (lf 193522637144096) (lf 193522637144096)) (node (lf 1958111) (lf 1098955282677694476) (lf 1958111) (lf 1958111))) (node (node (lf 10330573015638421454868) (lf 112163272884288) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 127008023060679) (lf 1080973869248479276) (lf 127008023060679) (lf 127008023060679)) (node (lf 7181262891) (lf 882810542271004722) (lf 7181262891) (lf 7181262891)) (node (lf 3260709) (lf 11945787428) (lf 3260709) (lf 3260709))) (node (node (lf 1564827) (lf 702640711002193936) (lf 1564827) (lf 1564827)) (node (lf 112713566560397) (lf 9150566944242804670516) (lf 112713566560397) (lf 112713566560397)) (node (lf 17248952557) (lf 1099008066416705644) (lf 17248952557) (lf 17248952557)) (node (lf 3408207) (lf 120957688315946) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1204359) (lf 3375457) (lf 120958225186866) (lf 1204359)) (node (lf 10805780625) (lf 927820693310537744) (lf 10805780625) (lf 10805780625)) (node (lf 999912930287337614) (lf 8043744288718243676218) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 112434676557187077582389300) (lf 1098959680723648520) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 42334217707533) (lf 837759150552727568) (lf 15838576744) (lf 42334217707533)) (node (lf 8929061901273753084066) (lf 7527172385566955733016) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 67626206978123) (lf 9298276025712291807322) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846250171) (lf 765688905285795852) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161436819) (lf 900827139535339566) (lf 14161436819) (lf 14161436819)) (node (lf 16912957596) (lf 9298059818845317169180) (lf 16912957596) (lf 16912957596)) (node (lf 1925315) (lf 1098983322371915796) (lf 1925315) (lf 1925315)) (node (lf 3219847) (lf 765693307493105684) (lf 3219847) (lf 3219847))) (node (node (lf 14698111115) (lf 1117002666804314179) (lf 14698111115) (lf 14698111115)) (node (lf 57730333745161) (lf 918829986595995694) (lf 57730333745161) (lf 57730333745161)) (node (lf 68726792233005) (lf 122608700555332) (lf 68726792233005) (lf 68726792233005)) (node (lf 3326259) (lf 16375513124) (lf 3326259) (lf 3326259)))) (node (node (node (lf 4630683653) (lf 3260777) (lf 7748542345840383574084) (lf 4630683653)) (node (lf 10847144907794593103878) (lf 9298140877041540218896) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 133605092909203) (lf 1117005965339246656) (lf 133605092909203) (lf 133605092909203)) (node (lf 9298276040563618513076) (lf 1098971775351734280) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 7526974222789667537028) (lf 878301993096364056) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 134702322573461) (lf 9298086838244058185752) (lf 134702322573461) (lf 134702322573461)) (node (lf 8389369947) (lf 1826824) (lf 8389369947) (lf 8389369947)) (node (lf 141304224719085) (lf 93467883945996) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10537312389) (lf 1080962877555081268) (lf 10537312389) (lf 10537312389)) (node (lf 565315) (lf 9298275991627431346204) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 134155384815652) (lf 15906676933) (lf 15906676933)) (node (lf 3375377) (lf 115458653700116) (lf 3375377) (lf 3375377))) (node (node (lf 10537361549) (lf 981902379597906006) (lf 10537361549) (lf 10537361549)) (node (lf 99740291179273090748661770) (lf 918833285130879028) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1135039063399416012) (lf 1004423676739420234) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3440961) (lf 13153894438) (lf 3440961) (lf 3440961)))) (node (node (node (lf 108861718642823) (lf 3178869) (lf 1062957271447568452) (lf 108861718642823)) (node (lf 59926403964941) (lf 918817891967926296) (lf 59926403964941) (lf 59926403964941)) (node (lf 1098999269451923604) (lf 8043744296414825070664) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16577650871) (lf 13288128520) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892722831) (lf 85766403620892) (lf 13892722831) (lf 13892722831)) (node (lf 1499317) (lf 927827290380140572) (lf 1499317) (lf 1499317)) (node (lf 14832738461) (lf 882810539720867852) (lf 14832738461) (lf 14832738461)) (node (lf 2105595) (lf 7748542315054057996300) (lf 2105595) (lf 2105595))) (node (node (lf 14429642899) (lf 963872585778118714) (lf 14429642899) (lf 14429642899)) (node (lf 13490495621) (lf 109955995140140) (lf 13490495621) (lf 13490495621)) (node (lf 66528037642313) (lf 882810541734133802) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440925) (lf 311332) (lf 3440925) (lf 3440925))) (node (node (lf 221207) (lf 6862873421732043227152) (lf 221207) (lf 221207)) (node (lf 42336231399437) (lf 8855355988668131672116) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911023) (lf 16376389748) (lf 16040911023) (lf 16040911023)) (node (lf 3342663) (lf 8117369126630537445418) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9597722763) (lf 3506557) (lf 13556842570) (lf 9597722763)) (node (lf 1433745) (lf 8855247886883911794712) (lf 1433745) (lf 1433745)) (node (lf 999917328870719638) (lf 8855419052257054507084) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17249018101) (lf 129749620555784) (lf 17249018101) (lf 17249018101))) (node (node (lf 10805715085) (lf 10939269164) (lf 10805715085) (lf 10805715085)) (node (lf 11585104751532957843482) (lf 8043591149838238384156) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 876647) (lf 860280997248581652) (lf 876647) (lf 876647)) (node (lf 8658067569) (lf 1098955282677825548) (lf 8658067569) (lf 8658067569))) (node (node (lf 10805780629) (lf 131948912050211) (lf 10805780629) (lf 10805780629)) (node (lf 127007486173319) (lf 981896874993221676) (lf 127007486173319) (lf 127007486173319)) (node (lf 15906726059) (lf 12819251250) (lf 15906726059) (lf 15906726059)) (node (lf 3211559) (lf 107758045659172) (lf 3211559) (lf 3211559))) (node (node (lf 1826967) (lf 79169132527632) (lf 1826967) (lf 1826967)) (node (lf 121509793800333) (lf 9298276004821570879540) (lf 121509793800333) (lf 121509793800333)) (node (lf 7852679219) (lf 801717702841434120) (lf 7852679219) (lf 7852679219)) (node (lf 3539279) (lf 990885382684606506) (lf 3539279) (lf 3539279)))))))
set_option maxRecDepth 524288 in
private def p33491 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd1c89750f9868e43e28a1c4e72285432626d90c884fb0ccc13e442589d61092128c22d04a10956116825484a708b41294367868e0d9a258c4e709610f5e1a583d687a30d2c1e843cf86960f3a860c22f2181107e275841e883b13ac20e442389d6108a16ec33105b90c3e197830e84af08b412b429d845e0a72150c22f054111061a6844087130d241c4448589d21212241c4e9090512062748480854b08bc152429f845e0a7a151c22f05450966116825887170d241c5438786920e1a1c1c34907050e161a4838487a70d2c1e943d586960f5223ec4e908f911fe274847ea18b175486244b989ce12e225ac4e7096912ce27384b2896f139c25b5199845a466287fc4e921fd44b6117912ca39b0ff42e051cb82ee4726411875590de1d528e3c1390301471601f8356a387042c8d6480d905220323d4c86f0f51470631183570fa221928dfc109235946f613b808704a946ee3a78864a37316b42d9852681cb0394070802a86af0cfc1ab51b78e1e13ca8dac20d105606d43b2c7c70ec9469e10c91a6a367174c2e88526a363208c436c86f10d946be37086e90d9d46b619f803f025e45fc1ab51ab869a0d1c22e51a989d2196c1bb8482a34f1c3c279913b067146961a585890a4d468e021877e8f131ee43c4429384560a4a899c713226546862b3919f80da46764208733903a1cca8cdc0cf04e546662c4808f04ad465e37e861b0d5d46562968566a327177c2ed8526a32308a403a8248944f289c589809b16dd41d683a9055072e40e283ac39d072241d28c7c39d0a5a0d5a643cc7f097e321a8c6c15b0901462e19786050c120c3a82ec3e307be41728c4c03b06b1461e0f481f303010d6629983588fa320743e85185821600f4157910123071d34097474f903a1d3a8c0c53d0d9218fa895c33f07d206c4882912b22ff1f4c3a8c7b90ea145f61f383e91c1545ee2e5832d019e09c2429c6ff0d0e166426186b10bde21ec43e8852a2f31c0419d43378e060cda8bbc70b09e945d629a8575045201d4889824721d21dc28b9d1550e221bea8b8c34909d613a41c5516f82e204ba38fc5ff0212189438f82948f3721d43cd516d843e45ae06f8100a2d345a429c853520c545a67c185311f09459e08f844085a70cac16951658e5e1f2a19dc3270675458e01a8354a2c30d2402d80e90715457e82283eb1dc5457604283d0a2b71eec3c8c8850f2145660f782010201455e410875d90fa1d72878d0f10fe9455634986910a4d454e2608b7e818f16042f140c3818600540635151810a0f4a8a3d14f2096451c81e514fa29e0f7c1ee8ee8a29f42041f58edca29b39c41ee8e64a297078407b5149830e129a8a3c3e507ba3b42210c4eb01d210828a2c08507a9450e34c843b0969450672a8e7107d6380a89fd13f20960fa4774513f87ce0fb4768513d9dca426c1f59046a2771f0c413c829104d0cee10c833aa273087c0808181010a010c087802aa26f1a3c0c782fca26b0cbc34f91338ba21bea898c4e7065e1a8437d512f808e0d9a896c613023e0a82895c2ad021204c2894c52f046d449e2a9805906dd449603588778ee61cbe43b872ea24705a403651218f920d5a88fc6970df544760ea80c4a2371c4c367511990921dd288bc6ab07da16a21a8c33f06a144563558624a227089401c8261047144462b985a4a21f0694098510d867e0d62885c57504be1692884c7cd109321a442447278fa21c9c883c77904691c8e39188630c491fa63f488750ee1441629b803f06b1440e0858130a20314e41578238a1ff197c0b28480a1fb0d142fe810b086543ee098874d8eee213c3a647378fd221d439b50f9808a0d9a876c14d0c8e05e433c90eb8eae20a443850e78d2a12d23bfc083017916ae1a5877e8b4f16ac27d85a6a1bb43540bf8142a1ab043c102817d02852ae62b983e10b511dfe2c4808f07a51df60a18023021e03fc05e410f8222043c1024007819203b40688063019e001c86a90e7006643ac018802d1e0a03040428081018e074422581391a623e447cc8f950966126c55c842114e11c7e3cd887510bd0026876877c800f033c06880ed006600c486a8f0521ba439c0198009000643e41ec83f71f2215cc1df87eb0e3e1dfc0038f5e8843178421050f9805a073c06350f789d6178421250f580ba00aa85fc22f057e42fa3c1c4eb08411cae3958782a1b31e043eec81d0fb91e1686c8784a1e71b742f8888321e3221442847d590ea1fa238dc71b0fa9001e00380010a9a08fa877c7d521db21d441c50eb88023e727b4c5750ae63da2874c8750f09439e01a80331ef943960ad8204900b1c8c40250e38a960db2870c56710771c7c41d50df8ace140430e50dd80663e6a3cec7230f391f5e38f87d6a1b71fa486cc8751089435e43b877ea1ab00cc0178ea48f0f1dfc43b8786a1a721d43be50d18a9a159a867c8250e8721643a150cd843a02d40eb45c382be058c01545bf8b8614342df416182c2057401550cb82ae055401550c98d2a065c25a50c7819e03e2862c4e707861082861c7af110a21e219cc3270671430615b8113054142fe0898609054142f655a848b18f542ee1c7839d0732398211ac22504690d4e19f83529d1b42e485d802f00663a3285dd0b91c1e00e46fc50b9806200dc01e8dfaa16f42dc77a83e9215142de1f583e71de1) (ReplayFast.packedGroup 6 0x2cc0e480f7019203445f584eb040a170c8658bf109162a02916cb0317f647cc14383330e162f2410c92150f86209c27b87c110ae480425d894312824a049438bd71502122c5f8835b09d248b420781bd038e04dc09f858d0d921aec36280e50bde115c10285c508f21bea943cb031792086490084bb0e1648543e1882709ee4a045eb813924594a1634a9283832e48ba940cb0309262a0493fc13924fb461c912527b843a02e48b551f397fe47cc5f084c9179249e610c9200a3e72ffc5fd8b03179208648f951e7a3ce17ba8f9d201097612fc90a8bf70f82065c42b91f2a4ef085c032849324a713dc8e48178a42f02ec09f81d6a337172c92b4b03960608348cd8bfb050a0a045ab8bc9142a2e6c04d870f24b5466e581820d0646485c5f0919b142a09fc18c8b9b17921a5c2e5921924021f0c25d84c10ffa2fdc92981a117d612dc06b9275876610528cdcb030e160c8c90b8be1041a49d425d84c117ee1a545e48b570136466a93acb0324c22d5a92bc70d24ad466e18c925924a6466a939c77b0fa549c686784f6a4df1e4439f526d8d1e0ed4253526b86721d5c0bc526981ae105a933c4cd24c1499610584cd2401498e35084b8a4c3083404d91d1240a20940f0874301ed497e326815308e547ee2e491faa4bb034420b83970be1496e06792598672483407b429b8d36066414d830ea4af486492ad1e90bdd494e1e181a1096d494635887658eca2202927c2611d7d49360c792438d1e0bfa760cec104c24002866c21b219a490a925c62d0d9d49261ad83a8a48f0d6c22b5245831e129a921d0cb030149060f681fb030148fe1b98526a47b0f0c25951d9a3b213d291dd20d067148e60cb84b6a46f172420a52358b1a103a919c1f5020148c60c384c70d0e129a917c3c3096d48b61ad840f24571b2423052298a6a09848899227a23216a2902c20d2409489610d813903ad47ce5ff86ff16ae0c6c2cd86a10bde12dc2e491f2a4470f0c21052138dfe484c8e852218786487e0d086a1096d48761b884230be71bc424145ed8be61b542f6521b841a13d290cc20b2429485e10684cb24022f22909c821104a218c42b9212a42b1c3419c52138d621b642f7521186b6103a907c0c901ba2e6c2e5824504e148363a287c2a417086438783390f7a1e34131826507da4802904c4e9086a4322903c5b90c6e1b3a902d1d12407455c0db52018e1e47fe19c91fda27613d28fdc0d1082947e63a180f8a3ef215c2f851f5830a06da8f9c3c317d547c604280c4a3df06dc8ab84f4a3db1a5425b51eb8da20ce28f4c7c510b9479e8f184f68eaf1d5c3e151e589ea478e413885aa3c31fd439f51df8b9e09ca8b7d16f0be11d863a18760a3bb20143e751db909e1c828ecc6b123af218c41051d5a3a2433c07c51d38172075a8cdc0d117d5463e419881ea313021c04787828edb1c943b6518583ce20da8bac0f70bde45be3a3885ca2c7213c284513f8436471a89ec0b3005544e62ea85f8a2670dc4241512b81a203e2894c1650cbe43fc21b82dd023e0a8a890c4cd09e5445e12182fea22b047c30982a2a2031abc29886b0a1db0d2c89c50e38a6e44823bec0430ef9437e29590de8e3f08ac38f50c7891e43b282ec03122dd222e2989114911314c488b4887a27e44f2442c3e520b9220e1f5918890fb00d48c746938d2644ca43dc32d23350cde193833690eb08948c24359867e0d62437c26122e921a619f916290b300fc89543418682438a414c03d220120761129128902b19443404233844a08ca138c32d04e109261148248848f08a412347c7842a431a1b7c34106dd0b5619582d48483089c120423f844e08fa11ec227047909ce196827284df0cb413743bf86860efa168c32b05a10b3e19582ce85f70ca417d4275865a09d211bc225046d08e61128238852b08ac14a4335864e0cd21aac33f06a910c61a2843086db0d041b6442f868a10ba3b4c7c70ed11f163e387c48f6f1f1c3db47ad8f8e1eb23ccc7c70f311d663e387588e8f1f1c3a341e79052079a3b1c8290ec51ff641487fc8fcb20a440a474590521d123dcc8290fc91d5e414875680231ee4008477b8f721dea39ec7b90e791cd63dc87348f3f1ee43cf4725903a1c9240dc81d10351cee40e873a900f2074403485790b2215a3fdc8590ff51f8e42c87e28f2b21643ca478f90b21e3a405c86f10151f8643787e090c721f443d481390fa204a3f9c87d0fe51ec643e87b08f4721f43d1478d90fa1e32419c88510651ca64428728902322144084809910a20223fac8850fe91ebe44287ae8f4b22143d2484f909e218a40cc84f1031205e43488168fdb21a43f6482d90ea20b238cc8750e31200643a88008dbb222c36e483791121b7241ac8870db920ce44186dc8a1320cc284483190621422417c82f0a1120b641685088edf20dc284476d906a14220f3c76d03cd1dae3b581e68ed31dbc0f347678ed2079a394c76703cd004639480108e4b1c9400847218e42004238ec71d00211c6638c801085f30ca417c42fd86520bf217fc32905fd0f061a183c088670d1421951bd845a46f28dbc219236d439e27390e6a31b13a48c651a5845a46928e8c21722ed473e387833aa2bb0d2c8ae51678c26459a8a2c34b2289441619f9104a22714d48895137865244da8a8c34b22a1449e1a09126a25f)) (q (ReplayFast.packedGroup 6 0x4e0a9c8c32f06662f229c7c1cf06314e36304829ea71701d4055538987360d5a9c3c32f06354e163368940a707020c128474d825e1d3440e53818cc60bca1b7c3970a96014c1b7537f807a04bc9bec74d046d4dee02091d694fb29f425f8a82a6f308e43119377909e1dda9bac6c906354dce867934ca6e3172c2f75349891e4d229b7c3290d1220ca9b6c70d26d7085492c536980821c9c1a8443f8a2e0e1c21f8484a51f184494746b18d121ac29b3c54121f14d96316863723254a4606b9290a6c7056c0c052f1842e034497884f6a6c301b49afc877046d0d4e028803500da45941a950f5840a046487a535d83421a8425a52e58e024b920bdc21300ca05ea9adc0d901b600aa9acc1850d120bf29abc65d05b94d5638084bf09e94d4e3ff87c5239d4d46387934ca553085c954534f86b6117a9a6c21709ed4d2e326815305a94d260a6864708e14d1e3d487b2a68b1dec3b751d78a760d5a359d1d70d654d0e34491d8a40708340c384c1240613ca969c20d25a54cde0a5864905a94cce9999336901b124c2488a5483b3191c9988871104e203427b81d908e14d0699f8b8f09822ba299fc4bf099a2b8a99ed33d267e122463484bf18e14cfe58b84cd18c94cf62488487192612fc64c533389264cca99dc1650909494e109925294af12fc52b53398d0e476299bd33518c6125455153358912122c55453338922121c56153318c8e19d2997c4952179046608e811904092ce626484cb097a2ce2921c18724854cb62ce8acea65710d423e5329a65213242668a4ca6532adc2658a56a16f42dc82953278e0e084c24a9252a64b084419b5323865e065410252b381ce17549595321843a02e406d8100a63f065c1e484b6a537019494d531d95a212fc56451c7843644f48e3419189be485c0c8802aa57b09542ec92bca63708643dd8334a63317840748422a5b7054c96d5317848a493298ac1c7021d4c4e10c82450d1e063c19a82ff26231ec43de530f81064c32961d2c306a94c362bf8254a50b456c138478f89ae4a123c5c24504ce1e2c3c787910f8209c436a8338a61708548bd870d0f224c263dd8338a5a7061434784c105fe4b4c0db523f86b6137434a83c3245e481c258840503ea10ec2d8923f083d4c1e04e820925614c1686780f6a5471c2c10b92a28f57054c32681e70f560b4a981c135027600aa8e4d1c901ed05ae10b80f90e7e1d0c394882502d613da980c43509014bce979819b05394bfe29e863ea5fb014412052f3a25a4bcc14f52fb8b0e095a97cc6870d614bde96981b4a5eb13342648b28a5e7184425a52f1882a1fee3fd88248323064409b81d6a5df0a2c89b52ed85160bf2971c15325c54bae089829ca5d3059424152e782b6120a972c4f323ae1aba971c3290c9a0a2c16987ad0db94b8610792a2a3b31c048ec52d9a5b210d496fc6e909694b761a6834b096544f626f81f302ae0554912921722794b6e32682d2a5b310d425984810796170a94cc5c90e7e1d143fa885b25314b5e00f8142a50f0f0c96b47f9a50e1fe296bc6df0dc612dc0fa8782a5ab1d940db52d38ec61ed2928c1850d1249440db52138b36484a968c0510a9a1db2967c5c924e94b3602180bca597056c89952c985fe129c3f287b4905f20ec41752c7886a43fa962c73d0fa54b0e2b392c190761f2a95fc7550f7e0ce295ec5890f054aee2ab8388a45f1a5491752b9850a16fa95bc48b029a13dc23792b59016208a959c37508454ac607b8743104a2faa957d0cf17e1204e4098820a55b48348e752ab867206dc3b187c2a553034407b52a789ba103a952d27306ad4a8e2e480d122e94a86404881f09ed4a7e30686608f3b209c27a41478292051c149879d0e414a760c8819300554a6e0a58178a533105c1c985f0a3931d0c3b547f790261fda0bdc4f7239205ea94bc73d10994a5632b86faa5270ed4948c5cf08294a3e30686faa51b173c13852818ace480641d8772a1cb1f0c41384f697ff00ec0554bfb886a12d4374848097ef1c643b8823897e3033c07b4beb899a2f8638084f497af061434482fe979315fc129494197f60a144a04bbb89d243925cdc70316af0ce43588b0390c61ef250ac215013e49624a0c94114292a063f188249283085c5818bc90e1e480419a84bb0f86209c27b8b5717fe132425f894117c22fdc0e481c704364a045408bd709160d6c5f8843508b12d5e5e4870f042e0cd43e1882709ee1ff490084bb17f61c4c5ab8b9b17d6034492c8093013e4a045f08bd70b6e0ebc2fc83690b8a105a5cdcb5717f6085c5e483350f761ebc90084bb0e1e2eec5f0809f24b60a045cd4bbb96062d5c18a8bbb17f64a145fb82810d1e063c5cd8943848a0bfa4a0cbc90e1e085c19a87c3104e13dc90084bb17f62c0c4a18941099212fc5f08bf7032e485c9448beb01a24964049928117ae4a2e1ad83b0a51343141e180e701c612cc21e802aa50f202c239520f80ca03e28f9c0ab0ace1ce641d873897f72fec581870b23e60c545e48b570432485490087c10976215c9078be10b3a12f42f78bf70b8a17242e58695032e12dc5f58b9b233248b6074827ca41f2fec58191f3179208645ab92150f761e4418a8bbb245a087405c920f020148b65fd870b16062f2410c92150f86209c27b87451286250450a8287066648b404980bb037e) (ReplayFast.packedGroup 6 0x1ac06785cb02e645d2668ccd1288e33c4a1d852d287a21043e8835107b25104a1c845319d9511e6758cf119ee19b4a23544d89d2139c2fd85fd19d2512e08a8440a88f0cfca1e88410fa221f46514cd199d633c4a1d852d19a200fc1ab87cb1076511c67b866d2879511e6688cf1288e198c01f943b0a5a0d5c3e5883b287951262b085e50b75511e668803f287614b41ab87cb107650f4668803f287614b41ab87d30ea20b0c6758cd1288e51248c0860919ba0aa466a5449892a04baa23c4e909ce040c085810919d233743098440a88b0d348b352e1855e08da6d2c7cb10761f4c39a87c90e36152c6d280530aca4b84035544380823352a20c4e709d650fe2be83cea87b14b466b854d0ace50ee1ce8ca2a8730f6c1f48ce296af1c0c3438b5694af46c433a4a5194ae294288fc713223d48ce960856483d307a491953bd892a4ef29d2c52b2749201e3a78807025e123c218543780b208faa1ac28104a94ff603b83e327f950ce13088289c7b096c71e4e239c460aac1568e0e9c47384c1578e22a86336448748771046950be2838432a85b0984883c73b220d50ae28e8256a8530c048cc5113a1f6444aa13c7150d02509637885f8a8471a5425854218afe1702a0fc57f0b79505e2978234a74715f41e9533b8b120f52900d2010469477603b83e5014d460e2a68051047d435e18082a29b530c541514d7780ee15cc6bb4da58a960e5c029836c9b2315d412f91909b1b153497e4d878a960e5c2b347dba1ae1c72217c7db085d35de1f283be9adb460c8894d5f8cbe4cea6adc3b10705347e02082389a2b00e40198e009a1b47748864d07a1ae1dca681cdcd0732375a67fc70f09e9337e29d8041046d333e6978cdf0a7601041928cff19b6333c08482a91a0633d49be8d069a0717fc1548109283d33fe6978cdf064a33fc9ba8d031a1a35fc9ba8d149a37503c33a4cff9a1a33fc6818d7f1a2b377408494229a07347c68182af1b2133fe9c982c3282e35dc67f8d1b0552363267fc53b0082345488687d30ef6356c67f825d2835356e1548d6d1ab5345668a8d5f0552361a6bbc53b008208dc3bc874f0fa2443468a8d070212356c6c68d6d84ba361a68acd1507ce346a6afc25d07ce35b2683c2c3065e0cc4098812f034a05a4a134cdf9a5e0c9419783311aee337c683803d055204249c98d5f284250946d2825d04721de43a78131025e06940b493a31b520b0ca13c31d0c620bca9d1c03d064a35dc08482a919be4e4c6af825d047217fc9d1542582120aa49ba8da9284717fca0f5375865e4dd2a10c32f0a7214d46d48da526eb0b0c9ba541f807a14e49d18236a83b082c95553a3865e1de43bb874f109e04c49d186249a3f0aac1548d1ea82b0434a0a541b8a76010411a4d878a7601046c383e728331c9c8865417865e0754365831ca82b1804219541382e201b2a08c57d0b81503e3e28872a81b213c425479f852a1e7c3b7540b90e650263e28338a80f1c2419c5405893610ca192c3251a5d1d2638c8748a7a70f64882539da1a608fa192c289064a14ec29c93d3057236a2863c017004603022d2c5750b49372600e80c09ae7005c01180c4864b36646e28d7300824e7468690c7064a3722863d0c71bb90c961578324a18f0cbc198860905720a7a192c2370bfa042c1a28d4d044e0c943b887790eee20043a7884f086210cc881812f0c4618942478647029a1a1c2638187040e1bf433c90c710e201443f281e70e3201e425353af88e60da42114dc5865e0cc46e253ada75a219a6fac50f0a3a17026f3c05100d935ce19783311ae6371615b92ea9ae734346cc8d73008220743bc87d1067e21f465e4d739b3201046a6854d273a0cbc1988333054e0abc14e829f0206008c2fd851d0c12096467a8d731bce371411a825d063637d4366845e9b8b0cfc6a682270ee21de4400882d0fa210cc2ba8577221a12646fa8dc507b24ebaa01c3fb275d50061308234a7ff15d444453fd89360f029fdc2a710394fe688c85a4a7ef16949e7884ca7eb02ac2638ab8a7e70ccc14353f180d64fbe8ce8564996b14d401982349943328401a802f19bd328665a803b19414fb62a58564a78700f49e18ca4a7d7042c09753e9846e49cc1aa53e7839e03129f2d16506ad4f8e01a835722ca01aa6d1c73500d934e628a85c09a5334e4297852d1a5134e66d1853b1a714f8628585150b794f7e0868718a1d7053499890eb02ed4f76029806ca7b7147431f538182d24e029eccd390556362a9ebc04127ab4a9411b53d3865e0cc46d4938d1aed4f4603a80a6a79f1dec11a53cda54a08d29e5c589011e09629e4d377111520be4178566a78f48042b253c58aea20b2997c463265e2aba9e1c033006233e2231c463091242f2984c7a526114f061d7912ea377042415693b5237641729dac52b055a4ed23edc8050fb54a06297928110394efe2958567107e213c264861ca77b28f424589eea77721dc11a53b981ae079a9dbc7d70e3936de1f18db68e9b0424154874ca76b17fc9d24aa982e22aa29d9c5391be54ec63928778a75f15f48a253ad8ef608da9d5c0770ef21cec05553a980fa15dc1e053a78d960c7a9d2c66d0c454e8e0d29398a743213c30f539f862e2b629cec32f06624e6e08f861305494e66351831ea72f21242d1539588020d9a9c9c32f0666))) (q (q (ReplayFast.packedGroup 6 0x36d616083229b670a9c1914da18a5e14b46954d89807634aa6b7c57f04ad35a66cd8d6386aa35861cc8dce9abb15dc4164d5ba8b636e26aac54d1a4534761cc91c0997336ec6ca8cb9068a21f2660d2c506a910b638c842d105920be336882e86430c8468747ef89822c721ddc4e909ce324c640848706b631a2190c3211ba60eec6dc87ef07c6376437286f30d02373c22584e91a3a126c6608d1706b642f409c8d3789822ca2660c39f1981347627484e71902324c1ad84871a2d1fbe6e98321077636e41f1844b1bb21fbc6f78de9093613a427384890922317c1ad8c769a2f13a42738c6918c64cd426081391639342e2a68d488ea71d4c0bc4d018a5a0e742b34c8b81a2085c93880f8965b15346a24ab9a1c22182390c3430e7a043439043bb86420eec55c8d94957b128424f91849573376403b8343196e00bc6a28d9f073e36ac336852b09d2139c113854d00a2159c41c883f21a61c644278d8d08ae0d348b38b8f1af217ec146862287771bcc19086e50d02374c6ec8ab907761fbe3368dce877700ec296931d0f9620ec3f783ba9573376455c854d1ab12ae66ec8def073200ec296931d0f921f2c41d871b0de61b9434083bb08ae2e3c28b8ab91ab212248934ab989d213ac6ad8db48fdf14b4280854d1ab2115c01d84e909ce0d348b3931d0f9e213c3118d430556348a1ddc3e9007614b419f809309d2139c3f78dc71bde4c743e487d51572115c1a691671b2608ac41683bb080e32021ddc4e909d60eec64584c109162cb409c8abc971f13a4273944a957313a427385070bf64ff4a258de88fdf00ec296931d0f9e213c3f78456910b044c15147ef8a5a13a4273834d22ce045422085fb0a3a143c30e86230d461aac44282ab1b1e1fbc6c248858a5a34ec69a87ef873251223c4c54d1aa91c9e2bf85ba8863478c2f74321812637640f881f90862345c68581d70e4e34743c487ef110a1124684852d00764c7419087c8910b345c04981f103f2075c688849b09ce4cfc3648b8e8fdf0f8c1538885100233ec29780390fde1de43e8910d1a12112415e8d110e7a3412442c2a70ee233ec3f7c52f007208e23c4c4311a2e342c04981f103f2075c3938d1d1bb21e243b887ef054e33ec01c881c8fdf345c04981f103f2075c3938d1d0d920c8a3c4c8010a7a024c0f881f903ae342c68b86c906420af467d8d0504b63404a1084070892344439ec49b28290c8636488010faa0f8c190873d1a22126c9fe94150aee34141808d008e7b1b2429e86ed09d207e4273834d22ce1124303830f1a12344c8c0822d0afe14b401d910d0732198c29385bb0f9615142f2883b0ac11c9e03b83e31bb214a42b987271a221124684803b221a1f243e987cd0faa1cf442483c115724fd2393c5731bb2126c9fe87f10fde1f543c48805108a505468288851a021c9c55cc26119f51c9e2948ab90d460c0439348859bb214a412f8d9115720bd43518727857a0c72218cdd908aa11344428d5d00ea08a43938deb1bc636fc6d083450aee14b401d83df221a1f243e990e9100234dc15f8d89021a18042188011105a1194025854522e236ca69bc2f52322096c69b47279bb2115422688851aba36e42bb87271b3a126c9fe87f10fde1e2440294151af20afc17a919104b634aa393c57707c614b401d910d0f921f549fe8d3304b61c9a15fc60902260afc1514d5d9ac2358c6b48d6b1ade14b401d83df09360e64a2d87c90fa61f2c3e687d510021cf441d884927fa5054a3784ff1aba35c430482bf2302198c8ca4885889a115404984e909ce51b42068df128e2367c6ce8d951b42126c442857318ee4ff424584890fde2ac4640880505d2505485f8d78a8e33764a388d37067e220c1308726a8e30cfc44187cd10921f4c39e87c90faa0fac01d8dd90a5251bc6de839928e24da4696547184c234b2a37c0770ae64ff41e093f504c234ca9fac07727e937c6049840d1bb213a42738dc31be237b46f28da707be126c296803b18ee443424584890f922ac4640880105d2505485f8d8ea8db1154a364727807214bc393546d812614f436484072841347e29d8d1e906b21b441a546b80b2154c1b64721900a1c82a34d1b10cf1519e12f938aa8cb0534109848b0e02472c2795463842605dc3aa882309ed51863a8812aa8bf368c3b7545d8e461f3a69cc50b1a712be657c84c117b9516e1ef910ca7ff097c9ff545989ce13aca2bc08f0b120f5aa2ac6090545514e00e80bc957b13ac2448abca6fb0c0418d4129a6fa04a2a28c4e909ce5112a27c4e909ce13ac1c183850a2a00741eb544786020c62a21c4c1156150660209418a87b0b74179531d87d2443252ac4e71592130418b8a54957f139c52881f103f213ac25f84bd263a2afc55b87070282075c04980b913e22a7492cc21701a24962528ca5109821334565528d81ae4a3263ec4e909ce31dc25f8c7ca877511422f543989d2139c25f84cd165d45fe8bf812aa50b035c2e792848edb042c2fe876c83a3074406151f78e1a172410a8cf199e20ce28bac70b23a236968f185f099e347dc3e04b0384321c3c34384bf066e2c0c3574cd1a77601c20b9ccf10a5a50ec6758cd1288605cc1ab466f8fa61cd433741738b1a1f4c3e5883b0e6a1f2486981728cdf36949ee4173994633c43378cd70a9a014411f856500da) (ReplayFast.packedGroup 6 0x3c92791cf2305560aa479c4f239e460abc80c4f599eb240cc1578f289eb30aac1548f5887230e741c8906c871f39bc1c78e5ea8f34a3c151547789d6037c1025475842205da468c4c109e5233e46788d10a4d118e3318463092a2abaa01c4892805200e1ed849b0e7a133c40b8802a8e7122c4e142b385160aca92ec5c901a21f0c3e087450ffa215c92e80f8a8e33d0c7cc82af213951be2ec8526a557083438792aaa8db166c37f85eea8bf03442e48416a8b7020c12b544d8dc61bac367544b8e221a02a24c4bd23a145d62e49174a85f061ca02542d841a06d2a02c20d036d500e3839330a7fb17fc149534989ce2c642668c6aa5431c1c10992a126914fee15782ad1a4d4f161c791c4a70b113c6e952e189d2139c2659271898231da901c4e909ce2c8c597c4bd165d468e25f8ab6a343372c24d8db8a1f7042ca024d8985720a826aac10b0212360a6a3c4e909ce350630384409a3b12fc5ab4d0b8c1218fa676c03d21f608da66cc1cf2345335ea2c825d19b132ce1548cb2965b1c1c9014abf893650bc9fe4a558046005c05e482f86b603023c4d3c7046d158626f81d68a0b1b242dd4503807a4b8203ec54d195a1e242a6807d1a8615841548d5480fb1e242a6856100fa35641578d5480fb18242a6854b28a235442b0810b1b1205c40188789054e140c28285451a8e45c4676807d0096007c3968cd70e320a8c03a83011a8101f62a694511aa2042c6c4817100621e2415385030a0a15148b88ced0096007c39687350e320a8c3e9830110fa3504596807d2382342a2b0c54d0a9615142b047898a9a354c2a691a11ab21e245968d1d1aa91e26938854d23423564336882f0de61b943408a551a1e04f4228878894ab49c42a691a11ab219b441786f30dca1a049c282eb08861e262738ac90f12295455f53858a9a46846ac866d09f2140431188650e9e3544085905d195949c6938854d2342356441782c11a1d347633684f90a023472938c54d270946862a691a1278a4e1493853d58c620c8a9e2d1a1278a35523a5c72f0e954f162a68cad073e13e401982370ef21d3c399806d001a49c49dfc03d025d4e160b88caca3432cb427c8d491aa942f63e68d75909216826a4c04107324f5268ec0411a3933b627484eb070645c41c6804b00d920be30b854d0dca1bcc34093851aa5158668783210ac2335a0b9c3211bb205cc2a68cd71bb205cc2a6854b0a8a343c2b0c4e909d6010c0e78d47070645c400e928b018905ce6ec85611a1e0adc0899361064205cc67b80431ab24f1427394031b8e51446f483450a5e08940b48ccd00660144036872d21a608fc6c6826b0592430498785fb1aba35d20b9c5611a1e0c846ec817302d233b4417857f01060c0412b4d17a1a61cb2417c4e728063764297822528a2345c6a88d491a82354c1a285fd0aee20ba68bc4e7280605a46ec852f044a514468b866d1ad636f46f08cc3068615dc2fe803300a2517a68bcdd90ace20fc42782e5218217ec0e7861d0d4636d2676c52f19ae33ac651866d234105ce68782b71a1e4fd49b08d0f0642376437284e90de605cc6708ced289a1a04675866d1a2e4efc1ad90bca7eb044c9e7c043278b073c0a14561a6c20c846ec8cd51a7e35542b0930f04d6348c6aa852b1a6a32ac336939580a2159c004823e8ac3139ca018d2d1a4a15dc114852b28a234cc2fe8345105a1f2441c885f1a6a32ac336887d0ac2187469585e50d4610042df50e181060952676cd0f0642438467653619a1e0c8493892bf0d924cfe0e78db4a34300cc02891a0a66b00cc0289360a58b122424a8a7aa583119464952bf82e63382938c4551a1d478e29f804527290a0e14180c0a383139c27583f722b946562c684049a233444a228d04a2cf19b46364ce399b2516467150e182e611446704df7845214a49e24df185420c3a6e1d2bf02ed32766e1849b1bc92cf664e8b3c9b7f05040614321864234c26c4c54d1aa535a6355861c9ac717f431143219ad20c846ed484d8046050a190cd0f1b7e0c846b48df128b235c46ec884d07da0fac6e984511b3521362ba80390a5e139c6c487790eea1cec3e888492716358c2d481a51b361a8c272884c9be336fc19094591ad235c401c8dd90a5e0f646f881a5285a4e2a6f8c3211ad237c46df4c9d89823272426c0390a5e374c42693ff08aa377a6f8cdd91be213746da4df187b215d4a2c8d710a5e37dc2d48df11ba537de01c852f109937c6273933e9b7f36fc190484d909a1deca004dbfa8b2359a6d0c27d050d362601c852f280135c6130825b1ae135a619094591ad2096c6b34d69864251041fa83d9007237642978d890fa635a26c4c0391bb214bc9e74d5b8226050a65cd2c106ad0c861908d0f1b7e368465c8df108a234c46ad85731b1237642948447044a50041a187710ef21f44a2d8d9d1b562cb42fe882c9be30c846f5c4531a1d32e66c48cb91a59378e1ce88689973376422394170ef21f442288cb89ab7356c0178cc89ab737646ad87d30ef6505c69d4d5b9bb211446d3852d1ab5355e0288d569b4336fc1908d0f1bc6111c6c481d308a611446f28df70bfa37646d38da11a76096c6b88d5b0fa61f3c3bd884f27f637dc6da83190d460c0431282ab1b1d378e1308d309b1311446c44dbf9a1e36ec1904d89807236226ddc1d30d9a)) (q (ReplayFast.packedGroup 6 0xe1aabac20b067155ce28b851d0bc555c62699142a9f71c0409384cd29f91d9ea7d8766aacf137436742998dd61bc414c9325aace0b7268dd3250c36346aab7c437090155b60f990e6aad7147c2f1556986b61182ab3c1f3061d55961b8847c887710ec1e184b0aac7010c0a155618af216eaaafd1b10ced53f610384f3104620843aa875d29fa05da8cbd19709e54bde9ac818525ed55762bc85bca8df1774a37555b887641c2317c6eb0de210dc3178614aab3120423e8163070d555e1a6834908f9184e117834d0c26149a45bc8b5116e149a0e0c1c101891b4e32681530dd61bc440587a90da555561568f78971312442438b88aaa70c0479155518b86120a369c47125b6109c14486148cf710dc8c646778cf61b4c33b554f886e43fa277c70109dd553610689f6aa97135c25b51ff843247fa277c4c909dd55261809404aa8f056c98051979046208443688630cea1b5c8cb5545841a5512718ce3109e15516278882101421d74a17554387da3b52aa0c08704a94b4e12280a125a51fde93687f72525472e109814b23951fe641080a10eba47d23b2c0d702a61fe20dac687030e1abc3b281b49eeb05347ba47f986d619343fc553f821633b28fec70f042213248fe9324aa7b136c91c553b892a54e638384f6aa6f027456d55358046007c0755157a2ae13c28e5d1cb09e154ce7fc839d1fc554c67918f03072e387a359c4cd0d662faaa97c4910bd554ae37186f10d0146d68da84f49eb3100c2df4f239eb23c8ca958faca80b3ce47cf8f05055a3dda718d1572809387e70f8e308bd7157c2f5552d9c063b9c1ce8ed0aa570ab41578f7aa4a71c2c92947dd8fba50daa94ce2d055639323fcc7f9082d494e0a59252aa4b125c0a69524aa4f052ca43471d8e5e1c728fac20d23e947fe26591feaa4b0daca91c64708e5548638584f6aa3f052c0bb551d8e1613ba791cf591e113c0e7918f02a2c7458c312551b892a296a85dc1e3082d41d683a90baa6bf38a47be839d1f35019e9af8066aa330104886410f821e059aa8bc493092a30b2668c03319a154561b885e2aa27046c10255118d1e20ca9ced39d0ee11ee63dc885aaa1f020c71c550d89264d329cbd3970ee950de2a99436aa170e548365509892a5352a83cf1505523ee27a7cf4f055240aaa72c11b29c954168568ef307d64152a81c4df24494be601c910727a1000e01c910700054b5670e82a91c9d388e0c392d525f1387e7118e1f05523942a7fd4ff1c351fa63f483c0aa0300f411a54ff85523932a7ec1df036953ee3d49486837313345f59157037153e6084905ca9ef2b342458c96a4d712ec20750d7862203127c7c2bd21ad3dd6108926a9e073e3c78182ad1ee9534e04094d2815b1c1c05654f58b3630eaa79c59b0b3a3152a78c4d70d9d31e6642848918f153be0d0830ea78b4594038466f8cde4f12a59c051296553b62a6918329d700242b24e319c4638c2984c70904224c22a74c339281e19e2a73d4cd178d295e30d8a5709ed42ee73e90bb1cad539618182a2a9c7124c24a8c6ca9c3134421a8456965b125459654df8dfa186c33a54dd8c6e0c8aa6dc211092652eaa6cc7070426125427b54538026514aa6bc48914c15356533848b1711534e0df80bca9a30f7443454b5808652d23c3c787047d1f763c087dd224d533e1f28414a99b0864a5d5337810206fc0625309a6124cda540ca8109ed17ae38285eaa99700c47124257860e095aa60c211298153262488a5ca98f2d642cc8b4ca98b075423054c384321244a5d54c1892a52eaa5fc113054152f60ea80c2a9771c3c872d0e5239d52e68ce806aa96f1a3c8c754b5839e050c01180bca8d3046422040ad892251a427b40a98c9219e2001c0ad000602a2a59c03500d652c68b28868a95f46c427b54ad906a19e22f5c6490bd619e4a55c86d10a952a63e88de2a94f020c060472180ee1c823a4c7490261529608b82a0a94700d41ce80512306528668b806aa93f17fca4ec1090529526e9198354a93304c400780aaa7fb04249fe533990d619d2871c33f21c51c861158720a22700e48894d6d807235b2875c48f21d5076624481d8a2b708548ad4d698a6235a26a4c52d1a914a6e25f93388e9b00f43a6417b892605ea92dc20f253544f60f5913c8e3f085492d4391855a1c7a1c7c391071d234610688d0a85f1304a1752a189124a82a00c0392801141629e8504a78b14b49e2511f865e447aa19c22528654c7601d931ca7730cb49dc529381ae4a4a936c18f24d9485e26f9216a40f13749035497842a2fc2a49c53b2925522e12f948aa92b00cca0b4d158082345298fc4d9263d2fae1068beaa45f135c917528389b24a0a441c33f110521f619f887c9053089441450c989ce4322a49c04106a95246117822d291f0c6ca46c323032a0c3a6f1c52d1bc547c602283f723e1522e03a8575048d522629b9388895312a41ea52e98cbe4ba2839c4d520e5521e32482d2a90b13d43fd8416a0e710d4838c19709694196839907109364192a41c05d070952060f981eb03ad10fe00f815f087d51fe2c083d6a8fb016c102441381a2104a8adc33522b621ea81bc21d01b60812729ce53206e0e441cb9048a06f0e3c72a4e53a06e0e3c7295037872240daa3dc10919d940ce2a6823e9e733ce480cc2a9055e409279ccf490556) (q (ReplayFast.packedGroup 6 0x3b8c7fa8a85212557de1b892e8abeb2c142608c28aa3b05e43ab8334a7d307cc25a4817902e1f3276ec3db1db912be04684af034504c629d804127d102960d88131001e0292800c08507f60312760cec120013fee9278ffa88631c2c218951cabe72a442458c32a3cb1c2c8f285eea49f57cc12e924eabe73a9412f8f6a9edb49e45af4e218a5e0e5c02991249bfb38846fe4ec19d823db412f8ea69c43097c1308e20a003400477a825b1f4d57c610f8100abdf57bc90a45e38bc65572af7d1e92ba9528602894a0abdb14fcaae52a59a3e14ec02092a4abd714dc7d655e991aa122c4e055e787fe1b3aaf2c5330a5a3eaaaf1c52f0a6a14ec82f55e19f3a0f747c84e478bfa17fc72355df8bfe1892ae9c00d2359559e2fe86249c6308347185533aba6314aa97d5331c7137f66fe825d1bf538f612d90069c17382c71e8e2ea78b01448924ec184ba3b028abc0510a6a44960199125046d031e20c80c6883f21a401a93c484eb09d48ab841eaa370984913539f807a3852969c535046d490e2999168a2af1bac37191498c76559a20fc2ed05d6107a596c1852839107e31d828504fe09d437586e30b8a1b3c25d95e109a6107a524c70b2bbd107e18b8313083e2924a8d8b6a9493292424a8c391746311458792d3182529265488a6b152e2a2c9698a48883f0c4c18b95a72a5e455c20f870509e6207c41287af1022215c921939f16c22d745b3868f165a45242f75243abbe2e7c5838c0f186a091492155e18dc61bac13a86cf2b3712ec93c514987ca452220fd59b0e0e107aaefc59d23cd576e122928cab7754842af8da4aa8b12ec8d3553b8abe17c297cc6f10aaa5564acc515798722dac6229545161d30f62af90929823061c260942c9743434c3b8881c950b14bc97c49838982264a4bfc8f3098227223fcc53b26d118be2419332887714fc1d8441f986e2da4586953b0ff2304213ac62f050a09fc17682df05d60c5c20f9157087609d2345c70b23cd10ee366863b058255a213ac58d0b8a09d421d9517153510ee24a8a8484eb16342e2827515363124587870b040e479a13ac5b90b1a171454284dd04261c1c8f3870704260c4c35182a70dd617145d08c031302260c4bf8b69161a3044196864902960614122868b04ea310c21d8c3ca2af15e42c685c50b7a14fc18983b122ad54be5248a9114b62a2c106952eaa7730dc2658b0ca2af54ec5b58a9b161e30e4609820709960284a8b9156aa772a1424a82130e0e54ec41288570bde30dc5b48b0d182254be05095ba950b2a64547952f150918be18b82eb2bb618ba460c54d250118e6533849316f118beaf088c10c7216e413f8285083e15e437882ed2b6a4ccc31d84dd056a0b0431784610a4e1004aef443b887651baaf0d5a72975230646095dba51618e2460c7092b4e0ce431c85b90f761ebcaed863b09ba0c4c46055dfabae155424148c18cc65324999827f050a107c2bc86f1056a0b04317845b08c210d420095d70906155429384951172230498b88d2abbb02c405b8160a5f3096c97c55db8f86209c38495a709ed576612d8fa2abaf07ac0fd8100abab1c342f755d3892a2a7a31cc579050a16f429f86390d9a0b0423055d1892a292aa64c4952991573e1a483470751573608f845c95031bac0cc8a81061d54562aa9514aaeb1f14aba4a578e0e295aae5c4c909e952be3838489295e500aae4c2a10a46432aae3c1f303f6024486547b78652192414586dd0f5a1edcae2d48703be0bf2ae1c4d30d9d57060cb9224a3df085c8f755bf9dee0f9484351ef813a132c8f7540fa81e537a92dc49724b5448602c8240a1871bf424a912097af430c5eb44c389861fdaac3c75110855546aa8933293ef084410389f6924f249cac355bd843213daaddc4cb22ad47fe38791feab731c04a4255b786fa017a9ddd3bb00d94ef60b493bc822b045422b5513a22a0afc22c524b8dd61b8c9254a818df21bdc08b9512874f2a041d355b5933a124c46b441f8692107aad9c4c1186953dea7b849509122b02ad8c555071555ae30482a0883f0d2cab580df083d56be2608c44a9d31c24a7455ad88721202ad5ce6b20d20e5c84955a9899612f459a4c098c8e192460455a7843208341098a48ab4b2f6425f8bd29e9f3d3c7d255a3a0b20aac80742598b060962ad0ce6b208a0e74849559fa5d24ccaacec70b29f9566e1098a98ab3315541c145e38a16178a875c709042243aa602c14d02963012aa8d5572aa15606304958099a314d466849c5938a124424489909667121c59949c5938a121c4d055978922122461345e38a1a178aacac637289955ae28c956aab27020403f8204ab23011405e558f82360c0c14e50bb80b60e1a1b5c64706d642ec239558d8b060952ac5c28b25b556260458204ab0f432c89f5585ab0a325c2438c6cab0b12442448c60a3eb0d341a38456a2af455c8fa55838026007406255818c261172abfc1650c260b728c5d18b0c7d52de116822f12fa53bc4ab516389a212c2861d0c30d6123460a282dc8d1b061c0f3468ba96e234213ac649065a035c9dc879710e220dc13a80a90cea1a2c346823b0a56458aabdc1a12af52f7626484bf17b9465e30d8707232d1fe63fc84f28cef52ac33b557d8b06094aabdc4d1228555e62cd859d17c51e8e3d182b2aab71354aad55778042) (ReplayFast.packedGroup 6 0x30cab4ac52d0a9a526a303c6072cad4f5e29d93d6ad271754ad8569181260402b47c15b2d1b194c24044a5830e1292a9cc20d098213d2a9bc59d16914d1e10b95389e673ccc7c252db86e259628fbc69f061d436e14592ef268e4b6a256c4ad034535b61f58d6d2019406ea9b8a009e4b46742b3408f811e162412a4d6d87da35b480f84511e4935b61f68d6d0886407a6b6ce4507da407c80d844f0216409480e81711eee1a361578d6c8b5303441058327242a47dc3e1868d0f82215c3e187fd0e8a1c3410a962b0b920344294841501ee15cc04d80950b52436cb214905842a026c482520da41a03d2711c4c71c45204e05e8ffa894b08342609177102612929e5c25101c64f2ab45c3f90b814e3e197938ea4eb1f0c3fe85c901a249d406887c30f821d1442b80f72c56024c2c6840aa52b13a494a568989924762b43c0a1283912a623084a908b910f60b2865f05b9066e0cd843d09655a1623d838aa63b01ac68b92fc83b714ec98e40f581ea076c07d44a38e0a1efc3e0886d10ae128c33c56838656052c3b4568183de07f40c0567f8e06061c263941cacfb03449b646d7897a0ed4253c4f51026129a17ec6d705f959ee2969679873a4f8ab3bc0932545562612880872b1158c624984f69b4b172c4bbc70b1b4a5892149c97712e600aa086c10d052558b62be83d4821f043c10255eb8a42144c2e05013880e56642074f339e42404c1548f32ab0f14b4af5552787d63e72a6fd09520f60f9477153ad8a160e229cec22d04f91f6e3ed823ea6d314d49fc9400a6b315342b24879892a1c1cb1847658b9e1d92435c5750b511ede11480750e311ece27384eb07ea50fa1b7c46506dd1e9629c93ad2acd1e86381859b2c5a04b23c3c5fd086502fe1fb8045017d19ce29d839b26d10b4603a82d109f613e43c3824685a308d4159877109fe43a412342b3a73a08d2158c28b0c921a2437e861b0f4a1e84435887905660ac4a6f86730d5a14a416887b326b20bf417d818904ba1edc2f38547007a08d43bc87730e9e20ec09584970ac90b4630d86890dfa0a2c3d288790d5a1abc324886b0ce614a43d082b329be0ac401e87a905a2549ca43854d029e1edc2f39586ab8b16342fc5587899a124409595870ac91e963d287af2b894b96266820d25c944eeb12913b242959d606791c8ace7194c23e56718c6618ac293566f8666177c37d566d8b6e17e2b35c607231959860cf9660acd3056c10d81809103220435656678d4241ca1e6c6990a4e0f3425b540987861012440d409110159963299132acc717741bd8422acaf0d2c29e9656acc3066c01551638792458a8b5c21d22d5597e1b985dd0845498e0d092628d331a6434e8526acbb17543c1565b8a6e4c72b2cc0df0845595e2be8526acab17d437d565389a60f52b28c1d523e1593e38a85f8ac9b1c54b14500180864002b25c0850181592603f80850f05591e20080c2a003073c8005645a1d201ec12481890e310a4e3008292ac8715cc1e05641805e01aa239d521256a11ca8c4c5d523124c323b3c107020a04243b353cbaafa4f2c3c1533b811e4cea7b9c019004a0302790cf73055e0aac7905537813e54dab1fc65b09054bee18492fa9ee73c041568f72ac7b4a3c14f53798a724de2307c60f0c161bea242c6570df6183c242563b87d2378ab1cc6050c061beab1bc209013606dab1ac697061d58ce09b813f01c9477e06b91deac631f0c413934ca1cb1c3410c90e4ac5f19443278526ac5b1b64356562b8b9217ba91dc215247558a632986809aef194c1b8913303f6108a39bd1dd0e6e35da91dd23b01f1589e14682d2aa4705342479522ac2f0a1c07485e12c2e10823abc75724295896385934ca8171c1ca059402ac471c44367562186e24c62338c705269a208c412886d10ae19c4251c6db0be111c62e7832d0f7e1f0c3dd880b277220cc2518470ac3f087436681d6ac3b18a4a25561b83ae024c667561988ee01741c440718ca6120a037c071000201ba40bc817099d56662be83d687070e0cacc848d8aae1bea1b5c48d06d5585e8cc827c8cef157c33b88549a8311846a08458aa77085419c525d842a1c3492e833890ab1c14a9d436b8b921c142af85f110aa216c405836a825300f4094436b8ffa0daaabbc51b2aed58562e495ee920b48ec07d49039206241401556138a1614542dd55c9845e05540ac95c8ac2316141e7560f8af616eab06c6eb0dbe17e2addc7052b754ec6318944aa4ab4a3494887fd0f2d04ce37586df0bf20a1a096c70d24aa0cea002c133000a04b2119d3b1046541de857839720ed581e1a49606ac171c2c3808c4aa71300c49c455e58a765792921c58d248527de10789f6aadf195cab752698b9e49a221fc657087d522601a9488ac1300cc40e54018a6a5002aadc6992ab554f634a953c8cf7195c33d531f8d3a4c7a216c345085943d61a490f48f3f08ac3cf48078216201a96cd2dd25b1051e0a58146a5134b749445509827a1182a6bcc6709822c6aa6ad4d52a12535ab03c5550a4d5806b008c84ac0b1c1c27956038b4244241a85601892a2aca69bcd37190151ceb00947311ad580624a8489119d3fee9278ffb1dd2096c7ce48b78a4e22dc245890aabff16041e74e3d9f5638f477e557faafe43faafed04507d23b8aafdcee320f60f7c82255f99f2e))))) (q (q (q (ReplayFast.packedGroup 6 0x1e8a4b3c711125a0baca6088b892c3176c13e4955892a465a4a8c20d099a58124a7c297061d252e31886e92895251e10c893b8b921d5a477c01b01be45b41d890ed010a011486548e989fe42f2467c54d0a5e159a461c03f1185232601f810b118745fc1ab48bfa4f22ef245dce471ca2180473c47a791c6130449e47a3845e08b4350830e8eb710d4b4747578e1a33c219ec2110eae51d200dc01b06791ace38594628a471c54340451f9bfa382a28cc70109e5144601a9120898b192433a434d830e1314b43434b8e3a01b21a4c217268e027c9574347824e30420dcc219281506d624d84ce80533f7c1559004803700a41a3801b069a25bc0da96ab08ae11640918519069a25bc1a381b508b25a9c0a096ad069a25bc1a38457062a185c1a4834d036a11fcaab81450c825a9c6af834b12a225044b3828b03720b4a1a5c349069a06d423f96ab028a357c24a88bf1176230c145948703731e8c3d341b5938a148c243851f11d2148c243896f068e0d340dc851108ae116430b8123069613041068701036914464b796a4837314447a581b88a2325bc8fa41b98a2218c40dc4511929614420dcc6170a46121c288896f068e0d3422c812303721d6c266834bab9e26a20dcc20d0a4625bc1a3834b139e06e435980930b1a103473089ae8eb7048c30b834b069a498c96e84b103061a0c174942d0eb61d8c3d7887f0d5e251c4b592ed12a9148e28f851112de0d1c1a5834d11de115c22c8617024604f449d820d138a18c44e384cd0e0206d44df926312c24bdc174828b129d147e288896f068e0d3409c84588a330b140a145118a22573c46445118a46144428f8519090e124c46748c99322122c4644ecf89ba03124b7d59b12dd252e1a3834d129520de38585c9106d39861a38349069a3b7c76c8e6107ca3b3c7694edf86920d3476f8f3d07be3bbc2328eda9d9f11947674e61868e0d241a5834d1cc13b661f583dd1db13b7e1a38349069a4144232903a90a7172c4294ed986920d2c1a68ed908ca3b7a41bc837104e54e27c9c75d0f7a473a7a5c70f12dd2716ae789c49e7b0d241a5834d1e7923a6ae788e89e7b42142329066929718d44a54e61a07e119481a4d0d8d0e1c0c3574bf7813650724d0c403018926667fa899584b63b8a4c6c1f90df5256e020853b07b6343439e42c7858e0c8a4a5c13d08b924d6112803900ee2fda48fc2250a6a15cc9a28238914b14eca0c488f87b641ea236c2e705410b4601c82d088d700cc29a93f6867b0d1c1a4907506790ef63a29496867b0cf416f95cf12960cf417682eb134225bc464864904221c240a583390f7e1d5443694750cea048c8d5433dab9e0d1c49a833d1efe0ef41a3834920720d348278d5f132211b423582e705ca26844b788c90e12084468d8dc31352048c215c45d0d9611621dec34d068e413c1a59041126a148c014894b0542403c15582a90516416479689950936114c829433dab9e24d4291802906960d3419e8f931f420ef44a582a11ef20a2c2158994877b573c1a68347077a185c22b954512dd0ef61a6834712de43ac091954508b10cf6ae793cd067a0a04142891f114a223c1de85cf2d6e2632447c96f050a229410a8334877b033c4b787c30f761d143c8827104b6525a19ed5cf279a266419e96a312de09fc4c688a52cfa1724130812c867b573c4cc96c1067a0ef429d891f0b96223c172896f1192084419a87bb0f224f8c028804d04e5223e0768286877b148c01482a1203a252c49a834b069a0aa41458995077a3cf42158f4a877b252c49a828b132a0aac1a5834d077a421c852842b8936469c4b743bd929624d4145895b132a0aa415585230a7614441a4834b069a114c1ab90650fa61cd41de89a90c7e1a1cb538991085604e446484bf28c910ae97288e8877b00a400d8315028605a49ee433dab9e24d4291802906960d3473a8e671c560cf44a582a11c920aac154828b1d025b0c70c433d9c5614ecb6095cf126a0cf472482ab055243aa19ed5cf06920d346af89910696399c73a8e61111e148c014833d054638d417a8059132a10ac1ab87c90e361c641de946aad87265424d84531cf55b0601a80411c555346270863ea1d70d241a68d5f05ce0b944c889a112de43ac46454b18a665342890d4b100d9154e2a991209493172c52456bf897a1fdab5ec21701ed5aee10b9305a60a13d28d5c61723555ae62e591e4ad6f0d241a596a0ad6b1374202499586960d344ad926313295ace3b0942ead5b148c2888347069a1164b568456ad630f7483e56af8b921a2ab56c1410c7d56ee24895ba92df0d1c1a495cf1ca625bab55c349069a5aa60ad847ead4f194caab56a58c6247d2b51c5e106920d2c0748424ad43175420e526fa55249bc94650f781d243daa2ad455222a046c873569f8b324792b45c21b26451b0e52c849316951ae636186b90df5595e248849514ed0e9e385855f09220e9a8dac20d098246d2799c4cd041a4762790cf211e654b6626892d8aaff15e42bd86faa79b14ec9e64f538cbe55fa303cf531e0e0aac79344a98afa12a429e86072cae1164316968a895312a41fc8460ad3b13048d353db8a1a4f6aaf2c15f2d1956b632995acabc7578caf28f830a523e029e6c041279948ce1a8854d24655a6e2ab865307155a661608142814f01dc05356978912) (ReplayFast.packedGroup 6 0x170a015c01b0055149e00d852685fb1efc3dd87a90f5e0bf2833d2c512810fe61fc943ea0cb1aac2d350518a4a144c290851b28e5413e9ff940d1ad141061e189a8a07f1224a6649c393862674244898e9387124424389c2a07309741308eac9d3b3a7412f8f5a9f671304955479f821217fc3cf4eb79f66096c75b503584225472802c4df24213f7e25f893c9f4303ec4b69313132526360fb898c9ca3143c7284f93842658c27a5c6952b853cf610c913a9ddf053cb13494f8332253a76fc70f2b793b662ab96849da714ecac340bf810a02fa73cc40329793986327961c924f1c3cb0540e5803609ac07d80e4924b249449340a5806e0292728c5172b01051e11581469c8f13449444e238082438a68dc7031a351eae19587aa83b31c1c0ec4e0b840e430a054c709015137f61168f9b04b63fe24eac6ad11b1274629985a0939f03ec498824511f5271e4ab89b18e1e1c7a4d7c285121d26a606f87829323194c9d8498b92ae061447348d181f60cb4117870f239e1f0c3dd81e711a220ca4c4c2ab0bfe4de24b9c0fb04d60a1a4b7c285136125ae26684bf11e1259e34186870d1252da166c7bb0f221f0c19680cf042a21ec16681e6927f065c26a922491a31904468492f80764e2a495c0250a420f4c4d884bd099613244e488f32a7a274a46ac973013e23fa171c8d9092a2752170c525045e144c290851b087a0b8417194728fcb1c2c2e4916f2551135e23388aa882b0d6c20640fb89ae03ec13f88a1050222bc20a889f0f4622b493c84c1097e225418a88b2882b1f9445485c9112e08641178025045a0064a5d91cf2bde1efc3e187bb249e166c3d487fd0f5e02f44598415113a10f44558489091622c41748892882b1f94454841503c2078c18b896b1135105620a83b3062e54f444d92ef115903ee07d84d70fca0a044c08979125623fc4c085130a4208b42dd898711aa3fea495c0d10b921c2c47f821701da00941168019125616342ce924f102625cc04984e301ee1cfc3a187f5104a1054b1283b3253210141ad896c925703442e4870b042e17bc95191e710b6027c3a287fd12e603e4a2f839506d249244b648d58b3659da07dc4d711aa085c38787e524f2473ca5d892b0f82215c3e18745045a242449f80c9273a1714af785f10b3a493c4d58093125e03ea49fc2170e1e49e48e794bb125624243e088570f861d14116936d01f2285404989ab249e17b4497c39f125b4a2c4c548d5925a0a04068870f064e085c199822f0a2614841169279239e52ec9b5890f09761f0c049809b104e1ff47fd88f30b761b1428286bb062e24fca0281c7037a23549ce85c50dee105410283b3028a54f40f384a113912356199820304f61bec91288d529b2122c4e88653138124b63f28281137124ae3e187fd097659f492e961524ea517c1f68369075e2622494d09b1f3209747fb49238d622d5c45c4921ac6a0c6248ec7132cd9246e462848b12f524660a081d6922b110422d48f9842a4852251c55f0945238610a9614917322b43d1889e91333fec48347e581d217849ce44d79236135c490821923fe473c47087bf297649e43d484c9097a24bc4948317062a482448a8919124a122c244958b12dd135e47c88b9113224743f284d7045a3fec24884870d8a1b244969629124922e64e794bb123522664e7891b2976248c45c88990fca009c00c8495125a137431896992ad1248e4b3891b1132238449592190f82215c26b89a90b1a271c491916d050d259e3f284d711f208b448bc5b71ff522663f284d7139e246c27183350f861eec41387af12ce22e44d785b71322246c48b93511131245e18a8919062e24542488487125a24941749209122e4bbc4944d0d827259a24b3c967135d33c624990e4935f24ac3f2891b139e0cd43e08857062a26bc2c689c7124649ecb0b49c78b9257524d7c4d7135323e41168ffa92cf1f9448d89cf066a1f0c41384e309ae16dc4c8891b0e1e543444cc28511311f9649787e512521e8c48c86890636259c26c819712361c0c4e783390f7a218c3e1882709ae48940a088b903ae087444c950d123a0d6c2308617246a1ab23f2c92f097e24bc48d8703139e0ce43de88630f861f944b388f916ae34342c6859b0c2e24ac8d389a9135e246418894910dd617e24d7c92f0d0e259c26b92450766137c20549a992ce1b7c38a9491125a124448e84df028255a226bc9a909ae259e4e387a3063d135e48d8f93135223844d78093123650bc49486950f46135c18c863b12ce1b3a4d4c91b017222644e789a9062e245419a87bb0f5e1f0c3a28827045e0c5448c81d5037e073c4d78093004e4aa4491922f12524bbc48b843d124a33c44959625090e24741ad8d4099e31c4c89c49a9923602e444c8093125e271c381953b0f861d149548923050e26a486249cf8432246a4e3c92f1252246c25f9278935f024c48d858d138e24bc38189af11c20c7c10587a31c4624a24d7c91b138e24bc38185130a4216ec1fd809301722264a9d87c30e8a4aa449185d5135d271e11786c9138e23840e78317280a24524e3c91b0b6e24ac36486bb07f610042018093041648643e18763285e24a4aa581830366048c23049c5850a16f24dfc5c9025926be3c189a981924daa4c8d211123925be45c892d05d2245a4b5c28b05fb0bf416947a38342)) (q (ReplayFast.packedGroup 6 0x3b141558e9e805325cc04c9139005211a44b9872b054e04ccaf5949106361ba4341830b0f46024c234872b042e09944be8987097e1a044c289552a062312132c58d08d2137c10b83350f7a218c3e188270e1e024c2348973054e09944e686ad0c3648944e588d32a1a1652132c217066a1f0c413809308d21cac9aa8edf0d02489417141338b1a03ec18a85b70d9a235410a83350f761ebc0998265120e257498b89ac84cb027c48684bd24f104ce18a80fb019e08b48e787bb0f7a1e443d7878d0266241c4ae824504ca09c436c82fb05563ff2099d1cf0f86209c0cb80930a4a144c290851b013e3b7c9049225116d00a623489730e560a9c07d822f045a225c45082cd02661f6418a85b70d9a227c45382452626482c456802921920fa47f1844b28091f661538973059a2284459831b0f4622b410c87d8859b1b7c38994908267228410c88a1112e02644b985d50e560a9c19a87bb0f5e04cc459831b0f460b3445647d9813225cc2ea82cc826703ec1358315113e4c5c456813309b61b3a234c2a712e60c8c18c87130a42009404c87a3045a08bcb1a81f5227217542db84688faf1a54a7847c784be3eba3d8d49500661dc43bc877321a61ccc0c5c83b1b1a0b240c54799ac521b7c83947939e961b848ea475d891e3dd2395c2a712e6144c292872b0c7e1b048c0913901311cae4b982a70e2a02642ea86170bf21b24395821704322282395c0990baa1c542fc858d06361e8ca4886830b2a1a9ca66870f239e124c3de886305e22752353c987253625f22cac0990e2a44e4af5858d06460c6c26f92212516264c4d28d1d12d911a61ea8782859b12fc450870306721ef443195c51245051621a847e8133051404c42738b2a166c2e582170ad2033c385832d0f861eec41387450f22589427a80f901ee45ec13986a7005e0e7c03a854d1066199c8f9418b8ace4e0403641458bca25ca04cc0fb0316033c04c8145115e00941168019059a237447388e50e1e49e450a87a312d623ac47b85b710250b3610b80fb059a11a404d8bf10e8620943e08beb239e261c4ab8697296d0b3626082cd09af49e447f44b18eba58da234c8fd0f462432166c21701f6026cb598bf0831702640a28895113e1e8c45684c124f2228204cc099028a03ec44a88a9112e08340c2824524aa4a341d987970f26209c3fe93b90f6249a44a186d10d061a3c27a84f7115a12ec23484b1086a22aa04cc0fb019e051404c88ed12f224243879210813303ec0c588dd11fe061438794cd239e49e438f91ef0f861eec26080990e8a1ff43c887d70f8d062e07d824524de4a3404d87912636239a0a2c8af01f6051445488a10b9e1c3ca6691cf24f21f0c3dd84bb0ffa4a4493483b3031622cc25f88ad032e1e8c259889f086a135c9b7418b81f60c54a9e889f112e4c4c45641458e561e6407d80cf045a1c3c38f8093028a26ec4848a15122e26aa0a2c0fb0e1e1c7c8e787c30e8a1f1c01787bb0f221ff493c94cd0b9e4a44934928d23be0f8c03b8145093e1f5a0a2c39500a60d0c8e787c50f761c3c10b80fb019e0cb411186dd08ce449c3ef87d900221fb49d4818b0e522344166814502da44fc45e479981f625e44c3831512ae23fc1229255251a0ecc3c9953d0f624c5c4be472b81f61e64380872b12f2259c4a485cf11e51cae38080fb045e53348e792790e3e1f0c3dd84c9097e024c3fe87910e5626ac4db894d032e540c21e88cd091626d2395c0fb252249a494691df27521fc439585528f3303ec3808799299a473c93c871f0f861eec26484bf01261d143fe87910f8e00bc3eb89ab136e065ca8188cd092624b23ebd29124d24a348ef839527521fc43f587350fae4f7424591268f33085c07d89790f32255c3d188ff12fa4d5494d881f104a1e443a1928d04be4aa23ccc799121e26123ccc0fb0b9e259c380832d0c921b743cc95db11fd243e17a86a305da0c6a479c0fb065a08bc21e82e712f626142448647231e4d1a457c8af253a23cc4c089b9121e274c38080fb299a473c93c871f0f8612ec49584bf01261ff44e49291032e0ecc2599503086a57a2487c0fb062a26044b1890f239e0914942529d81f622bc06789810e1e4844487476181f6033c473898712fa082404d8187098e03dc3b09636a5331c0c908528983ee07bcb0d5245a0ea06028e9c4d9032e474a91fc05d28f9486e385921aa46b13248bb521181364daa8c9d19303ad474e10e91d2a3eb039c01550cda50e43328f3c0af016a41d28eac4352602134cab651c7842e4752141c083261e0a0ca0f49c5810a01141fb80c10a7e15f44e24001800200340974d1f84ba14d43e987cd0ef6212468f886b054e1a8c9ed4433821610ca8dccb95177a2f045db8765178508ce11282328ad702c4080456989925a7a27cc56b09f215a22aac031282512362aa848ca1b34364a1b51b389be065c72383c30176101a19bd40f066d006e00d9670879b006c1e6469980361a628d5c01b2cc1465e00d9632a327006c94e517f803658ba45bc01b116d45ce00d95dca2df006cae35155803651ba89ec01b26c944ee00d935aa243006c8e350ed80364c0a0c8c01b032143ae00d9192a1c7006c89e50cd803648fa865c01b2199430e00d91b8a17b006c8d95087803645ca842c01b22a9058600d8160a0eb006c86545c38036) (q (ReplayFast.packedGroup 6 0x116a17dc2cd050612ec27484e71ae62452166c51d0a1e16f2141c6c90b7d080e0db84e709d631cc2608b20836f0b346dc83db1b360bec1668db907c60a0c37b820303fe13a437984e709d614fc1db8ce71b5e373ca0f8d6704fa16fc2de93b10a2a14741c5801f2b06110418a913f1b96535424d83b9048a307c24481b6877313a42738bb514e2123c5d943b785f60b346dc83e30686376403e86e50de6139c2758ce723c60e346e7842f1bbe1a04295866d0aee372c22594511a1e360411585ff276a217c41683b7077232322bbc4e909ce15da217cd4f26c211246e5849b0216119421791268aef126c96044d78e661552166d44105990a0e14184eb09ce135c1e78db885c301446a7428385060f6c1f184eb09ce135c1e782e10aee366a2c9c1091af115de8f18ce685070f6c1f1834309ae17942c98d9b19ce14fc02282831ace15dc69880450a7e0a0c6b382290b82376403e838d09d2139c2978565107220b43648ddf0bfe17f46c094451b95164e27584e709ae0f3c17044d785f6164c1f18ce707b6366c02285150a3a148486184e909ce0a1486380c1088200746e591711b5e135c6e7459385f615f46dc44ef8026372226bc4e909ce126c23284c9192911a6295852f1a7d0ef62fe85ff1b3a0bf6a288d7885f70b34170cddb07c236e2166c4e709d645746ed83ed19cd0b2e97092028523137431891ae851f1c0493b426fa4da204440f84ee84cb065c72383632365098e2fb9654847716bc2da8526844716c42dc917e836f30841da8c1c831b07243bf418981c6039c87640f38a6e0f9c355945d06b10266336839906a21f3c3e5884f1076437a014c02901f608ec07988b311360c4c18b88a1113e225444b820b030a02643da87c323d6250a04cc7630131034e3b892d2813303ec0c480d301aa078c01480f3113608ec4598897062e2254189889f030a0914450820b004a006405e888d044608b416182df066a22743de82fd0f1a0a3c14880991d3e06dc0d98ec504ce00f48ed888a813303cc014889b047622cc189889f112e0c5c44a80fb1142082c19a87bb0f5e4c5c45681890192026413580a1114e43141434189805203cc44d823b1166225c18b88950626227c0c280fb1142082c19682fb05d60b7c449889d0296079a079c23b00520264079894512661c3c47d953b0f861eec3b187af0312238c18c809b0f4650bc49e418991f603ec067831512624c5c49e878f142a24da079c0fb019e0264012801901e60c4c18b80bd031a062446e88e5048a098ca9d87bb0f221ebc13893170db223c44a18183245e28544754263862e1c2417688f4831303cc1898317004a006405e818d03120c4c47e818501f6026413582870baa1c3c8f7891d120d06260798313062e009400c80bd031a062419a87c301360ef407d418d831203ec067832d045e08b447f898b11ce255c04d824505f63aec75681e705960b7c4a44189842a082447340f3847603cc10a898681e708ec07989690f460c444e688f71226026c4c383350f861d8ca1740f38476244c01480fb019e026412282cd030a06340c7818911ee27344c3897301e61cfc3a187910f8209c436a953a81e7261c07d82451122033c11185d5239e1eec3de87910f1a09bc170878b01e6098c019805104c90b86049809f13660f0c17042cd81f6033c17d80fb065a079c16682df12a50bee07d82450f2e1ed413886d912850b360a582eb11b108ee16689730476229c4508703239e132410c87bd10c6248c2cf8896847700a444d88a101321754351889705f6024c11d88ad0f460f0c18f82e189b21caa11dc703239e1ef443187c30ec60864014889b111a03ec117822d0d0e4c4c25f889f1246469c88086af0622164c130825f05c222547ad8f65113a304411d879e85f7225c45080990baa03ec380917904321f0c3de88270f1a218c17d846911621c5489c858d04ce248c12284bf117111a645180990042146c24891a712a212ec25f889509ae22b217dc89701f600a444d88a122f21ef43c687c3104e026417d88b105d60d6c4498e0b092a22548d3831109be12fc44f88ad048a0f0c8ca826685f700a4176889a84e71f0442b86ff0b9649949b882730be10b3617d86a3005202644b98469059a0c7c3d1896a859b0b343d183111fbd0b362ea82cd251612ec010851b09ae1652166c6a3063617541c686a7042a1c0c19c87c3059a085419c87c30e8a209c07d80cf0e3e03e40328dfd05d60bb41cf934711ad1cae3c181f503da2462353c4bb0042146c25f897d09af0f0c0cb84b3086a0e2420e446992e60bec014809901f608b426b86a70f46136494392830d0611a447f8957048a3fda234c099042a11a45cd46a781f649e447f82171266259c4be83110e02255c0c789430f3a1ed22cac0270042009400c89031f42256226bc4d724f2239a26bc6a3063e1e8c26b876101f6033c94c44698b1a44e217dc2fb0d4608b47b995eb11310bee09988ff12ce167c10b968885c7026c95842cd904e543417588b484cb1c943bc92d28267132493c4029854e25cc166802901f604cc44b89b111fd04ce0998469062a25cc15382cd013217542fc87d90b1a1e8c014821701f626c4353413381f60a9c4b982cd00520c6c0998245138e227a099c2a712e60b3401480990baa1cac099891d1ee504ce117822d1d76) (ReplayFast.packedGroup 6 0x15d469694591a49029625d86ed0dca37642348d3102e6048c01e80a50d9e09046ef81b706b600f41ec82af046e1ddc3ba884f10920ee414a85070bfa164c35586270b42157c5ec82b51b01164e27484e71b1e51146f24295a74a0a521dcc03d055e08dc3bb884f0bfe4ed414ac88b1bd909060db83d90976117ca28848f077608dc6d58da71af21ddc35585ff0e4502966988173007a048c6ec8d4f014a11a40db83d90976100422f9451091e0eec11b8dab1af21dc43bb81090bfe1e6c4278ced052a18940d2824082e737646a780a5036e0f6425d86ed0dca343c0b981cf267e1b3c20083b91b5635840b48353199905ce6ec84691a9e02946988d0f09761bb437281730d9e4cfa0b9cdd9036e10042c982ab02e616be6b08d9a82e706dc2008d0f1a9e37641ec81731af2073c6da83b90d4605a404c83531985164e0db840107b2366c1ddd51924e6337a1dcc2c10632010c37681f9296a356c187827f261d090617a9398814b376423483b91a62377c6ec81b706b60f640ff86e509d21bcc052868119d64ccc336913f07761fbc1cf8ca2814b376403e81b707b212ec0f881f9064206c401c8123055e075c6768237001a042408387710ef21ddc869874f0e76213c8198241000a029419680cf041e1eac3b394390c4d0ee66ec846909761e741dc8dab19c20c840d88123055e117c67694510b250ee63ce8dd908d206dc1ec84bb09d2139ca8c80410fa61dec66f82350b5e33dc190812328760ee22d7c4bb0dda1b941578d0f06424afc2d786cf1b691e7625d8d3f1a563354190812310b2117c3cbd4511a4d1e2e245849318c91d7666f853b24e6546236ac0510aa91a9e01e92808b5f06dc25d85af081a335c67943378432122432383368aef360c2328d7a859733dc1558cdc84d30b0c22d41dd81060a0412841d983ba0764a2c8d711a76097c69241d9993a09840ec41dd99e63354674825d0936338a0eccd2d093634ca0dbc4e7036e076416581dd04d20bec238c48b2999118ea6682fbab662c1a134d443149907660ee81d9062e06dc2738c7d093a122c3c541d983ba06dc27484e703b24cbc1348c7d09161272134c6f3276107660db86a7036e139c0ec878a840736f424d8de083b307640db84e909ce0c54a668c33186a30e460782e721b630020ecc4e9036e0774231870703b212ec37b86e503e207e42738203054e050418b81d718fa0bec24e85230126191c109875d239e53a43df87bd10f2202c3c685f92a4616347108268840713a40db81dd08c61c1c0ec84e709d61d842bb8c7d093a148c36a8647029a084c68d91cf190631d4238828104051d865b094c114bd15de27481b708c6139c3b08281036e15dc3cb8a9126260c54546479784260cb427481b708c61c1c27582850f2e191c0a6879d1862287406b85cf157a4bc23cec14d0c8e084c38391cf10f211c451a479789d25334619457789d2118ca668b9e885f28ec25f8a3684072ebc25f8bac83bb077421781d90aee06dc10185cf0e570a04578471f8c5a149a2d7c1f103f2075c95f8123064107760ee857783fe44fa291cc35097e30ea0eec42f036e07645838327240606dc2bb81dd1652191c383848909ce2c9437b86e509d6473c3dd85f9106650fc24f8dbc83bb1bcc0ee442f83b206dc37984e70e3e13049708c35207e32040eec6310a45076e24394cc83b306dc27381d9034a15dc16584c1186a1bcc27394cd09124ec464041d983ba048c0db84e703b2076c09c8927093a06dc63e814d0916139c3958213097e370c61a41db83b2077409c86a303b207740db84bb09ce13ac0a085af0f2e076c22686311a6a367c6f080410a7644343e78819099e126c6de944128b20f3c6f68d1f1ad5076e25d81b703ba07640a085af0f2e04dc35186ed0dca139c27586cf0b1a50fc16681cf062a10bc5c782a303b634cc6938d2b100634b20edc1db055637a46d5895b1b8d076e66e8d831afa35e40ed849b102d1e5e09b86ed0dca11543678def1a6a16341668315085e0a8c1558d848b5f07740a084bb036e1bb437284e9265e18c436783150b1a0b34442842f1a62377c1558d80893b468c55841d9836e0762141c48b029a518a0eec1b7097607c40fc828303ae16bc0eccb270dda15dc37284bb0406172438581d90d9e16340db81dd2bde2c1a0eec1b704322c1a0ecc4e7036e2c9416585770c2e18c459484890c8e0764a579331093a077441a45af8506343c0d88ce68aef06dc27383b78e3e2cac25f8b248507343c0db84bb05060edc2d794510f2e165427381b709760a0c1db85af0e3e0bec63e8c87091615dc0ff8b2b227e2ada3cbc1b718fa1b543cb848909161e7425f8c8905de2ada3cec4e719020bbc558479789ce06dc3c5c72b097e1d86a668c348e57533461d471f8982133464146d5836e139c357cbdd17c516bea2886ed0dca1b3c6a3863b0c62008c0138d73218e16bc2ca86a7a99a2efa2d7c4e903f2432c99745959b0a0aa469a43b7876e139c275915d1b710ede1418dcb036e139c24d8c7f16fe0edc64185778b36376a1dbc4e7036e13a463b84bb0dda1b9436786170c6232040dc8c3485f72dfc25f8b848507139c0db84e90b1a16fc14182fb062e10bc2479445076d123e1dc8d2119f60aac682442f89d62f7c5ed89bf177d0ee69fd8d93055234fa1dbc4bb0506)))) (q (q (ReplayFast.packedGroup 6 0x32ac0b980a51ba61144653803d00f907c60528dd303fe1b9427481f10de60e341708cb708a20604340933285c30d3c1a94241814a374c666844f196e0d4c1908caa82570fe417e812b048205cc0528dd305c20b142288d3f27ae36aa170c3f905fa090469882e102e20b0c690424182e602946e981ff09d207c44a092c502d20604229845109d634fa0ecc187236904ae17e8173025615dc4a0412b858204aa03ecdd900fa19b4940412b83b209040b9812b006614e411b8777109e15dc311412b82e633ec018817102561d3c43293a51bb107661fc80a51ba6111ca288443077a11140ec8d26888b05cc29c933527ae05c468443bd814a374c223844307f20ef422281d999f634ac0b881d8888b0ef40528dd3088e11140b88cfc888b33f429c817302124dfa1ded4511a8509061fc8173014a374c27484e709fa17ec12085ff0bfa11142828171266a35442208443020646b41de450589d2139c6884445814a374c22382b71b050bf61fc86e50de61a0417e8171088911b60199280888b02946e984451bb205cc170844f1a5634cc17e852d238511a6613848b151d1196244894087f30e7c6ec432182e64f5a170c1731bb2353c236960883b314dc0ec42cb8bfa37da0b9c3f9059605cc153812305c2349c9fa850485c311940528dd308a20d4c1708321199a32dc2c98539008232e2190c46505960a9c0528dd308a20d4c09182e103fe1b943798dd90d020c846a782f305920b746c693f521a63384711846887f30fe468745778cda3762165c1ff03e206040528dd308a205a423282e105960d4c2bb84eb9b5633342758d5886a70d4c6ec457783fe07c40c080a51ba611440b48595196e35141dd8735108615da2cac53900820d5c3e5883b0b2613ac6a74593995a15de6ec866d119d0b2e0ff81f1030202946e9845102d211941708d3f1a5632ac691803529120e6c02882ca8a0b0c8466a4469864233da232cd3508ca344c2348169198602946e984511b3e354c275839d1bb113ae019857723ad11a60b98d8508ca344c08980a51ba6074c1539563064233aa1fcc2e107f111961708def055e34d21fccddf055e34c2170c2e11a610d4e1cc87f085c3376423285af1a9e376423482fd007a08940528dd3088a05cc27384eb06a60fe495f8505196e36746cf8d9502e20b841a2810b00ee1c741dd450588d205cc0528dd305fa37646a783530a5e01f401e86cb054e0d5c3e5883b119e159433185e5091f4f6c28243538a5e123c1a98ca319d605c49c48577a2ca0eea1a9c52f0aa6164c6648ded1aae05c4b3c88c9013a0d4a2a9c26107d61fe2247ccb719c2367c6d38171280211b643b83ba88d302946e981d50d9636ca232c0a5270910a61cd93cc877700cc6f342fd814a37ac6e942cb9b461f4a0b9c1730552048c14480a51ba637642478d4f0b2a32ac028839f0aaa1cd43e9887d089e34aa14ac9e9091227ba0b9c1731a1d07e600992d682e70c840528dd308a60a240b982cb014a374c02181d3054e1bb40fc8db506320c3c0418ece82e702946e984531bb211a403e8447045634cc69f83450c0234d433682950d461b3430e8d3b10be05cc4164203978a12fc5e541d9855a46fa0dbc74b277d05be12e886a825734cc9f58cfa81af1e2c55540a59a6237640528dcf073e32fa052c0a501ae1fac3da84e909ce04ac0b78c5f0916373a0b7c1690892048c0db84bb09d207c40fc8dcf266618c43cb81d707ee4682095c0a50f6a1fac06b812b0c120ae422481230c2e07fc27481f109d607640b78385289e060400f820308da4cca0ecc4e909ce317c55282f118d206e4614416f814a035c2248dcf1b96126c1a280a50f6a1fac06b812b0c1206dc1b0822f0dee1bcc2ac85270ada0ae4224803d0a5e01f4112816f08ca10a46d6882d0f6647043b881d9046905be2748aa3097e130417882e50e462c5c18a829e8257112401e81231a9e13a42738d5502561d346c28d8302de15dc6bd8c5f224e1304a3087de82df07fc0f884e7289e06046be849b154904ae22481b706c20d8c03e86170256513c0b7849502e232cc353416f80fa13a427385951986080c353816f295e317a095cd55007a14bc6a7807d044a1bdc379855905fa16546f08d850256207467683450c0200843b881a5105a1e5c2b6871e85fb01f424a88cf0d4e20e4154871b1b061e746bd412b9aaa07fc0fc8123024200f4297822509ce16546f08db1103a33b41a280590ee2260c38c80730055035e3f581231a9e1ed425d84e909ce13ac1dd82fd08b23504a288103003e0e1406b8d9f092a1e7a06bc03d0a5e06dc1ec835127ae1f243e982a90b2a1c6c86987511af6125409580590aa650dc1a09127035206bc06b87aa87771fac091852f036e0f6425d84590fe251441dd83990b291fc66cf839f196d1fae0528d0f08aa4d843f5926b036d1fae0e780a508aa0b1437681f906321fac18790bf05ca4fd23f5c1b70976516420247d98fde31a217ec1b707b2233c42087d1292601f425d81230d4e116415482fc852b343c19082948f6b4a2c0db47b18a5e01443d8479f9a561d346bc479d88ca449a3cbd349098212fc58f478796a612fc5ac400fac86003c3c347678a720aacaef47238e4613a4638848719311c8e27483b9892212246324295a67e3352120c5fd0bfe1e5c69941738ae6) (ReplayFast.packedGroup 6 0x25aa671c14b2069337e29e937519bd3386150948e99bf2c9447a4cdd9fee096c7cc4b2d8e122cb266bc3af2b3d33568c4930d003a0e2a666c3e91ba13326626848918a51216242963f0a4d330e32d85589263057c4984cbf8a4e251632d8944996f3ffcaec8ef0996713940e9845c995b3bac12d8ffc9957096c7f34ca7865e0812651c6312c45019e0198066993b1b9c37c85f899331534a758d8c992b3adc7b14c8d8a5e4f12643c6e12849320e12e82611d8531fe7fc825d1f3531f615e8d0a98ef3e1c7cb83951c5130862818f46983f0d6c9974c1d86f200aa60ac323063e0ad44d24c118a661aacb014c0d9f2e05c47824be39fc63df412e904a97b738e412e8e289773122c6264bb5a34e2efa5d9c58706412ebe4a0849514f12eb68d38bbc973313848d74b7f8e2a1a0437a8b7e971f09847d24b899d52097c7b74b7f8e2a1a04b2686e907052cf621e9332967338ac1308e049393094c128850d13912cd693c8c22965716b42d9908512b92c9635d857b0b8109be6128c2f184630341378c289633313c5d28c2326263052586c29706350ac655b8a8d05622a2255ed3ef00dd2ae65488c392a4630ca552cc4d18aa2f34611833718a529c65558a8f149659fc5524a57a99a308a51dc491153528de0fd878284af022c12b4a35858252d250ac301053e1474a2d49d5849a0c0432c82dc88bf16bc22f49d38cbe4cca4d8c32313620c7a498c43908fd19e638286788ecb2e645dc8be90eca2fba29bc5370a76490c7d7469b861e1a6c49849cd860244b425a858a939300541b349c78106435c9c149bb81b206424dcc2b5058204824dbcb3d099a12fc59a49b5865e0c844a8c3f912a126860ea89a091b3236437249b3a2fe1a0232bc7130cae0c824d8c2b5061d18be37a81fd0c5e37324d6c6f30b7526062c389809357045c41849a58d4253ba47dc1c911f5264e30780c4931716bc97f49878a42144c2dd498385ae0a8247ec5d111f9195e24683890cae430a4c0c30904a51fc61e3878288371fc420d820492f3026c580497380fa0e224b5c21d03ad25a6a668b0c92cf1ba418282dc92571af449549638b5a1c4c2d986bb12bb1964190495b80fa0e1246ac26b01f606fc05a88d492b335ccab14957842e4d0a4aacea527ae3b424a9c57b12a31a6c293494da52a196c29349498c92295a43bca2525362882303c60710ee55547d4494586ee15624a1cd1700d924f629f9420926f084c4f0426f899209ba22fc60108bd0a6e14d830f12631a7c293492d866612348b0492b8d8e0c82491c4dd081924662cf932c922f04640ea845a921f12341c346598cba1964293490984d603ec199824b060e41d41024295a77a0a52481d1ab096d20be022882e91ff09ac07d85df0bb623f600d952a91f7431c06081670c1d16162c2832091ef0b0c19148f58cfa19fc19048f39cb6388481d48f19e42387c1ce8f2291df0d6c2df48ed85563b22475c6cd064522de27581c7037a22da473c57721812396183831891c70c1c0458d6e91b30c1c10248d78d761b14190472180a21c8246ac33320ea03723f8c05d0fe1234e2e194828d231704348852691a3028404f89f8919b026c58248c98de61ae42e048c58b56451a461c0810179111622285ba838302040e048bd8a02159245cc1712712230c3e9800d0e6a155245bc167040922d615793d69007522433688030f9511168bf84448d7f1afc2d748b3808a100406048b18aaa3c2a457c52d293522b615787a4915701442a693f09153183c06048a7822600aa451c0ff01fa0812450c0b91135227e10e819503ad22760fa81fb0241226e31a93d4912b22543bc4899acae250244bc6c52c25225601b874f0e765262281c5390a05224e88c9064814f00e48838039014d029605289408fd315cc3f448919f2e425c155901c906b425c7a0908b1dc642544488f96906315dc1504805906a201476d825b1fd9201612e82611d791fb62c283d68a131a6425b400f8a6215cc1a1849b0bfa20c428487ed100a003a052c49101492246085868c911b0c84367832f063921de30382af055240ba432cf9903623a921e5c3cb096521667a08f970552407241acea31f1a097c7b3481797122de42448b729027133425f8b18900720ec27c47f188f64aea3f5c08d07a91f7e89d81008f6b0cc40ac820489d3087427440dd843e037410247b3886a458a3d5c43509a24d723cfc30122291e7629d95188f2f039413e477d8a5643423a8d35702ba11023a5c53723891c8e15693fc8e3b1c745bb8b6f0b322dea38fc2af25491c76a798c510b3e31ba25ac3d307a2161425a407d80fa48fa246c07d0919098e03e82628df701f4b1e46f780fa23ba379c07d2afd1bb603e968a8d7301f435c410f80fa043a372c07d2b111a9e03e966e890b01f4242469380fa51e2307c07d2b25180603e860e8b5f01f4b1c438380fa0e0a2cac07d206d164e03e911e8aef01f4947450580fa43d2275c07d262913a603e9322823301f408c44e780fa1a4a222c07d210d0fe603e9134877b01f486e43b780fa43521a9c07d0ef90c8603e86fa840b01f410242fd80fa183ca3442c78d920b1a170c07d247e0e1a120c52b1572188a0ffcb39076d07c62bf825302e7023c90f412b8c123e3a052c48917a101f66e7812b195605cc120861703e201f49eb8cb680fb)) (q (ReplayFast.packedGroup 6 0x101c20c9012823b047425743f18fe60fc28aec32d2ce945268f485ec9d5319b475451398dd21bc437a894ca26b340c6cc47eb8afa1faa08dc11b0541449e9d183dea23f45f472d83ed1c01421e028854d210d0b8e10b82e2815302a456b405fa0ea017a88cc25d1e3544367fd8d24a21342549148f969aeb35d43ba5107aa822362880c0bb016641d287ac60f2599406e0898692944f2694047926291a3289c468901a86b31aac1ac50f1956a29b45488a4d0e12033c9084d21850a00a469050eda99a46e247dc0c1003a23ea466c8cd1435437ea668b6ca1bb023c203503782c64372425d3a1109539662ba903693a30fac72c435993a20d6286ec0e72b6d436686c946a97674e4c5d9945aa1b753344ff4cf383f633ca86bc1ed232e075a4a9c08904091afe1bb895312991ad635f86b5091a363a122d4cd173e091460750d58d2e0c62868cb6316864a4c5b349b58ab226d20ddc137037601f401548e986aa23a445749d1a2122742865d149063d4326366922a88d311a454ac493090e2a52862caad24d229b2861cc39092a2a42843d19f0ac9421631686370a4d40ee1ce93cca06f14d49fc8238912714d44498234a06b425477183ed212140be9cb8234a0533564150448582b6253424286f12cd6581a1bcc37900bd409ea668c2ca01f0aeca23424f849e09f27ffce6b1f2e42548ab8fca9fdb073c0614fe7a83e557413e4fdfa306528c3c0809f295100268c180090ef93ea668391829f43098476a4f8f8bc248b27c4cf97212a09747fa4f8784ba3f9a7bace2b072e3e224ccc9991f2d388e1268e229ee30c8424686608f8f3aac3e38f7080d300d40344ad19566166c55b46278b362b42310d4f5186d13f631384fd0c410fbe1d983ee9ee758ac878945e9edf0d7c0154f67839e25627b2c35b254d3d6e07e83529de3020c5f7c2792b192e2e2458bef0b322e2a53dc487092629ea76ec59b0bd93b6e2e5868a9db335641514ecf854244b4af24ec3906244b4089845a9d7b455420e4ebb8212042c8134eb79e5a3dfc154900e9d5b40a47a682a91f453a8ea668b68971f3bcc5c790ac8b7714742dd4e9fa34e308a728d02105523e6a723cc2f097e30a23c4cc65097e317a255cf1905523ef21f1c52f0a9a1e221efc3df09560f8a711c0e512c13116ad18f7e987f3e6c7738261213d304e61f8ba3188a1fdc6094e0b9f220f947ce4dfd8a7242d26fbc309063537c682682ab20192bce2e585c915e537beb4985f89bdb0b5c18182049bd742d41308efe9bd31784ad84de79ff61d82255c3e91db9070e0e681c304090a6e23084ab08b906660cc829a9bcb333c6ef4de18dea1b9c3404ddf839206fc1024ddb87b21fe26acc1171ab137664a290849ba708ec6e7c5d30ab1195632a86809b93065c6e44dcb8b06006a6e4c4d512d52fbe2458b8694ff276c2458a0e8b0b29fc2458bee879f16141e74dc7a99a2ef26e1cbb914ad329eab586090237046c08b8ca7053d12ae25584409b7b3df4a938ea49b730aac81045858b0216126d8d1552cb10f8e76883e3207936be467852f24012df65be8a609b3b1bc44d4969a8b0f044cae645838b0e160c47a45f38cfe3672242c5f30909369e6d3808e9b5b3b8c83d83e3212136ae2658b1e92bb0cc44ae4da7a63216aa5bec35b16f9368e37486df0d011d863b08b829a771c4469d45bb8a1e16ea6cfc27511ad367633e86f30035366e5a8848b14b122e61cd88b890070e644014d838422360a168c25b05a13626abc94c69a4715f469149ab83fa26aa46ac0af11a9234eabb88d282df14d40b744c58e12131269ac51d1ca118463088d348f671a743d943cb8c1236220cfc19f0795037619980dc8477364c11d415f82be56b26cac05d1db1364e14280289b1f16cc2d682850052149a3edc2270fb536164639550926b0d0c49a4d838b9657ba114c2292c89360613093689afb42f42ac48c587b223126bdd15f212935e678882a91f6935c622e846109aa11026b5c4d1081d359e61d84cd160d358625c8443096d0f7e83e8ee507be411a549d5bf21612a2e25c84430a1129ae54b8a8b14d65afc54948c7ab6a125424888c685630ac455a4d5982360812440c023033a37c2369ca870da62a8a21fc29d087e0a7a381c7031101355eafe90909aab18dc85e4d538b86120251dd51714762a3a6a8c2131521353e22c81191a812c4626484cb1621351e7369047073a42625dccbb9090e124c5574bb997722a7a6a2c5b30e26430c8429294929b25341904d43a2fe4ec269fc04327cd34ee8bf89b30d6a0c8269ac305053d34ce05780b5005534c65b684c916c134b618282b50d2513a619184e906350f361b983cc9a57087405c81009a4714fc1fa85c106ce1a5400a962c94c3348c243849314c1349e384833a9a4b53345b04d2394ba122c5b94d218bf217462e885d30035248649083229a3f19642ac4639a99218e268ed3970471346eaca8d1a88cb11945a84d1ba49642f268bc0d901b643b2689d4cd16bd34460df88a29a1f469c5af4d0b8a9a17fc48fc343123d342644f831a9a0b07a4205808f061d33f61fa941096fb297c2458b7c99f7145495e838a91fb174c47e481390262c7c2608c6a99ef58a4224968c99e707cc048816099d74f5c6974ce9abae06024ddc0b9043a4564aeb81e9020216544dd4ce783d2) (q (ReplayFast.packedGroup 6 0xa4e10f90f919d106de22a821f0302055c0aa9187089e15040db8293244a0b0c439429391ee06de0db8455043e461c0c0815502ae113c224863121ce0a4c18a92251a6603ec4c289cb12ca4c4c4884293836e18c42278455230e1124873864d043e06049b1924106be0d6c1a7828505260fc46248c8519362e4459d870f06990fc638583f11872320459481872d2250721f8d27916122dac1f8921a852734dc14991ff23e919360db845506b6113c2a0864d05d6087c8c3818102aa055c438890b244a21ce699852510e5242e8c381ff228621ce178863e90e3490410f91870f6a06040aa83cb05e23ab44a0464d836e1154920821f230e1ed40c0815507960d7c1ad844f089218c431d90e70c9919d69008d368c9b250410f8181230e19d20dbc2eb12160d6c22a9187089e198c2a0863f2286087c1af8525248a21c4224838d036e4d8c1a788730cc6490410f91870f6a06040aa83cb0c2e18fc8a1864c836f0bac3319241043e461c3da818102aa0f2c30b863f228606da485c4552482087c8c387b5030205541e5936306be0d6c1c6844f0892185c1a7863b21ce19340db848910e60c5491288d510e2479c492897b137a242c989895e90e7122443984890e0e198c4e0921b12fa20acaba8c32938349e4584497da3fe486c5b283f19042167405083f090e721cc9388b2290e7132c59741b7843e461c0c0936302d203b433a81b715f20a4c91291e7043252bc49c41b79e9a39ec7d18ebb036e01ba33acead299a0a4e0ab815505f6489443891e7052612f44be42fb85f6132c585464d8e0e198c10f9241230e1ed49b182850c9a19d463c848918822704648924510e22cc41a68b8690e302bc91246758cea21c443988270f8a4a745e38bf517be12f48db529d9d5a473c62184bd186d24de10c89369d8b09747625299811e3fea94ac2fd2a6a1102918c70109ed204627991a7103e20445b38b6d24622b62949d1a716b54576107915ca37353346984eab9eae0fac74c4ea99e320fac7474d53804610e46a941cb8186072c4544d1f8b6616b468f8b2a999b3f4c7af82af1e25161e2c38830969f4f84166955d0cc2235a5a3cea91d5528fe6668ce48a47148c2648a3e96833a9477582af1d2924de10b8936906346e441847f7969e2d345a08b530fee2d1a947d1a716914a360de8142a50f13742304b09961e122458452858c023dc2353cc1509c9197632e86a697e7122c5f94d939d0239241558e2a99133bdc76582ab1d4d2cfe97a8b3f1911311e7a190991f321d3480f4c0b8dc2302a5fcc2190e052f767a090931b263e5a51fc523097a311a357c6af17ba12f45fc442f947e10ba59fd2f509962cfa93bc3210ab21a62939d279177d28fe26484bd147d227613e889d0f2d47aeb4082f2961712f45854d938a5e33b2696c733001a01b2595c3311655003e1f0800e83331b7c6964027804e0662132cd9304c9463e32d91ea849f17748c740e181c2093a453c22f114d27060148285138125be4b78028932f00a41428996935f26bc01449cd86062732545c69915152cae3898b2a93ab08b44ea4d2d8dd634b260fcc1f266530461f38c1088371bd420d4cbf886e32fa8dfc3750fe1327e24a8a44966f327c59f84bf166d0dd61ba91bea4df53345a14ba1a30600cc5d04d5d8a9a357256acb59099a2b52936cf8f050d213600a884c97df2fbc190413f827e04dc0154c9f899a130464f526b8afe46f204cc52b01314996a668a5aa4c753345ad525588f60812925c4d3088145868b08286a487026c5a6523f813e27d2917c27b050d254e3f589532c5948b63cb8286a457250452c94c116912b2e25e8aca9acf53346b38b94a2731b8489c520b842e2822901c2172a99480626591f5897a2cda8f9d12d08b547be6ac829c88fb545423e51eb86ee11f25cbca79177e2e5c6c18bdea2c3458413e51e99e263c147a288c123bf3d047a4866d1e89476e10086f90f05475e1cf909083270dcc2ee841c8123064c0484aff86620b643794af995f212f42658afea38b37ec6fc82af1c19293e5278b170916292a8e1d09d0cda42628afd4e503ad41de83b8e809f0b0bcc87f93329f03457c7698f850a563e028e0c2d9060a0c828dfd19f084537c66f88f7ca3730cbc14e47f18056467c3f851b58aae4a7a447d091111e4112578cf2f05524042523ca471601256ea3b895a95d72c1c5268b271b062bc2523caeb15ea360c52351b388ae04542204aed9e563d141ce8e16838b3b6c57641bb838a06ea02dc05b01d5045608a846080bf017c01551ad9fae36347404dd99bb2253233ac7070ce91d4628b94450ea1383e01a803f1c1d46ae336861e9acf3b6c5e34b119622359a044c0892745468ea558678a34356848d08399073e39528d0d049073639ba527c493090e293a64bd0bf225a1162609d4cd192d29ae93c8c13092a29aa8cfc0e323e94656850904d073a39ca68bd5d7043e040468b8180a2df345429c823926ee1d9a64bcc371db62e7a5d2cc5118462c4c8cd8ba498171b8c2ac4c09a2de0602326cc091816193464b518f86f6330a8bec5cb025945c633688c0a2cb0cfc1a2904285671534159516382c20b728afced30a7214bc8304dd98dd637628a4d1492429404e37090128967065c25950138dd21bc44a649aba1820a840aa8180895f52fc4d581808833) (ReplayFast.packedGroup 6 0x393a4c2d52b0d0220c400f969a8faf1f5c3f686ce8c1711d42ab860b0cc125fe04c828514ca25f65c894c116d125eea5c856692db09847e843b7a80a0eda499c5431365249629a951b2801242e77188912211235656d8b77168a466c5af47a7891a0e223d1c43d26ae0e2a33cd5e11ef9183e36387168a6f46c433c4525a13239b48358e211f310ef6b3191a4861b14dc8b44303a0de39c47ce8e21213d0b1e7fe825d1f3d087e25c86eb24ed0766a668c2a8117022c186942b1db105668d38bc682af024c6f24099843e026409c81d9016a02bc922913f02aa055c9b181d51a821e8c2928d710586185c46a851b02b25a048c39241050a0bc418d8661077a1b0435b8321018e0ec4729896c85272c645b741d98f4e0266172809881bb467403740998526249409e81d9271e087c0be860f026a04ec19183190606026406e930d2c6902660ab83b10131060e7398e290556391204cc1d90526087c492817d027a4e3c09d89932002183c4d08319243e04d418183230d460b1c1ec81830526024c0ab816901da46847c0897d12f63e046f8841f1ce602644854925850a055c0ec8293124a0b0c8648f592a1124960ab81d921920c8a488d30d124101a60348441806a4f921dbc933124a53320ecc29301fa076414980830102008c00a815705d6248418c83cb225a0c0c22e41d9888204f419182931a7e0c6409d821f12220edc0d088e503b10d4697396a9089a46ba0ecc6a305e20f64091815702d20ec4af191a101da07641a88be292fb2ef45e98fb315ed0d461a8841f0f9a39c47148e39109205ba4b6c96d131e06e44ce497b988a107c6c94441843e4d8c1758319065e0c8c1498157043e06048c3844108560554b1a827f011e43841de851d24952596a668ad892231b9c19786ef21960c62439cb35162613046274293852605f4439956f05ca430409e832312220c620eccadb16f22dd438381d892bf13045ba4939855645ba439c87302ae0ec2148c291276121ce0ab82f12342345c4b689c3299921c64388ed71dfa0f9c77c487190e2417c1f490b290e30fb41f5905a888306040ac8d3513550ef68f68d4e872b0e541de41b789f6147c1cb880482af055c09c821f10e202d405781b7045e49120dbc15710e202bc05a8139036e087c9b18181248a0554116852503aa116c22089a505d60bc44399405124b2504244893890e708b430389cf1fe921c60ab87a782720a4a298c7651f5614c47d647658a5e14ac2948fae8bf7393c71782ab1d150e56438890b072a21ca1ded077077a1ed47d243bd8bf60aac724839720290c1e93c8bc682af055c183835b027a04d409d817d043e36d418c832f0606264c488430782ae11442258135027604f40db82851b6a0c6434b830312220c1c8f180fd23e251348d796230f0646344a080a505ca09fc6e38c3d0ec90c0e197822f060644ec1de430782ae112c228813d06324d746da8697065e05f40db891123c6228c8d79623060e463444888170f4e24a2488cd1703d208b4b1a490baa523a22439cf8b20f20aac80b487187260e7c2fd8e430556398a3dac2ab20551cc6a028dc68def49e461744fb9c7a13ec5c4460d8a7e507a2fdcf75073e0e4c713415785d6055a27dcc831c7910b65b58ae723fe2e0a149d2412be1055e149835f043e49040ab822d10e249121f8c23725a637f20abc2932482087c0c0831905ea0d7414282f12d024d8c1ad91870f6a0c8c5a786a3036e0d7c13f838d02ae0d3c0b480ed124208bc4d595c9225a17ec306957100e6116c25d892b2ae6104437b83f1085a25048ef84fb0e5f3e6c84f825d1ff113ee27d8f9f0c3b19b47cb44fb8a5e4dfc006810b224a39a2216c0ed0ad610b47cd84fb1e8910b60378731109e33342168f9d1f3e3e5c294866d0c3910b62a6806f0e5e1dcc39a88430e5a1f5411888cf157a477c216859d0b1e0abc1df908289f70abc85a825d201110ce7d3866d1f5d10b6112842d0cda140c7a8442da112402c7ed83431ab90fc610f924126c605a4076887307e2477c666856b00620144037872d0e5e43a43b9842d09f63e6a216c801044e1534a0b8f9d1f2a14a47b4842d086521ce232928e89f700cc11a84fb0a6a092480343f1850a2dac5c883f1234d15ae7398e29055e385a1b2ce891c360abc7164293843e49048c387b52d0215ac149850f0a260d948149245124221c604181008ad7087c92091870f6a06dc1b183230632137434b845b225a0c3c116856a8fdf0c8c18c84dd0d2e588a326c109222506de17881b6869b42647cc8ee5150a3fda0dbc2eb069a06dc22a8541043e18fc29292410fdd0d360db844f08aa0d3493e80b926cd0d36326834c8fdf040410f9367008a02c4922464d889e112422a918721cd0d36316863b0c6206dc227844908aa0d341b1864c8f4f1fbc248848910e519361a6821f02d249048c381810f6a0554150890b0c9a1e9c7568f4d1f4642a475d853526fd1e9e10f93632482270c2b5464d843e49048c387b526c621c432680a50f4e4914058916d04fe43b2485d1e3020121c6920821f050a25fc2b5c56b2489193610f93630c2e193443894cd0fdf242c3f784c11665242e6348487192521c6ad78b0e8c9b087c0c09363248219340dc8871020121ce58b84c118bd21c605890752986263a326d5971e9e157cafa434d8a82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b42058bc92bf102c605b80b101fe03f41ec8099250e1374ab4845b080204648d78303118e307c6c291d503461412181d3831f122a8a129d299081507060b9827f05da0b7c0e0830307b20a9c04c80ed04a63e041d891a106164ccc51d94e1161d0c2e18581311f824f1472b430b9efe3d84a598e2a84a70c7c1538253061612ec04c835b069b49e451d430b850a07a417d840b011e0a140f482fb01320d6c7fd863885f7584c29f89870e4e1a6a129ce8d01da0d8412984bb07fa110c2688fff2bae56ac84a83691dc60bec184c2611f2d0bee04c95a7050a03b4949834d0656120449391a70c82204456c8b6d16ce2da439b8687106d094e18f83d9050a094c18486a12c1e0bea0e0c2a70132024c05c830b07624684230840309a229c40e0849523420e82185c2a701fe0ffc05c831f07ee487c200834f016e02c407e809301320d6c22d830b118e4ccc31c85c311b20e24538849503810e26584892886170a1407f8717063e03f41d095ab06d2182c20d847711460c2c1c4898c883756ac1b482850e2e0bf41c4c5c507110e860768ffe8713424459b83a1136d0d36949834d24be203c40487c5103e0cd428c8b6c869b469c5b2430389be339a17dcffb01da4d041a6425383d20a144e787271a09070658e8c2d18d259fc638417384fe0bb416f82a702e612ec0e091a10762094c3668317062609d449582fb06065964305845c8607245c4628b3485f746841d882530d7a24ac36386cd097603fcac18d7327060becb2c9649135212b420d42fba3420ec414280ed121e23cc7ff87b9166a31fc163859d22cd094e7c08099050a03b42df871d08c62cc49eb8fa71c5e3eac2198aa8838305cc13f82ed05be0a9c17d86cd062e0c4c13a892b0d7a070436684bb0132094c1818ffb2796134c5358912860702643dc94d5085a0ebc26983711219094e07690951dc63e5c7ff8261071a1ee20e0c09901da03f402281c12ca2560c6b982530f06059c23c847b09720ebc3dc830307122af42ce8912871356ac7ff42fb85f60e22353cf9f2146098477545eb8bd60f947528e0322ae3aca284d4df2bf10e260f495d7050a16fc22189b9071208741888dc90a121b941af87df1ff625fc42989068a13272448b4389863e289c27242fb808a07544e386a684a701140e088a282e709fc17682df02e60e2417d83b1062e14241898317054e116c3058d9f03d2575c1c680ed04a642647368f9915e63f32129c6a301321fec7fd808f04a64f2c8f6856d12162af4489859d15d5242ea6f890a8ff702643b0899329aa0dc498087fa93273b8c1f690948a13026407e80ff2b060114284899285f7118417d8389062605cc13f82ed05be272422d860b1b3e245e7fd87b8871305cc17682df054e0e2448b8ad095e71d949e24ad199ce3a341c6809923d22b448488e6d02e2311a568cb112652530459f4917922e0ec248cc05d02cd245e07f80fd0132011499b88a30a4b01f4284c9171666116a231cfc31f064f1472d438985f6339c13f82ed05be0c7c14285bf0f723fec047921f03fe426c77282611f310bee0b9846101fe011487c93370a16228c03e8b2f071105ce13f82ed05be05cc1d7831704ea596418982a7050a2b4423089c905f63fec92781e927c214fc2de85210afa142423142fba70603b429291e3008a47c4181933723da31fc17d8abd0b3a2bca17dd4cd05f505ce13f82ed05be0ebc0b9489f8b3a312a2f5cfc71f22455c7324173913e339c18f82a701da14942f5817303fd227e1538b3b008a271c2f5c2850b7e0a9c0768525060617ac38e8919058e31fc24994cd04261aac44f8c4a96770a142df80ed1ca61c7418141b7850a06da585cd1324de3a8c54385cb074106de0db830695e702641428d3710e6157cb0044638132569c14287fb08c62af45758a6b013249e48614aeb8132569c5798099050a2bac8619257233613042e48bb088c732dc23195a915e7132c57995ef16151fee04c95a7085a1d84383890d0ff529261428a49060d2cce23b816696634f5c7854a49aaf206da44fc89f0abe295c5248b9c913f30e45248ba28d671c4404c828524de499475192630b96052c35981272c52259418a84e10d9e1a0ca668b5d16ca1c2c971443181320a14191831b113e12ec7b689a1092649bc6928ea30b9610c23dcc0990bd60bca218d0df0b3246e421843a18abe21543dc83a0965f11dc22d4b1996922d34402c13316b1022e16b808b040906de04c927914ea2e5410996b880a706dc40284fb00a6147a4e5cf031c3e3c8ca9880538a96014c03587651e491feea6684f70ff64342479c9cb11e52c3e40992789613124459b4ad1813218e45514abd81320a14b0095a914d5244e86192791a6e53045468ab1262629b2486c76114d6132c64f485381f6244c429890c8bd7026431c85ea936f0a144db4aa3a4de498c4bf8d130b962a1c2af88550c92468a543d4cd16d517ae04c876124de498c4bf8d130b9617ac2cc90df062e569cadd842c8bd717ac0968b6a92330264142891901320a1456849cf92d626c248bc9171ae5272e9eb8fab1f1a38bc029967a91e7417c4798f829387194ca2549c18b3a2ed24deca51166e125c40946c396921b0ca66421f89ca110c5458d6118161ba410f49aba4f22d824d0d27914b526766028aa302a62a1a4c7cdff1ada) (ReplayFast.packedGroup 6 0x564179829301620f640768019137608b4117843d20a257e200cc09902b20bcc029827f0526037c05883d901da21341918319261a16c435d85b90d8a253c0a1801912ba0a64b038cd72bf1037e14980b100a6026406f927b09be050417995d703d226ec207840b0a420094117844b07ae4b7c16e412d825a391a06fc09900a602c414982c12bae36d418c84dd254e1a5c0238d5b01bd0a4e058811b8172014c04c80fd05820d4a058c11b00a6026414281592bae07a413f82f3060616fc16680b1043a45ac2ca8101011254f418a88850f46335c06383ab1ca657ec14940c78a7e4f02058c11b06060564029827f0132213498682850b7e4f8417981e911d61b1449080b11ab61714023830b07be031c66b8d568617026413f95a70b1a02641428c13218657bcb00430382360c0c10e810101b207a4aeb859502b20264179805303a60c2c8d782dd045e04fa185d5d701320bcc10e810101b20c6c4b38307a92204fa181c0530236056404c83030976114422391a107623e146bd8e9e860702646da83190d2e575c06f8d5b201e011c4438de682b30b04029411b80a602640e782c112b1036e0288f5e816f3914810839d201902c618c91c1124102b636d80ac80a7014c05b81590162138c67340b182b24a2c08d8053016202dc18c815903d2026406d81c58d2e1b142d885b9038a08bc4d982f32b3e4ccc2468f52838b0c3c11689b3167a0bca06dd5d70132071418380db28090716148889882cf5674a7e8c430e0e0d1c624875f05ce1d54a8f8c02823702c405b827f00a6046c18c869702b207a4181411b82ce05641ec80b1016e09fc029811b0b1a1b3404c95a7050a03b4a02829b168251c4a23830b036225a4a6681c486173c6c5428f04860f5014a238ffa823709fc14294050ad60a6c08d9447073a0e5c7fd8b0b05ce1aca0b3c053016202dc18c869702b209fc0f4816706073d9436686c50b6216e41ad934f0756101c246808f0c2624820b3c0b1016e056413f816700a5094e57b8bbd2d3a2f4a0b3c0992b4e0a143618d670b1a13741294159816202dc13f805302b20e340b3811b9d1a02640768ccd0ad60a6c5a080510a9a590408d87350592210c17986630efa233c7cf41b782e23a6a0b3c1e901320a140b386c52c3e0ec41d7853f283e16f4aae89210afa2bfc4d4898505e5059eaeb8167071a1a8c746809901da0c6417a8697036e0c0c8f483071ff61a9c61f9447011e14ac1c885eb20450c1e91589c31b350c0e1c683a0836f2efc93994cd0976588c5d74159816e07a402981b72c3e16340ac827f01320a142b58b4106062e9446a80a114962c6c5778d8316090c0e14d839f1f2e3d04157909685373d1485082af1f3509d607695f8836f056405880b704fe014caeb809901da06dc10e8ce722d60c5408084db0dca0364a028ffb07a2036c28441b786321a5caeb8099050a5014a238ffb01b6499413a84bb036d09d64b28ea3024e56720dbc0992c4651c431c8761099625920acc0b1016e09fc02981e902b21634b0f8099050a06dc52384cb172d056605880b704fe014caeb815902cf0874673916b062a12ec26d86e51ff61fda0acd5d706321a5c13f8099050a1b0c0ac88992c4612ec93983070b3a06da0acc3190d2e0264ad382850d86359c7fd944701be12ec4e0815881bf46bcb11943c81b718e453082e7225a5a32029c0b704fe02c41918ce709be0c8c673805302ce0ec414285bf0636501421883011ff5014e06d86630646339caeb84e901be03640f6831b03d2059c02982751b46524467384bb03d2575c26a844306be0f44b4687df02420c0414285bf013203b42b585091ff62df44d0817117163d1a13ac95b08865a32029c2850b7e0c6c74680ed13960c0402983af0861059e25d8a491631036e19195d7063602641798967292226ec18d95d701320bcc4b3949109d2037c06d81ed050a16fc0b380490fbe0a5c4a787a3118a0eac72994051799059e142831b2bae0264179896729220c8c67384e901be036c0f6860f02ce1e8c487829706be1f7a0b3c09905e60a142df832319ce575c27480df01b2335c26a83d125d20ebcad594df1549046e666856b00a24c72062cfd11ce24f147ce40b7816e046c05780b501620754688816705ce118468881d5037e03f405c821d013209d4292835d018909d60ea91e3038346bca254173a75a0d9a08dc27f016e02c40e082e7038253140df80fd09d202bc05a80b9043a02640b98275045e356408d85c31232143c0624173845a43842e1850d018a01f40b942758636368ca4641c181fa13a405780b502cf0264179816102ca0b5c1db40c5875e43e205bc0b70162070417380fd01fe0314730811a818b0c6434b87111cc2512c32980c504ea4a1a062c3190132560c6b980c502ce011414d88a284eb1004af341c1816e02c404c827f01fa03fc18c82f30d2e37b421e81c10d9a1b149879325134a1bc417e845a83830264179843d06321a5c0e0827509ba46ba13ac2dd264a08b48b941c186320264062804523420ec49998730818b4cdc06280832c69068e8e1909082e733ec87040b7864602c615a82ed05be09fc0b981c1062e0c4c058928b013209d41ec928709ba0d8405b88c7183e18e412986c50d7616c44a641199a1e257c56d40b789ba0f6407680b7011e57e205bc31307b2)) (q (ReplayFast.packedGroup 6 0x73c0bf817d21e910ce219839b073a42ba219d061073e4162216d1151abe10fa20dd20d11f10966875825887d31c4c2fc43b7a4821e0a1dad4d9092a557a1d5cd53183907a602881e8874314d48174391a2be431c1514257a8b6095c0eb4389a1d60a1a1b6d297125d0dae01c93ab04390d465b88b5f140223845bb42cba7164a5c435408981320224147c3311bc20bca108c921134a1faa0c4c6ed063505ae896935d25e504f61a282ca823b43e493e40a982d629140548ae1051e12244b240a982d6291409e9681023a2b941088adb251605ac522815b235202a446e8add07122ba43898d450bf104f656c816b148a084456d811d15ca056c8d4867b25162b7409e8d8f02662ba209ec3b10896321c8c6411d86d62b9c1088adb02d6291433d809913e60e8437486f50cbe0e449b190c1023a2b7c1b6821115b60dac573839102d629149b196a908960ea208ec16b148a04ec09a813d02b602a446e8371031246fc0a284252d522eec223933b0fd604741a8948c87231c140b58a4502b602644f981ed15b249e447c87c30f821d143fe8391243a2b7a1c8c85702d6291404c89f328be4aa4b15836907da0e441d643a184222b6c0b58a4502b602644f9913325ce2b7c1b6c36928be1ffc3e288f915b10dae0b58462842305ac5228211051f0bc45734211892225920bdc3b523f5053e0328701051e053c0bd416b82d62ba44b28ad9092604cc56d928b15b9079641281e323f105ae4b2849509162b9c4c88ae0829f078c0ef81e502d502ae1b483ae815302ac56d814f15ce084457282850baa175c4f98adf15a602a45228065041e44ac3a0873f0eaa202c3fa925b2a4a49a456b8ae106d24ba2054c14f15ce02ac56d849104222b942eb8ad30baa2b7c14289f3029e2b9c0558adb0e0e4d346458823103e21b43fa9269072e2b6417280a88423053c57380ab15b61714378885510b61ff410889f3075629141b6836b0742517a108c14f15ce02ac56d855f0b8a02645228ad904221d5a1d0cae106d24b9a055c3a101560edc56f809913e6034410b842d083603da1e8d5ef0f861d143fe94cf01ed0ede37892cb08650e86573814f85e202ae52283a108f22b9c47f821315ca2b9c1f483b713e602ac57083d115ba1bc4569814f23a24ec49a087b3086a11f20a7c70b0b8a237c46d881f104a20ac3c8874310ae17c40a7937088f30e8457388dd11f910ce57084110baa11e4219847a88f311e423dc9f301320edc522447995ce2b94055846385e22912055c48b015510ce1d0836d95be178456980cf0baa2b942e286f1148a085cadd836d15b65af4965874315c22094218c489268d0db65228adf0bc22b4c06785d515ca171437882172b762b6c9658ae109124d1c6d28823103e20942ad880b0f221d0c43d80f900a200bc03682e50e5a2b5c38d836d24bd106e10b809301a2259424a8a450e0e1bac37185c50de223742448ae1231a4b9c33d843506d22b8c20b94850fea12f49a0885115ba0d6c903841b0b02581a216c0d10b8a1bc439f87430fea209420b934729b20da42448a4525ce2b8220dc5c5124616342db85ef15c90fa656d849312c90f462e286f10ad24ec457443b7850a2b941d5c2130b8a0e844b28ae709262b6ca95863115d24a2c2b48adc8157084c38585c511be236cb12868b103e209441587910fea1d0c42b85f10a52053c56985e115be322c978945f2552018c1f280771b0e1ce4055414f8a52084c19680cf10f645ecb5e80f900a215342ba802f00ea01942b3883921a61c6411492fd029e1da21d0d4c115b10e461ad8adc871304cc56c43538f3e10f21a3c09929a90cf62498a6886170a7414f802328550c1e97d8bee860700ec6608bfe85f708646a840d3a1a6034a149c293216d0ab6825903d07c2411a14cc3e72d610a4e149954320ad0a4e1f483e71de909d620e842303f6254a129c32105b21bea10ec039046907a601993ba838b28c404d8b1c82cf55043c14159855a527a08dc6391a1d04065108a25142e287c2618a0681bf0dec24140c780ca4992058c6210b3e227a029d5d1163901261af80488033014c058808900320b9c17680c704fe037c18a8bc90d8a163405c83d901320a144dd962901f609d448d917d2bd1037e029801905da022405882e7018e09fc36286bb0246026414281f92b4e0c6494596290f4e03640f480df038a356c86081131062011cabd8e5304a604048d38b0502ce2a3a080c0992b4e0a14a6b95f5133a0cd419e86d30f7d036604c8f5a818f0a142dd8323063652fc05c927b03a606f413f8d2b05f6101c06c9599011e2692058c0890032014c06381d301620404388927b1a56102c06c87d68203014c06381d3011202c400c82ed063609fc93d8d2b2642103c20580d90896011c453935d0fda3412063c08900320bb43f740b18236022600c805301620b9c1768099050a3d9caeb81e904fe4ae416686cd297e037c10e916b0b2a04042f1808911ae194c6ce8099018e0eac72983df1b85037e42689108163006402980b103a6070400c82ed00a602c410e80df020203640f495d70b2a368c18340df80a6073c058c01905ce0bb402980b101be07a404c83b103f20c8c18c87111e961a5cb1487a71ca654ac2c396591242231443940df81320bb44ac40b18032014c17684511b46588c19140198132) (q (ReplayFast.packedGroup 6 0x2c5a1a4cc4d06922dca1e9c3d31f3614b47be43d38a5e14ec82443738e2a37ba1a6d3732d790c4e12e8f1e85bb282c04d8af684df0abc83041678bba14540478166848b16fc16690c71b52030a10fc3e500ee50043f4857307ca09841b584c7124908462648daa83ef0decb39411b823a07dc08d83d90806137c10882a70bca087c9eb8f5f048a0b0c7694245a4663e6a10fc2a7063e0b0c16082b505ea3e04746821f046e3df210fc7710ee61e6c41d821f0aca4d642808fb5293a3c4210fd01120c20564797421183ee468208dc1f705da0bac14082850976468408d834d1d3e49e46168b9d0692286a0fbc5f5050214fc1fe8367002a004c227845108860bb416f828505d60a9c25d811d0b8234e41fa930d0af617dc0fb83870f0607d44d882b5034a0d347a08ebb17b907de29f83fd1a72113c22183f51bea12ec014841d0c5e2324330847f03e62a2c10f831103ee56ac93c826e83ef29ac348411d8d9a16dc16e85b304220d9c14085f5002e004c17e85ad050a00a41228313023a2cac68f865902ca0e1208ec5b70b660d9c00a930d0bea005c89785ad0e260a14014883103ee45fc1798169188e04743648319280a269457c411da25e04720fbc8d70dea07dc0f781d706e50c4e2fa83130bea16cc2d682850052350c2db85b306ce004c89782f30d760a1401491eb2482195c21143138b6e16cc1b380170b5a1c4c14280291656257432c8d23146d09162db82dd0b6608441b3801505024c342fa82fd225e3a342d687130d460a142f282a70c760bac16f82ed0d760ad418b8313048a0f4c1ef85691b9a4a14ad588d11de63bdc76585ff0df10f7e2d985ad0e2616dc14280292272253412791db1b1e1bb41ea43d38b6616dc9998569049e10dc6c7424580520f4c1228dad266625346e88db719c909163b08691048a3fd2108c6cd05ba0bf42d985ad0e2616dc14280290bea185433a86bb0d920c644ae832f0b2625348bf83df0a4e3dc4729821087bf18042b44211865e145c246821107be487c43942119b4e0844440816b2c59196628b8285005219649ab8593054519d62d985ad0e2616dc14280290bca1aec364895d234219d446b917f24fe0bca33acd4d1b3232849448a3f2d2a37145e693d91be5185618b82fd05ba468415385b7050a23444aa43738b260c6216ec3b1051f17d439b85ad0b6e16cc14280290c2a350c228844b08aa0d7c1c682fd0e260a041d7828f065e164c9ae86bf0cb2155c8da82f319aa0c540b482dd06e642747368ff71f9a3e6477290990a56096c0f4437395f219d439683730d2b32b47cf43738cda36e47cd42dda122224457c428f8b5a16cc14280291a862f24147813906310a3e2d985ad0e2616dc1428029051e0bcc80d8b2b0cb2257416e83730d2a584467947378582185639b8615050a0b7c2d680290b66350c31d82eb071a0bf42fa8cbf075e3a3430585932736235c6a68dcd29aa0a5460f809f19de334c67a85b919b51cde30a863b0e6d1be6295862510ce21843bd883b046e15949f6854d1eb918562d68285005216cc6a186150e2617d41d78dd90bea1c4c35a86f911ae182c39bc6cd08b51be62d985ad0e2616dc1428029165619644ae88c90d2a1d4422d46158b6616b414280291a8611ee19891ea85fb16dc14290c70186138417e86f908f61b2494491e3138a54f430a8517128a245230ac2fd08f60a142db80c309c20c5c94489c50df2080438991e30f060cc486388310d921bbc37a84ef1b1e185421b873187160eba17ec5f505fa478c86482850b6e3fb217ec3b1050a16dc06184e10e2620bc4e2807f2a7a1cdc39c82fd0e6204e4364845a8e7316cc2d682850052404c46b4731808a1cc239bc2850b6e07240614731850a16dc061802912c623ea396c0a90996454a38dc1f503da075a376c699131a450a2dac5b51afa08ea373cbd514164a8c5e746e584564f7a24ec49d09922b2a0c5c7c90fa61f2c86987350315184e1cd85330a210c9669786e51bba024c30983251afe0aac3098d99226a4f5a309c6e7071a1bb4198835b0e36030c076809905e60a9c309471b83fa0cc40a0913f05e51b9e8f186ed0dca37340fe86ef0df21b9c37a844b08a2120499982eb02722232376c6e51bc111ee14286d3271e0a14153847b1b3244d467546e5866242fc162939303ee073c49046e18cc6233a369cc9d27e51b1e0c792c88d7b4c44977469b832a0c4434d46b3842a0cd43e1874501ee03443598133097e31ca359cc75097a323a34dcca7061d1a4651d953309261906a618ab48c1f4954190411182224a32044c3b106b6022416082a7071a183c310c0ed0c2735346978dd7191a32f2307c3b106b60c5c6b986cd050a0b341af9337097247b46cf89150bdf116c23a83ae8bd7042c9db45e3968e3a9a2ddc03904b64f422dcc2ab22e112e62be84b8840f081c1058a5a8b6314fc1ad941e8b2b00e46d745878a4e43ac07045818dc20b64418456b8a7e46822b4c457225e116a1fac57d07ea44bc1b385c1002a594c22d45258af61a42290ca31091228aa094c00d00c204a228cc023002a092c3cb450f87364f5a261c0311159123e29e960f2ac223d4247410d8552043225cc53f07ea16f2256c1cf09070364a5a447b880236fa23cce7908061b3495c44638d9a0ff42df44478aea15cc7f8443f946a) (ReplayFast.packedGroup 6 0x22419042058112081232cc1871f6518861cf950a8b4b4c0421a93e88b27022414280292236139c842434d81a20d322c0ca670abe2992274cb7701362c6a247c20f241d0f4610a85c901a20f4447c40e381c604fa240c6e912a101a60b8806888f72ce473f40adab76157c056446d81364aa220ec28908790ace29782b287b708241058a9101322872158c2b114f10ed632993008667157c1da43318112123a14cc29921020f6c84d432f87ee592a192c25d27990a9612e85a483fb164c5d94019811200620f7c39d213d02261528333011211540fe81ef0dea11242408dcd03024ccc1768631270d0bf6019839f1b5d0a966ee8dd7197a34bc0198d4d00a2153415283311b9a37841cf866d08da159c153884105e61ccc89142a58a5e4eca063c0c71a25014e406805284030abc2c040899a5e0e340448201054e18843694201811207f410086d309d20cc4369809905e61bd49d84089883a0c941998401054a4fcc2df80890c6218ec23d42a5883a0ccc4e28401064a3534113832f0662179414282fd1166591c8638df500e606941529387054e196468c8dc11b1600f408483430e9201446624659883a0c941c68d4d0a5e4d64421877b2786207220ecce522b210749f94533823a0f7a20ec5e522b20e346a686d31bae4e442a68d651a5e14bc9e3852f04b608721b6c53304be0db42d243338d1a19a433a8d99195232941998659198d0cce0fe81ef066610749ba8caf1996096c681871e8d1b19a4049867503fa07bc1998dc5058232a4658868d198e10749c39375195e1a8c665825b12711a3633a8ca90cd2366489a85528a5b14b496146758cd234a46a680511b3200d41988dd7073a1a3407680990cea01ac33187350fa60bcc15382c10586449467c874b1a791a366cc8d291bae4fcc6a6839d0a9a00d42f285db1156159404f88430ef65254697467580a200d4296854d073a25ea334cce5064a333a32cc2610caf14ec02082350ef21f4444145e980a218bc33685e88c5f0e7c2aa461580a20e7c33696410bd346743be45dd87ca44420f3c1850d6249445eb887f0f6e01340f345a78a5617a4334884b0b4d176e1ce969482333d1c88c8f048063046478280311c5116de31c865314c1152e2a583930acd161e1ff94bc8ac33b9c2b083ed089e42622b0cee707da42842b08f4508a242622b0ce6f0ac20fb484c844321191586849810b02e21a347cd43dda0fe0f741f28f9b0a6a15842c38ed708a2110c2278ef31d323bb477f851b0a05161e83f83dd2092424c2b0844f214201147cd853507b211442218f45211a146c4148c7f010644722c0c03d0a064dfc69687788ac341fc1f090988a371ddc4278779007a0abc2fe88071ac514166e288e689e71a3c3634025804a161a241c3450dc9087e29a821e887f0c9421f4259845a09621bac0171aa50086010837488ff1bc42c040df8cb6037a0ccc6ef033103862ed80e0889b0c9424144378432569c04c9202884b1a7c4e641bb8a5223a2021c04303750dd60098374884714ac8d54359864a43d2132c3e706b101a629995d300d1066e0cb84d5132e1e3c94183c304ca31bc37486df0dd61bbc259819b0e0241042138435084628bc6308425042e0da421b821b256e2a9a21bcc61084e265c90b82050a0a438c0598aa70ac24a84226868118d9108e0f69217233d07960f2932685bb0b745a5441d8afe4e4488343f5890211fc2ab838687bf14fc67e437f9c0638e412d8e2886e733747724193858e428a08cc033007a385a016c5dd0f0607ec0f6841d06f6155c1bf89a90326476c2108181005a0464143871506e6098c34086b50b1a1a0c30b82ed05ce06441ef846917f2035a1efc61110b10d260b881e883232f4453b848b1b8d046608c85dd083a0dfc1bd878303da00b40fd818101c607d42ab89a923b6108428d85150a160bb41ef8349048649b438a83730d021ad42e0819106450d261fa837323120d221faca95090e124c5608a6f261627a21efc5dd083a0dec3c1819306fe46844d4851523c646f41b9926c869338e41cf8ff882cf0e7c73241198bba10741bf837b0326468401689a908423e5c7358f4102ce3b8c8f1811882cf3f2c028907b0686424c2978033044a10842a2851700ee059c11a877121a61c6497e810302120b2480e82b50541059e12d81671fe904661b98286805b177420e837b032600b48d0842113521e0c0f681fb03024ccc0b38e6b1f2e3fd40638f8904b6478c77140c7818e436a016c421032617744d4841d06d20dec3c181ed03f60604999834907be00b425d80bd042e469c27992b5023100b60c9802d017b1c1c3878c2c805b17743c181ed03f606042858421032626a420e836906fe0dec999834907be038c0fa851b005a075c0b3926d042e02f41fa891d017600ac21182f3133a26e4213846f101e20243e2881f067613cc1328e4688474d5c16f8b0c823330b4a918a8e817b0f6487c888e805b177421089a9050e17743c181ed03f606042108193135210741bd933301c607d42a281670846247460a8813005a0464853402d805a02f474644238186234477143f59846314c54f8879067504662f283d9123a22bc60a89b110260464b06905323c632da1efca3113c6548c383880f0f8a0cec50d434998c62e9c5158349184e3cf48d38c61123a31943c484cd04ca)))) (q (q (ReplayFast.packedGroup 6 0x39c2302ca550efe1e5a2e9c8051691164e0fa90d68a9740e464a44d78a6a09841b542a3a6fe1de400684d6831b507c08e942082bb0c04a2d8083142a147412882a329ca1cdc00b815d0d3e06321b7c36f21de152a2c5c7290ea5155e6fa92fe807700ec01a80411bf50f368a183b1075e0d741e643db94be166c1fa83db152213345cd86d924ad14262e5827f14d9131e08e84b59a36120608e83e887eb2c1c24083f5207e2c8a1fac48107ea2c4ca618b0687eb120458383f529822932240cb07299a2ca417882ed149a122c591865327620c8a212d17f0ce91066244962487f3166c5cd43f587ea0bc459443f5960e1c24331809913f6085419c87c30ffa0ebc1b4837107ea2c84a2f8b2687eb2ca4384809913f6085419c87c30ffa0da41b88b2124d21caa100c52b04010f5e336803d055e140c94087770a02213c9d243d5831637dc35a43cf8e124daa1c0c38107360e647434381a0be0e7c72d4269828209a21bac55707020dd401543c994a2125c59b43898a6a140c3558d74868f114422a86ce85b33324243849118f50ab635583a085430ad43cf429980664e7a12cc28500520c6c240948e825700f409542539ce61aac738422f90621d44334412b8a061de43a7877110020abc3d290fd098e440a08bc299055903ae4a0848915f902ce304822f0d921b0436582bd29ca03ac31b8631016603b404c82f305b20b5c945818b0d3e455408b83b10892439c87f83cf0a123fec1a340b3857a18dc36586c10d92182411780b3192e544c3a8913d217a0a1a075c6cb0d921adc65180ea822f1824180812b00460962075c2bd01d61b2c3648c970166026417940eb81d60b640c540eb8c6e03ac304822f217a0e22075c5c501d61b2c04c93330c120af4a7286c90c2e0b5c34f8117062a0afc4b54117a88e3b04689897f0cee2a1a075c2bd21fe182436086b725d2123432f818b045e1b243cf816529ca1b2c31b8435227a11242c991550d72007414380990d3e10644438691221902ce15e80b301d61b0435b825281d71b2c1e485410c120af405982a3002e08bc8aa9455004651fc075829f222a43fc00f95b1075d03ae205836681671504304822f0e620a840c58609057a539436580b3023e439c14b8117003e008c00b83010a820f24075822f0c620f5c1b383d5126244e41b8842487ab198428a83d51ff61cb484d907d1dca0f944d543d7845e102c7b283f5236a198428a860507ad0fd689c83c507e90a863048541045e0e22059c609057a0a842a083c90d961b0411783f9081612d485e80b2896b18242a0822f0712182415e82a107f20c041b1922c87f30fe415e83010a821824a7286cb0d821adc11785d3050e19747c780fb0a4e162c22484b48ba715043a443f9845e18242a086b70d820fe414390bd0ea10fe632e802487930af436086b701d6182452a82a107f20a1c32e83c90a820094ac843c98fae182415e80eb14aa0a841fc8301050e1b0435b865d01861b2c1178637210a44f4012818b0b164b3432f83c91a810fe63eb86c1045e321c0c583f90ba642123ebc609057a03ac52a82a281d7182418b831505460a7c00f80230d821adc16c8253060e03ac3eb86370f211f5e304822f1aa903ae13d80eb245d094613b825081d7175407547498c1208bc398d0bd07d1193e86796248c5702641434629850a00a485e4605acb21f5a07dc26b01f643aa2dac2792af9100e0fa86cb03ad062e36086b70641055e028854d031502ce14280290bf21d241ef40438f6644e2016c60504c5004e20180130e2a19f4346853d050a00a431490bd0ddd004e1428029080614f438a862b217a18d42f9867d0d1a17041fd864f07620a042da889b017602cc021802d11a6055c00980ea8c9f14f420086310b81100e38a82850052100c20091e311662054b1484ef11fa592439844038bea1c54142864f1012100c173850508c1202686382ed05ce20c2327cda30c9d004e009828500520c6ca6981c900fa26d2327c281261e098c32786511b1e0bb4a474807813e02a23ffc1b128660abc44a45338a6612e228dc5390a351fee1428b688fdb36245aa8bdf0b3e2ff23f5c6ab0ecd1fa61ee909e8fbf583488d47d7a6320a1a3dcc013003a49121c2c07d070905e6032820f104620943aa874302f2078c24747a78b3647923d1c535244e08d23c8c029050e43ac6d043f1903a0fc23c7cf511d2e09847834789a1aa1b3a307c5df04f90226044860e895b0224256430781120c1a06cc08901b109d6044827484a70224129476981121e9a045c08901151d860448dec8ebf02246e54757811247ba3a8c0892381072e04481ca8e97022494a47498112258a021c08900851d0604488a8890b0224242473981123dc239bc0891db11c7e0448ec2838702240e146fb811226b22c1c0890b051be60448dde879f02241e746f58112235a2f9c0890be51bce044894c8ddf022469d46ed81122362372c0891a211b7e044892a8da702244b9445f8112117a363c08913151afe04488b68d73022448746b5811223d2222c08908891ac604488c88d3f022445142e181120b8203ec08900f91236044848c84c70224131469381121bea346c0890de519d604486b8821f0224087466981121a4a300c0890c0116be04485ae870702241c14577811215da275c08909d5139e04484e68643) (ReplayFast.packedGroup 6 0x5f41ac45eda7b650d22edc6310fbd142688f85088bb31c540098d21284d15de21e82f28a13381c4e88e8489af15343d844c7813200a43dc44b1832e2012257d11704f91276084902088fb46ec7e5447996da27fc5ae8d3112ad07f638981fc81e7304428380f288cf0f9426b440383da100a1b6c3eb06d90a9629a82a486f3058c1bc443b806a176a00ac0151095094631887fe810f021c128441d816631f214cc0410531008600f802084270a14109441791361fba1edc65513090f36300874a875715dc25742cb84be0b2a116c22d0ebd0ea63ca8a30805b180c01643918f061bac91c4377a486283217fc685100e02844fe42e385c62fac0f084b110410bee04d91fb059b4784954427389ba43320fbc7012b9500960fb8ab3004a2adc1ed837704e6090c548832703ee2acc0128ab70dfe12ec24e82cd082217242d592390966487c3418435151a2abc8e794cd0f861eec3fe87af10660bfc23381e1082d0b360128ab703ee2acc1668aad1522009455b91cf0f82215c3de8863093a065c25d82fb03ee2acc37f88cb2bde53342f686d90d5a185c3368ab50f320f345dc427385f62a440fb8ab3072209cc28495ee84e707dc4f2839115222acc0128ab7239e23841398aad1f1e29b21c8c1f7156600941668ab683730834266859b0f4e1b64799402585f606e454f8025152207dc55980ad21ca2ad44e18bb883730e4452f81f7152206e44f2841d21e20fd404d94cd101e588499741b9872200940fb8ab315221c341d583f524321f0c413843b265e06e442995390b1a1e4c55841b983720ea221dd4cd152106e696d843b2ab9009631d863105e62a4430b8ab503722abc32f816505f607dc55980ad153e473c3e187fd25d244cc1b490c5004a53321d4d2db2c420dc4378944d0bb211f422183a8883b2a440fb89e515660e4455a870506763cf43dd932f0f5e48245588317062a29e454692ef226e107454443ab80322a4430b81f715660e4455a870511960c9c10c91cf03721f0c3e28aaf104e1ff4a66862d0c6e482455883ab155a17244a391770cce09fc36e8a6d093e4a421d5c3711b610e461d5894b194612ec1bbd27915210d7625d8788856322141c841f79522533454891cf0f86209c0fb870f050a279410a8479265e131c27a88cb097612749638435231e4d741bb82b106ba18f422b44c79522232c93c84bb098d11e646588fd0e2a07dc2fc83ab831a0ec20fbca91050a279446583ab239e533493c87c3177212ec3fe964d0ca618cc9d883772652127421a932b096607dc1b483b308262ab21d5ca9f0c822a421bbc49d0d324ca2012c8cb265e0ec4974954f0cbe0d741af8377004a0eaa166c59b14bd0a3e16f860c831b0634166828f026e0a1429f85c1284214cc1af85e512de17dc2fa85ef0976163423c873109ca19dc0e68c09126d1cc626a8c148cef49e461a929b187517be2bd85ef05ce0bb435a871f291d17be1d7868d0bde155c22d867705ca182a33bc57b05e6183657f948e8bdf37d416f860b0d9e116a2b4c7311e69063629f818d0a7e0d9c00b8b25059a098c08e8815058634e46fa85ef05da0b7c08d86610ad211d417686912b56295a2f7c2eb05ca3382166c53f0b1a183442880290b7e0b349f0955d0b7a216c2f7912f21f21b143c8828724da07d485d92410b26214c34f867705da1a44ad545ef8c1a21442df853f0bde216c36285bd2aba0b34014879105820a1c0fa91970d3d17be42d853f2aba16fc36486f50bde183442893e10a7e557442a485b8d9a16fa42ad161075d214e5598aad137e2a42428d2b90d920062426c0832b21212e01180830f2d20de29c853521451fee0fd913f2665199633290f28ca319446e7462982fa05fc102403b80763454712802f1d4102368cf802b011a1e0a254c78906450fee2a086090c5108be153822f28090cce04283fb200227141998285023a00a469c84a886670fec2be85bd0a264f844e29001010a12a2046c08d0409084e2eb85d52a6902e6380881d0426124c3fd90e521b602e45b085991db609fc5a140b98926084ca90881f0fea0ccc54390e529f602a438082a70d4620dc5b384bf0172472c1738b5a817302e4153812309be342241bc4d923a6048c18d94632442487c0f192cf16c51feea66883086671c04249861b066620743fd483196d20a144ff47fba9861fec86d481d892605e4a8646998d3241ca2d8c5b107611e566388b1d24ce31b2100c171073e08022f4c39f0bd119ae1cf877c8ae301dc968456fa0ca199433585710ade43ca3b5c1572cb50136026804f239109c63b5879504e1204609c8db4826f0ec41ad8db51022050409b8029076214fc2df8d390a4a5084131881588fe523a408c28500320b141984807813a201a342c3f5247e02a2321d46d1691186632186850c321bf44199338837b06f40e38204901f2a4455989e52cfa2ab2406c0411c1d202601f803d299520160ad8bfa8fff1c447a547d7890e2b123a9cacd18da01945204737a792140a0b0c1b107e902be05781610df119a63b08736860b0c8418286688e930064061474193065012398c3971e891b9637281c90e8108ce028893480f3013403c82328e5b12648a2472b84ba3962384c2610ffd1b3e16191808d3f1b244908aff0e3d19de06188d11c063b8c0b88e94865f011419746758066)) (q (ReplayFast.packedGroup 6 0x166212828704d600240258539006608dc3b8877921a61f4402c8fcf00a250dc11e823f20da0b2428085510a9e02dc7a2812f2132118c366844d028f4f4c2df412f9f9e01446ea8539006608dc3bb884f0ef21ccc09586250c46423435186fd0d4a198c3058717295a1bec2b58554816f1094143826b0012012c29c8033046e1dc486980591f9e014411f8545047a0b243bc87d100520b040be8dbb1dce4264168965b1ff241242bf88e304f249ac29f84450c520bca02cc009084a0a1c135804b0a7200cc11b87790fa21dc440090d3230602dc7db805908fa3c4c6dd8fcd025e05f4226963b1d6504be7e684b908963f1c39e8fc880b301642bf8425050e09ac004804b0a7200cc11b877121a6460c05b8fb70bfe352c3bb884f0ef21d3c3cd858d05d60b0449b8f1302b2042417a945b233235bc7598fc700e604bc312862319da0d0c0a386fd0362079a02cc009084a0a1c135804b0a7200cc11b877121a6460c05b8fb71f62016417582c11e2646ec063825b1d66478c2d64059884a0a1c135918300b102de0048425050e09ac0258539006608dc3b890d323060ad42da8059a4da3ec402c825b0d860bc42fc4059a306163475986e723c60e74226404b9fa63e7c8508ba11ce50026212828704d60a9c05b85b5001209147cf40098096109414382a7016e16d413580590332002475f8ff91f6218547fa4199a3c610fc14d8199055e3caca518f1283333d7ca518f7c801301640258425050e0a9c05b85b524da16340048f5f1f363a9430a8f96801300244ca90da80130a1c135819904b63acc0048ee683330ddc1a889ff14060e7c4a340598096109414382a7016e16d4936858d1c520abc70b817d1b760dfc736837721b627fc50184ed2c29012e2128287054e02dc2da926d04d60f4c12282af036a38cc70b8e3902fa044c701819905a2012c02c8e5f070e225c35c42459fa642847398ffd00a2460c16887811dd61f4412245b5860216dc6b7802308fd09168f18245209a0f646f141b587a602dc1538425050e163415781b51f9e3c4c0be81131d6611fc2db926d1f62096c1a8839f1f9506d61e980b7084a0a1c13580510b6a460c0da90d31072060a2dac2a704d60a6c0be81131dce11fc16885b71ff106d602883d30a720abc05b82a7084a0a1c135854d2306434c41c81b51a02361c83490451e82478c25c811308963b8c210847f05a24be42da8ff4836b1094143826b23061e0440d87d100a20f4c01982b3055e186c43e90451e82478c25c846308963b8c83d90911b5a422c04d81b48b6f09e42dac6f526f90f4e212828704d63e7c7af8f9b1c52460c86988391f2e060e336866a816f0a9c212828704d650140c1817d1b7616cc05b802f0972112c44885b507a63ddc7af8f991f221c847ca45b5805e40947e9909d21061c8484743d3855640847db8009873e19b400440b78b66060c153803b07a637c42da85d5055602dc2db45d59fa642847ef903a8b6f40847db901f02ae58ea2dac3d326be3e7c7af8f990ed63e6a115c22504563dda2d9ceeb11da3a922d6c42523420a9c143826b1f0200c429682370ee24f5c869844c8a5b3e5c7148f051f3e3e6c2f48f5e889b41247df91831ca905f60e7817d0899136e4e982f286631b241984481886a4cca212c0190d920064161833087df153429643ab82ae21a2117cb5f16f62d5c5ba422387de1082109c53f239907368498f972b560f8c7e5401d84260734318871100520bc417682e7050e088c4e1952b075646840c8801d039e431c117401d8c62270c0148223039a084c14383ab2342370c18a84e12c2e189c2c98461003a1afa1d5d1e30a7e13842c98fe6866738a473982af030652fc70b42758b6e031c73542138c622e64a2541cd80520ccc26d84e3097618c438882750baa17d42eb8317062a074c0ea81cd0b6a0b9c1098ffb280a1fda13ac2752c9d0cce01485db0bea18f213ac5b30b5a1092129c2531cd900b63408655043617d401683ab2d4209d4199893e8757192c32a86810d0a17d410d93630da6120469c402d8bea17dc016865504360bc417582e50c960eac89f9669280a520c05295ab1b8d1a1632591868d03195433bc0990052448232fd5a5175900b617882eb0d9200b497f4655823a1902325c11d1021190617583228af31b242e085790aaf0b0c3648cdf0aad0a8e29a817105464b4a31ec5b30b5a1bba109c2130d250d661ad835885c71334171420b8416130467f4633a802525484f462da98230ba2bec50d0a3a15f475e462787b2449a306c5c90e164bc2109c29d04261d5a2fccb491282530c5a544b180a2341c11e447188e2428a0c2c1850d124612238c7c704c23b12218d37728010dde5b48377170e10c42388a64886302645028377170e2da48e787c3104e10c41788b9086ef17e45328d0d16d202a493c83770bf229944d784cb09822e045c683610086551a1bbc3770bf2299425889af1a1a02a426584c117022e34aa387b329c2196c84244b18bf229945c983770976133425f80a909622e322fcc97d0bf22ddca6d8b688bf3194c9d88b9316d24a2c0998b8086ef49e45b442ff8d0a0bfc1bb45ef9f3a3a947b58f991f3e522c3c293fe89a32b343138a6686b31344a04430f8c961f6a111c6310e22138c3408223235d05fe022884d11860c3a0bec09902fe) (q (ReplayFast.packedGroup 6 0x17fc11c886f0eea21249ff904703a63df429a82390eee213c6cb82c1063a4114351842300b2187c2e587050cc9035603a8f7d00720bd42ba825d0a6a0abc414886f0eee213c06b81a5034e06b406a80e1201a4e643b340e1856a445206acf7d10521ddc427877110021dec3bc82af044a365c8b290430bfa21d408590fd1ac61dbc39295670d0e1bf432285cd029203548c240d79efa097417a82af105200e43bc874f2206410c06b91150c9a403206bcf7d2226042415a900c818f18bc82240c1800202de71482611ce1023654380ad1a250226084834a8103412c738850f1f3901fe7388e2904c20974a878e0280bf0114060405ba30e0264014805f20ea048202cc5351a3901564048f00805b38541548e40804f454408b402389ba2cd200bc4cb2d75004e38084c92609003636886d90be1000600085e50bee17d400b83b1001a12ec3668dbb2342046c475831b034a137c26a85571966004c01188bf1f02387c7908f231172200c7a440238c0e197a009c7512259003600b8001050217d42fb811d00b60bb417380590002008c08e805b05da0c6c0138013050a005c1d8802d126e46842fa85f70052163430b853d0aae16bc006867d0d6a26d420391310d060da41d98e4700aa1c0c19a837b14661f0c62e87fd0825016e0008023023a005c1d8802d0bea17dc02d82c30d8d016e9998461022a0b0426d82f3060a10f2013c001023a005c14085f50bee0bb4173802700b3115c6d1964d022a180467081f12365009e000811d05da0c6c0098285002e0ec40168937234217d42fb858d0cfa44c41ea8373045d008e011801380020a1421f8013002e17d42fb845f0d9e1182011c001050a005c1d8802d23420a046ab8a5721ba008a00bc001023a016400b853f00020a14014831f06460bb416f82b500b650845928d391bea098c4d880270cc207d40ce83791edd016e1ad805980020a1400b802d044214cc08e96470a7e0c7c6da832305860bb408d845b243e016400082810bea17dc14280290afe46244c086f30799016601189bd06e618e2011c07f1cd5005e00085f7004600b48f182810bea0a142f2811d0a66005c15382ed05be046c0a0831104d23a3438d8bc90c02597402c82632472182c02d8cc3047606346d6827514760dcc217809f0d65016e99981cc80b3000429982810046478c00b811b06222f240a0871b012217d42fb82690c020b7c9cd82ed054e00b40d2853f050a00a4374857b164a374c293836306ea4ccc5ee8f410212407200bc0010a66008c8f182850052005c02c965d01ce038c38d401780020474011853f0bea17dc142802907fa1ac469c942106ce149400b881480b30004299811d0bee008c01685f5050a17942c6805b05e60b2402c8f85167a1d4488a40599f2e39ac8498fcb0a5e0c6c64c921f00b1016e000811d0bee14fc2fa828500520b9c02d83690ca217cc38f89b31b4615fca47405b800217dc01191e3010214fc02d408199ee593422a948080b700042fb802d0502016c1738001023a17dc01682810bea0a14014858d0636065404089b522fe19f42bf871f23ed0206142893707062dfc34189810c2e015403fc999018d0156234870300aa035a02dce5f1cd60e0c530898106fd016649b94cd10ee019454e929b152d008e000811d071a069429f80010bea17dc14280290bca0f7c09b805907fa084c69c8df50d620634a1085250ada01fc011857d2cba0dc495983b703da07ec2218579051e19841af866305da0234081805b01023e7c84b829b06661a5417e8fd281033a341c6852d01020a6c1998225055e14e479f8f3b1e260d142fe857080b702045ee85d3013e29fa011c3af00b201fc00083fd1a7214fc14280290a4a50840c685f70bea1ac409b82810bca16346ca84bb071a113c26a84430046016c0e140819d1a2d04040852c80473a340d28023102a0a9c188852d011202060408ee711823aca044d2790202027c23c4081816e178c040866d0a723a64a9f8eec81033ae41f18efe80ff00042fb853f0bea0ff43588285105e01140e583af2c92365202cc0010a7e17d42fb828500520164417840109de01fc04096491a720ebc292838b0392022202cc001026e0f7c29f85f50bee0a1401494810e36597402c835b1a7237d449e85c10a4a15e4147868d075e038439c82ed07b60962070d64d08ea09a417940b79de63a9c1f18eb480b30bac0c440558f161f5a006c001050a00a42f992fe800300041d884250a7e00a402c941f0b7a118c14380e112c222cc2c9842500020ec429f8059283e16f4143896103ea0154af686c508c6003434f4059a516000202bc0510565015600680010762109429f85bf0e4e558409b83fd08020a1c13e871b0645003600083b111de0004212863b0d8a1aec16083b108c614fc14383af001a24b4ab48fe6801b000421282870c760b041d884630b6255a41af845b2bda10e43cb40099f96424c8c18e6a8003000419882c300030f4c212828704d60024025853900b238cc73780011c2e0b040be8dbb1c0639b401c82370ee21de486987d510021f44819965b001a395425c844b1cca2afc7344001884a01647378cbb1c660a1c1358009009614e428187710ef2434c3a787d12066003402b8055016e39b40008ced041a06c40d48e030b16478c6a48e54816f118c36681471ca9) (ReplayFast.packedGroup 6 0x30fc05b8261011e3f448a7843a83cf00042a9909f207639c205fc52f017d035606a882c839b25b47af403b8612425201ace031dc600d40288eb2806b07341cd8ea50a760d3c01d8035088201b20eec49726f500d675280351dd607747714035839a0d3ca968e0305863b9c0008ee91d4a14ec01d80350cc605a4759815705e615346f182c90f62167464c40359dc6079c7758e0302e23a540e68ee707320d3c70180350002114c759888707dd079e75281dd8002073430b8e030a1e10a41538b410b66021c7fd41cd9dc6073477581dd0cda3b9a0eec0011dd2003c74a81cd1dd63a942818b411dc61ddc427851b1dc23b4427e86ab08863b920e6cea5001e3a540e68ea500023b9c0078e951dc60aa476481dd073e380a0eecea51da215040078e952172107433181dd1b5e3aca0eec0b303963fea0e6c1dd039a3b420eece0303ba05c477141dda6fe14bc77341cd8216112477041cb86020af418d419f928202b4a73418d839613640cb818d17f641cc21a81eb0dd2067c90b88d3265506360e680011ad60d3c0c6800f23a5063626c95c1266600046b583612ab64c7c014852702921c6c22d818d050e183c176852d0f3e3ce40c841cd89b207342248001081d073626c95c1266618c431a935d0635072e26c83c309660e44203844b0e3506d60cb83b525b207ac90b41ad865a09c20d3d5ab0c42397c1c98e6e833b0e3c00785691c2d0666509897906ed06362f2964f284e265c2e841899ca23d120b7c08f1ff105261a7800e828f0e740054143873e110c84584c3089e425a0a0cea51f3a0fb47cc413783de39c2097c0e3073a30fa095c639011902e601280b9170904861258306823b0b0c00c411b804a049c1fa4103992a152c74e40e3816e380a06cc1ff06b6204a007c00b001e03647e784551fa619b47af80011fa2112c7e485fd018e3acca008777109e35a42288fcc81b30b04081800108960364336811b1f2a3e742fe811d0efa20fc4278d6901c5047608d8103073e38a208dc10301b2000408d80c71ff6021c0458033073e060c2dc884320461deca008ec88117030470140878226403c18081c7010e022c14e411b82060364336800105fa112c0638e031cd239c4a0085fd0eee213c2288d691cd90366000810308aa011c7cf80d9022b035c73940d98d4e064c0e780d90efd040e00084550206031c61f4103a13e37548508f9b0896423406385fd1dce50043bb8775109e21242b08451213235a42b78888817f14a47ce400f8016003c22a9096801f002c05f822b0896000430b90931f9640747cb9095112214ac2a6845121160d142ff90910d56003c3b387a520f6217c01c8801105a3b8ca0a856d07ee1cb205fc2c108960004023811321263f2c7cb908b212a14ac113854d020602fc2288143279e42440d28ee3206a1aac007803920f60b2ca148ff4817f1534113852b00024254225908b02d2026409c8e6b00661144848800f20f602fc771903504c207a42af88928207112c84585fd1f2e044c30b81030582112c84585fd0002425422893cf21223b8c2188d688207000409c900f018e114484b9091212a3b8c8278ff482032fcc54140e388a23e62070cff91ffa19b47fa4059ac9e0feca13400b8002412c7be80e11da200ec13094010ee21f54005903d0812451c2b9821f00ee119c1e087a3208e069424c86a309c9002e000904b1efa038476894010ee2434c0058fe300b2023a070c00b1fc63df407082a702ba4034154811481c300048258f7d1caa00cc07081031caa03840ea904d01c6040208ac0c71e55038e26e80e3064504060058fe3010641247be8d3f1e56080482240e180163f8c7be90491caa58243bb884f0002412c82380e1209a222c2ff900d056a0572070c00b1fc6020c7be90491caa58243b890d30202162400084051a7e3cac7be90491caa0384059900d0e9a05c482240e181c2000482580e30fd9040e2298f2b208a4684151410180163f8c02c90e081cf349c3df886d0989038e72a80e120923df415382c32c1200643b8828721a60162070c0012092002c7f18f7d0bca0a146438e5501c60bd4140808f01c23bc40fe90e12c9e0c0466c900d1e560aa4b0487710f36056482682c327b5038e2f2800b1fc646640ee80e18002412c81e85731efa3b448a38d8080b309ac226400b80160004825400b9caa0164768800b018f0b040be40599efa00cc02c825d0a6a50c2005ce551e5601642ba8f7d04ba4124a4a87710ef243a439982490016031a06ac5a30c32158a02cc0d500b23b4407082b702f9038679580e3209a035402c82f51efa097407380e12085039e7be88290eee213c3bc874f055e00f429a812b2206358c59682b51691038e06a82f51efa097429a82bf0c124124795803d05720a7c7df82c9046a1dc48698d8d1ca9035617a8f7d201a035479582a90212038c7be803d04ba14d411c87790e9e0b0c887831881c73df480680d51e5600f412e8535055208e43ba88490eee213c02c8ed105ea41342ff888b208e075418f86a302de0f643a440d580b23b440e782f505820c6202cc059209a0b0c8248f7d04ba035206bc54d073e1ec206ace551f7e15348d087b080b30bd47be825d01aa3cac02c900d056e4bac1648fbf1caa32d43b890d31b1a412202cc0d51e563df401c82f50aea097429a82ab05ee))))) (q (q (q (ReplayFast.packedGroup 6 0x3f3c0198051196a1dc43ba8849002241fc0478ff90aea0a9402c9279120220c45a18229042e033c5f093070026207c1b687b70e52003c0828f4480b30004002909f050a0fb41f38ee7065e002a01fc00500021794140909f1f3639bc01983a10ae615d40b7907e80230004002909f0bca0ecc3f49110800b0a04008803f03ce003c008803f000200147fd81ef00b2385c06c8f4080b300fc01a81ef00b20fb400080bf000a3fec00881e7043a002c0398e6d088639a42278e6b0a3639ca039c1ef007e00d400881e7000202fc0028ffb043a1dc4874805901c23644194948b00e61dcc41d87751092002c11285e501e60e7c7e590350a9a09b422180d5068a422a079c011007e00040028ffb025207ba070c011007e00040028ffb03de38e47fa80d9873e04a2039c03f006a07bc1f6801103ce000405f80051ff608743b9883b0016179427f85750b22159471c81431fed0166008803f006a000405f80051ff608743b9883b0eea21240f785e51b02442c27f8e390aca0e7c7fa403f807e0164005801128361de43e891a126f50106162817c807f0a1400081ef0022001401f80590082030c1ec825d0016179471c843b1f61010612e800b008202fc0ea892907ce1e741618fb11c7254bc0ab4059807e001400881ef000202fc1a7807304ba003c78d80d9034a0164a9f84491fe501661a78001001e07bc008825d1e3615041548fdd00b2107206cc001089e0a14197960d008a01ec01480c3096a00042278929190e0364224835b1f1217641e4918d267901ee01489032472514a039c34f007e113c142832f000a00440f78001017e17940078031046a1dd43b98849107601cc1ec9367071a4d647e383e11f9901ce88882a51fdd00fe01f8005002207bc2f2807b01e600c4039800b064a0382039c0f3006200043ef801103de02fcb0682850bca0114197810b04ba15d411a83a10ee21dcc12990e91076534c23593590aca13e425b83d90a8e017c03981a3048e148c8ad842e82173c6c7fe8ff71fde15cc1f0838881e7003c008804103de0a142f280e104ba1fe41ec8fec81c33ff47fb83e70d5606ea03dc03f000a00440f782850bca01ec0e883d907fe002ca4987cb0f9a20ec42482a501c213e203dc03f000a0044000828500f604640c98587116a002a03dc03f00220a142c394bd1bb6002a01fc005050a00fc1978587069e003c018801103de000405f85e500f603cc1639083213a39cc22383e108d503ce15785030eea212408586ab0e6e03cc283825d0b420f847f7410ba3ae39b2079c2af055a141c39b407b806200440f780010bca3d2408c8f3b1e8615cc156403f802201ec0f7952f0aea00fa03dd195055e031c576403f8022002c02081ef050a17948ca952f04ca1cac6a383d92979001601f80011de2593c64390e109ce14742868005058618fa002c03f270643840008c8709ce3bc4b2782850106336403d80f30a2a023c00881ef00624b4c3bc874f0fa2001402f800b15da46541ce914d220900161ec800500162bb48829194800b0e340008ef12c9e020c64382850052011442681a5032a0c0418881c922c60bcc0b49363000a1b4c0ce40f3807e00040419383190e4384778964f09ce15b4047828519b201ec00881ef000202fc14285e500624b4c1f187710ef21dcc7e38f131c6620043e8883b29621594005850100be0ffc1ec8fcd071243ec7e984491f9101ee15393db2a9100fe00881ef000202fc2f2803504c208743ba88490bba00fc04781291cc900fe04780110bca000405f81ef006a098410e8775109217740b3907a802338a40fa807b001e3c14005803f006a38a40178281000202fc2f280110282382c10f844310723e541a2810b011e3dac06d87b6802301ec0078f05007e00d4714802f050207bc00080bf0bca087c41c8843107a1f54424910b1ed6023c7af8f91044e01444558c9929da421c1a180770ae60efc00880f101de052c2e78107035901ee01f8e29006a00042f2952708763d7a01fc03f018e3c1201fce29050a03cc2c3800b007e0cfc0fe8093000202fc2f28f5f044e01444558c9929da4d64843843b029609ac8ae88410cf2023c083872500f63daa079c1fd01e6002c01f8001017e0d5c3e5883b0bca087a079cf9901e611247cc81ef050a0cbc7c883e10ae603cc0fe8001017e17947ca81ff0b421a8c1098839043f4d647af421389361f5440093a90e7a3dac0e58f7683ff21144238801107622f487d40f383fa07bc00080bf050a17947cf80f300160cbc0ff8f9081e73e7c091803f182203cc2ba82a7280a05747b541ff8d5615cc1f085a1108e20ec30e84f883fb38a40fac39f1f2d07be0008f9d000207f484a81f51ce200d401c852f0bca3f440f7800f1e8d07d600090951ce200041cf80330a5e17947e883e303de0a9c0fa41fd808214bc00085e5212a0e647e88cb926b107d60be8f4683df0e7c0b89086825300d42f294010ee620ec29a856509fe36043bc873303ce003c01c81f503de07f4668806d013a04a20fec5e526b207ee0b88fca83eb00d4a008773107614d42f28f4526b23c4a0f8c171212507be15782a903ce00d4a008773107614d400585e503d24d6427c8fd31f6e198c0f6c541083907a6000818921420fec2a0964f0839079e1a7803503d246840f341e9850200042f280351ff6) (ReplayFast.packedGroup 6 0x350a11dc029227108e600188d0846f000c466422f80524402115c00309dd08a600190da844f00a4242422180060a5210fc0292325084e00194a6841700a4922401b8052006a103c003218d07fe014917e83fb000cb0b41fb800627da0fac029227907c600192cc83df00a496c41e98052170a061c0030185079e001828683cb000c11041d9800627b20e8c003141107360018a0e8377000c4ed402b805200aa0d6c00313b1068e0018a18833b000c4ef419b8052149a0c9c00313cd063600189f082df000c50d4167800628ca0a1c00313c504de0018a008263000c516412f800628a2094c003147904760018a38821b000c518410b800627d207fc00313d103f600189dc81db000c4f740e38006290a06ec00313ad02de00189f8816b000c4f040af8006288a051c003143902660018a108103000c4f54029800600a203fc371265501be002801880d70794a6c4067a76e0d02020c0c903c64eba01fc9f9041628b201ccc710c5a2aaa00cc003145e30ac03380390126010414391cf0f861eec3a287af2552316407485e100320c5460b40198032319c347818f095d00e60018a2f18561c3c00c8c67007e019c001801d03b200e4a71927f154d019e00c8c6718de12fc93c8c2a8083000c5178c2b0e1e0064633803f9636535c0c38bf706ed00e6001801918ce00fc63786870e0212ec51782170072314403386d7094e31641d984211752033c0204067842e0784020c013013e0dda01cc4df163628bc01f803918dd00fe26e8c5109c22c6c00c8c6716ee028432c8c2a80330064615403985c60dda00cc01901da533493c84bb007200fc6378041163647fc62883c3284610d4630958509160bc45534041a4120074ac2403f8072006410b870f06721f0c4138beb02662c6c0cd8c508073006410b870f06721f0c3a28827299a31649548093007231bc5f581331636063462840398032085c38783390f861d1462c92a9012649e425d94cd01da00e493f9209003a4cca01cc019042e1c3c19c87c30e8a316427492a8803328bc001c0190072000c714803f0cc600040768f9b1ebe02fc7cb80510a9a0e7c4bd403f800602640768e2900323e6c7af8039007e037416480e2807f000c0fe4039800638a40178035008200c2001c11d003200fc7e78e6f00a2000c0be8f45007214d407680fd01fe01ac0f8806680d702040c4403f800600fc03f838d0146468201fc003007203fc07e817d006214d4076806b1e2600fc05782370ef21ccc0fd806e815f0aa47db80818c1219a4653406b80a2000c0be8031013203b401f80dd021601aa01fc00302fa02bc1c6839d0abe0e7c00593670a82228420e8859128100e60008e71213e3f4401c8001007e000c153817d1e8e0aa481182af2146427c738803301da037407e82c901fe329a01fc001212a000401f8f470102115400c40818002020201fc0011ce200cc84f852f046e1de439980ed212a05c41cf806e8007000401a8003016e30fc1308039006a000400180b7039a014461f852f04c200fc04c80ed016a0374b2082a702170b2439a82f310861b82001c0010216000c082ce71213e00e61cf90948007042c01a809901da14d401c8003034a081c1c680af013204ac44d801880730414085800b0002158400c827f0072113c1cf9034821704140078035007e0004076807f0c661de4399806b00de01447e581711e2504169e680350002195c09b40f3873e3e22071c11d05e503867c282f306a64cca062c02519e22d8203fc0e100020064714827f007201040188e171c6639bc297854101320b0c03f95011b5e1dc4331879b083a11241798e451cd20b24086407f80320b0c00080c500fd028e2a0809921f2112473582c311423e1201cc0351ce203b401c826128021dc43bc90e90e764774732808f1c7215d42dd919100ea0fb417a80a31cda06949d340e181c2038c00540e181c203cc03fc27f0132000400c82f300fe03042c1825481e703cc00540e181c2002c07180f3815e03cc2ce80011ce103ce15381311c51038600580e101c74f3471440e18002031613f801901160b9c07f80fd018a030206ed4a11b1902be142837704fe02bc000801901ba3e247cb90950b060984870803481bb0a141bb8019000209fc05780ed01ba160c8708035187e038c01f81cd017e0e7c45540dd850a0ddc00080af0cc603b47fd872f0182031c1cf811909f205c406e40c197b639c2057c11d00020a141bb827f0032030407f80fd01320bcc06280af083a10f4a7b8f88818b438477886ed27b60b6c0c540c1850a0ddc00c8001015e03b401a808b187e00fc0e682c3083a02fc455812f073e003c42c94e6816b03b406240af80020a141bb827f0a1a02bc04790e1006a30fc00c80c10a8207340059147087502be14283771ff603f428980990032047417994dd016a02ba06cc2152291035610b92ad225501ce7bd8ecd04c240c2027ce9904c23d5a01fc039005e38a2008c04f020a1c62002c0050002004401f909f0e5e3e6c77883e92c9e031c039800b01aa0a6c140875d011e0f7206ac083058617b2039c005007e0044000909f1f36031c7a2872f0a6a0a142f28587065e213484c87e920fe06942b98389214207a4224953f211901667ce8c21214500fe0088005000230fa008c2810002001484f8f9b0a6a37542f2803f1cde)) (q (ReplayFast.packedGroup 6 0x308c05180c5038a00045b080b11ce103160518c231872085c00280ad186d01060628c330146085c61b81c12a42209442b882310161d1c0128179173e067c2f081771846123c0e2804118762d8436d946c833f028c10b8c3101a2067a0bbc41105ce0e340628c330146085c61b81c12a42208c40587ad02f2300492f90d9269503160e08759004a028c10b819f0ca6078c0688c31018a59941b8956503e607ac0bb82ed0246005c1d6812708860fd400c81d6818b30dc05180011846071461d80c50b3642520e0c02502f22e7c0518217218657cc24986531846067c0688c3106e243dc995933b1f1d067eb41817b85ce30020bcc26b03cd053618b83f50136349204ec0010381005e00b809d1796053457a8005004200040bc835b03a22f1c5a482fb07665ad20bcc1d1029a2bd41048005178e00842e480d1177a05e45e584cd2b7245d41cb91c6813b053457a81d1000a07d45e34017829a2bd40e88bbf013a00840028bc701a21c2c00b414d800200145e3814d179605ec0cf8bbf0b32132484d419f83aa05345e581d1045629d41078021000a2f1c2e481fd040600a45e1848b033e54820fec14d179607441158a75041e00840028bc70b921e9c5a441d583aa25020bdc0210822001426f84d502f507560028bc7004217240a68bcb045629d4a6c819f904a215c321414d83a208ac53a820f004200040028bc709c205e438580d31282125430696af069a0ecc1f28093082a2efa069c94b194500865e080d3030e091c0ea8005178e1784074819f15ea08ac53a81fd1aee4c64010965f08422f0c1b483c7078a053424595211046202c2378427027e137c00d845a83fb067c57a8005040e2f2c18a81fc840f2efc0e88b49000a2f1c2649212833f00140cf931883ab00145e381d1177a07140ea822b040d07560e88bbd14ea00145e381c517961bfc40e4187800a079a069cbc11282061c53a849503a2000484a82f31cd60b247cb90931f96018c0698d8c830f084c4a0822b03aa12245e1837102b60514924818683ab0754109425792ee548436d853683ab08ac57a8005178e095c2e58b9503aa4c6212bc1d104562bd41048005178e1a2c12b928b177d095e0029537178d084e4a08bbd000a084a0c3c00515ea2f140c381d1177e132c04e9205178d05ee0e88bc5178e2efc5e0817b0fea207ca24422b845608be09c821b030208bc00c422b848e49fc2708bcb127e137c5e28bbf2536167c5a44179977a07440bc89410427091c0568bc6833f2f1c0d2819f177a07560d281d1169207549338bca83ab0da457a8247000207445a4809b03f62f041b88bc303aa250431887110f1212ec93041fb859a517a0eac4890c8e11cc0f1807a833f2bd41b48bc703a2091c00081fb02f225041d384912b76157c03286710db629d430b8b49013601ec0f1819f08e612ec2608bc3235e07520cfc247033d07ee0fd8af4840f2bd40e881f5179507ee5e58bc703a207d69338b4883ab551c5e241cf849a0a520e2c2ed02f300041c6801d082e07140bc82f1004a00641c6801d100e54b20e2c17905e2009400c8001071a007431887112896368c4e191af068e110c01a8835013a293a0dfc6310e221e220dac0c3100e00d20bcc00109260e3400e81fb02f2124ca668065000a0bb41738bc724a62eda0bcc2a70c621c440bc835d09e1067e2789279104a07443a1809b229638c203cc03300f105ce33e83d482cb1aa42d3412d87a216a208bc2af0e6d01a61cd8068814b045c1758005027259a4178838d014a04b208bc38d05d6086c09c867705e2461c89f9669034e01f43698155022e142c28b927f29a21d02096c94129ce067c38384a30676091a08bd1a1034e01140b940bd86263c2203dc64f2d790156061805480bf3b547bf805f20aa16547e0405f9daa32ac7bf4055850a00d201fc1c516f1009e406829900a9006606181cf0456001400c8027062a0c5c1d781fd007e18c405986b70d8212341c596690aed00fe00280c300020754013801903ce513400a805f0761009e00c83b1003200140f382070456030c0ea81cf0392011402f82130dca039400a86eb075e37a423b8165007e116a00cc00503ce030c0ea81cf0002009c022805f050e4d9c87c86e5002a142c22d96190b8a1baca2681a700f61c7400c812d2135009e00280c3039e069400095e300164684013871d1e8e39c445c9094804f00140f38207018606fc0ea81cf0392007418a831703fa009c05e8117036a59a42168576836b4ccc6a0846105ca55c40fa86610315045e18a801d0a16145428b85df0ab2196c12b87fb04d102f617083850a2e59a412c8576804f0014061800103aa0c540fe91a1003a02f400c81cf0062079c0498d1314ae167408b80270b5614544b090bb2bc61cbc0058f471ce219bc837403f85861a6c18d4003800600fa0bfc00302fd00a601481b48333000c0cc407b800601ea14fc0030751017e001805e803b000c00e429d80060b7214ac029126509ce0148272851f000c426428780060cba142c00305fd0a06001916084ff00a42c9427580061812138c0030ea509b60148374808700a4021426980061e42132c0030b0d098e001959084b7000c290425980060ac212ac0031b41071600181c484a7000c9364249800624da09fc029027d091e001920a848b00a43f8423f8052) (q (ReplayFast.packedGroup 6 0x2aca9c8417128212242488bed2c422f4a055caf90002105c4a080eb0922588457b4005800a05e4a1780aa8037005c8e787c3104e3b7c00b91cf0f86209c387800124f212ec0ba894105e2034c18d801b02ce04cc080816d1f2656940148bcc820329ec0c8401b802e473c0c3927902ea250417884bb0002034c17387c110ae1ef4431826b071a054c00d81d10202166c3d08edd28da14ac2e38567048220e42ff90d31c9e460c7de401b85ce12ec00080d302a60c6c0ca81870036092c6fb827904ee05cc1bc907309761abc09f9568803712ec00080d30636523c8fb86eb0036368a0a9c4bb02d644b40a992470d5d05d625d866302ee0bcc8339129062a250424a906702db599c53e4167805e3e4c541401b928a006a0a9c4bb02d644b485f86af06b611620a8d0bf2a561412096d18300a2250a093c6f104f24c9208bc26f1e5d03d62708117024600041c6812701ea401422a84030d6e112483880a281eb00040d288872bc6002c01a8ffb0ff203d41814127830e09ac091838d024e0d3c000944d0246003c38d81de824f0004443800b0bde3fec3fc4123862a466208bc287076103d603a8f6a81df19d47ce40df8d5600f408b85070f4501667e880591f52427a06ac5ff022d032e02282630436082a04bc0f501ee0e6c0668554812b06342cd817a80db00bc2cd806e809b21a43e98735024e06bc0d4841f009a01b2038c26b030d00e604b80cb26d500be04a8c2f00722aac038802e812b2dec617832700722aac017816700de085c9a99279239e533425d87c30f761e2c0b68745012a2eac06a8093013e026c0778c55163e1ca4014827f18d6063c2508c1b246e31742f0815f04fa40dc28c824d027e00ac127801b01bd0356017803900de059c10b8aab185e2dec8e787c30e8a53343c587bb012a2eac0af87bd0f1a1ebc3b1817124f212ecb5e92a90192078462e80d50bc209f481b8243049e099c11681c50f3231ac9268c1b0a3204fc01580df86c6118206ac1b3163d02565f8930b04be360a01cc039180e1bdc06a822f005e0bbc5ec84bb163e204c108875b18aa025463240d58dee12ec01c8c07005e49fc58f881304221d6c1778c5518ca2f6404ac15302ce01bc61791cf025a1efc62e87a92442562c60d403985d200be01782e5007100be6038c2f18e21924037870b02ce473c01c94cd29821efc3dd83b90f52056c01781e3290e2dec04a8905227e2c7a04ac167019a032c4d389a3000e0bac1a5828d17b100be0b3806f24f20cac3858217134e268c91d936b005e44fc1758b1f17b202540d58eef0e5205441a540718426057c037870b02ce083c0009279239e106c91d80d509761efc04981e3019e31743aa8bab02ea048c0d88b1f290201c41da80df06fa31ac25e8c55043e118420683c50035087e2f083630489084e3c594cd185d06663fc800a81b7578c00581990ff2036c714419980161fe42888e28800b00140cc4209800a0a7a103c00509a1080e002837683fb001414041f5800a09c20f9c0050c55079e002858083bf001412a41d9800a094a0eac0052b0907460028584838b001438e41c1800a53da0bdc00503b105e60028b0082c70014539414d800a2fa20a5c005157504960028c48820f001452940f9800a2b1a062c005153102c60028ace815700145fa40a3800a4cec12995ff04a90276028862e8113316c0868c2d007e496203fc8e50c5101f6318809c80d73abc1548e8e80cf01f40154063a6be09841c0406182e20222020c0b3064500de0d8803728cd00860028021186e1c2c05182170082430caf9806300c213d48e3882b03c20702030c6532762031425d85231622169421a87990d3a463c00d4041986e1c2c051821709ee2094415874300d630e402081e101f22d840e2806700c101ae03f8b61004a028c10b81c50162019c035407f80024252031c02502e22d84af98653018a4ec461d8c37014602c40e280630e8e07040f0807f2d7a0da404983ad2ce601c41af8443089607ac0b1821e80ff194c38580c50002028c7b98c3106e255941d6844b1e6d018e38580a3018a085c415885d26aa58ac61a807f186101860588c3b0146009461b821724621a2c411882510561b6c2e387a90e8601040f096bd012e077c051806300c205e461b870b12ea518c08387db05aa05ea033c0a3004a018c0308c370e1605e410b897500ce025c07780ab03a20c540a682e709ee303c00b8c01104620ac145814b2d061ea416782d328c6041c18740ab8146019c04b802500c6018461b870b042e25c44ba8c392186536412b88230ab6157443680ab18664a84a0182830eda04942c796ae8157009405180c51872536440f87f5186e0754055945e83ab03140bc8b9f2c4230c2033c0a3004a018c0308c370e16085c0ea8c39218601ec1a6825703c6032c0339462824b00940628c3929b2208c405838d12e225d455c8c33068217ac9504067804a031461c94d91046202c618838d12e225d40eb82df2bee005c55c812500cd075e18b82f283ab30dc38580a3042e074427b807b1056078402041d1932257ca0e2cb61038a028a010cb61186e028c0108c3b033e07161fa80c3013600d20cfc4e102ef08bc93f402185e230e405182170b360b8c1fa8d0d2d2e0b94b578c0112920bac01040c58146308c062817700ca0bc40124177800a) (ReplayFast.packedGroup 6 0x1e00682f1000d017600090571f423dfa02cc001205a0984765405380023a4c79882611e01001e0038187001a0bb402c827902e5001e029800d000e0004176800500b202640408395095a0174031952c80bb061c13b8001008e114408880d306460c6c0e384eb0496019a029c00d05da014c02e4099801a4df400e944680bb001c04c803e80a7014c00084ad08f5014e0c3800d000e0004029803f05ce09dc13c817301320174388801d0f121b7c0f288e503f2194c087405d810e031c0c3827902e609dc002800106460c6c27581bd04960e545c7805d073a00ac0238c44813300340c3827902e6001404c937d0c0d0266006818704f205cc002801d288e181a029c2ed001900ee000803b0069008e7388147213d00360038023001a061c05282e505d6001418c8697007e09e413b830111ca093431480810d8216bc0d38053234102561ce839f1d6d014e02987388103387c791839f0c0d014e3608541044d008e0068007014a1902006c007034e016404c8095010207d400380010142019454d8215066a1f0442b94cd24f20e7c07084bb01b200341618023235e116c18b91d5084e014c2528ac8814302bca6d801681330204003809900ca02bc0ed812881332a6c0ed8ac28103001c04091a0812b0b04043857681030d3c0c3805904f20da40038001049202040708a3b054e0b0416182b5066a1efc3f083a50eca02541b18187011614b470b8e4504ea0694a3d40958032022a040c3a30fce1f8c3e28825239e0494b1280ae80b3001c01fc0010e5e03cc06040238b36081c03280e2800f00040038023003a01b40c3826b007e38bc7b18fab00a201848c185312bc61e0422a873311623e9a01fc00700460074176831b000a01b4000823100b200fc06380810c2e0aac04a851f26fa17ea04ac00101124df403980611f7902060c380010102022413c8173216a01847ed4089800213ec030810281030004851851f0cfe19f40904059800e0bb40028231004600740c382e700da000415482af00b2022403090a30102393a044c0011fb63ef4040c67f0cfa184447f832080b30c6c0c38001206242d49be8611079613ec35a81c904f62a0201fc0011c3a3d5c0308f18804700fc003800105e20bb41738187000a09ac19183190d961c440118089010201641b240818d960014037859d0102137408d40898002031c22881cf09f50206aa980bc8047001c19184bb00de02042ce80228103000419186cb0eca1c44002808100c238bc2fd90a3288e0abc28f817d1c39020600280011ec63f6c15782ab1e3205447de4061830e09ac2a69394807f001c00082ed007306fc1914007810212ec04a8b1d0fb2132c629803f163a043410b806f0e16267c4cd8c2d0112533490c8905242200e40ec92210f861eec0f080cd000e090c60c87630f5e06cc03082f8812b025418a8c1900de1c2c0868c2d204e54ec3dd819f0f5e4ccc9048c69226e0a2459e81d6812b0824017806d021a085c0379213253630b425d84c918d253344df8c53032e316c33b84812479020693c8c2c80fb418c12e8fea80ab415c7c38f7e8053047c22d401b804a004e01480130162000402a84cb097a041c07c82512412006c06281d52999015601492790189004e00b8029042e080c04f81f70992167c0098821019e03443f981630446052a014c01700aa027c0148a690266296a014c01700aa027c0148001042e296c93c84bd07da298c8a4801b04a2079c52e405587b2006401a4029802e0f640da4017816a49e40148081002e130406e4029805206342698055002e05ec06e820d00020944076807d03261724add928b028501f6014818d09a60154000825101da09cc0a194c30169015600081ad002e03740bd8025018602842ce84cb1df500a60d6801701ba06e40bd40178052015400d81ad012a0634000817b016a45e44df87c30326209c1ac80170049015603e817b0e16015400280810132063418a819d016a0b9c19d86bd01f902663518099012a06b204cc081097e1a1c12491d880fb015400280ed00fa063430d80b5239e0cdc58187c301fe0204413819709aa005c5fd802503d6485c0f7407d816a01f411094cc80fb03b412480b5280e1eec3d78055062a06749048081226e0a242bb4029816a092403e8029031901f60a1817b003a02b407640298286530ca66813324f203b42438025097e03fc014808080ab05ec02a80b5035a0c5c0c6809500fa1a0c3438081250626fc0c9407d816a06b418b818d012a061c02a817b049226fc1fc8193097e488c0404055804a0c5c0c681330169005e0bd82492469001600280168087010c8ea4005800a000402a922b24f201f456a841704a22be203ed2790976001402a922b14b25334245807d16a21e1c83986a10635015693c82f1000a5334232815b227e02a418c84cb09822d343d58b52803703d4a9e40058002005c38791cf0f86209c3b187450ffa006c191831924f212ec02a80eb15f2001404c810b15f602ac954925d0766024c20a829c813354e404c846d17cd03ae00b9279097653348e787c30ffa1d1400081a1243e4d741d980ab04a2250424a84890202026c07592a9029904060dd8805039903ae17d843517c902ae085817923f62bea02ac017003649e425d94cd030e473c3e18827063202ac91080548157005c387800115f2)))) (q (q (ReplayFast.packedGroup 6 0x3d2479088f100320aac1ec83ab1e1d007e00b801f00530ec40314023827201fa00fc001002e345403487790fa2007c8d093cd000a001c02a82ab012e022a00fc001106e00140038d931912568c00f83eb2a0a008c26b8fd4803f001c6c995a310d20e743da9194802f05240028f39000f005c00f85410c12001c15a80b303da010c33f867d030e184407d8320803f001c0c3801704ca0ad40ae8001008a05f400f8043289a00a43cb401f802e001c13282b502fa47ca003c2b5000e005c0f682e70c221ad447f8186800f000415a8017030e001c023811308a2021c07287970dc654aca2684a9063604e40e3876105e5001e0c3826b000220dc15a8005003e0e3402682c901020d9404c82af000e42bc1a48fd881333a6478b804f09620872040c2b5030e09ac00f804d05ae00040408099013611c204cce8d000201a43b890d30141020615a818704d6007c02682d7071a000441b80050132020404dc2a1288e09dc0e1845a81330abc746800100d21dc4869809b0cda026204dce1923063c52026c38d1d1a000441b8005225a02a404080690ee21de48748733009a026c1578e991eae522c78f404d9d1a00041c68837010201a43b890d3009a0286050807c803f061c00180ad05ce007a056ce8d0002061c00180690ee2434c13582b5000a44b4054800905360134050407d9fae460c740404d8ee620ec3b890d321d2000400282af009a01f4a4591c523063a3a054c3010615028608a8fd281373d2485783650daa3f6204cc38d1d1a0abc14d8daf1e25021674781831d2d0136157804d01073c640c18f5080fb3c3478e80d71c7e384428d8e3a80bf29840334055a0b2418472e80d71f89005e00b82bb022611fc0008055217e4304896958f0a8614740c3845703a636d411f86df05e609ec314405587620b9c172803d80c6020a00bc3b100aa0af405980170c1200f4a5282f3227e23da01ec063002e007e1728082802f015400b8609057a000433182e70cfe0f2c9c6912d0c223b3c00f82f50762018c3b48e53279a00f404981d9015500f601395e3046a1dc48748e5300fa017c01e8d911fc23f9471b836f1fd101f676b8e0109ae3ac202ac09b00320f6415a809302ba076402a807b076202aa03dc38d010901560028001061a026405480a1022e135c03e807b00a902ae0378063026e2dc4b3e8b5e813702ac1c6809b056a000418693cd01024df4150842a815702ac03193cd013502ae031809b056a001400080ab073a0a6a055d141114902a604c811708660e7c1578f2c81370ad404d838d000a026401381170142135c029805d030e05c4135812c8137018c04d40a19f8a0abc788409b856a001408b802701320284157809b1f89028615a8005022e026478880270137014403882b2813338541578e5c812f40943369010807b3cc482f8fc3007a36ba041c2490105022e8088ec70b2a3ed2042c0631149020e09582028103147c2388ec109f619b4044407b8cda018202dc6b701661b043188541089201ecb1a8121049a092c13b82790c0608ec314873906be016a03dc347230d01b61618319030e1adc05986c10c62079417985770cba049c0c582db00da0eb42a0844908aa27541af889c80db061c49681fd11ca0812034c8370469019e11492651a26053c86f40638006061a02cd56f033501368518e1d055e38ba021c2d7056a006418d8323030e0a5c05d80e50df100ee1548e48802b0aa47224003802a000c01d403f80b23de2001c015000230fc0018015073e022a00bc0b30395005600191a100060a1c210803f034e011413b8083051e234c37c400f87da1c22003c0011bd63eb2001c00304d6001c00090951fa2427c73880ef092a04b2001c06d00de1674003866300c6003c049800314ae08e459a8691097649fa001c09300021374205800302463fea001c0071a4e137421b94cd000e1224a6080010126103c20587c3104e01bc382866306c2000c93a809b162a292c58b8f8f01d20052001c0030086096a00ac67b0779003e036806f0b3a001c331801509ba003a00aca57006a0b643488d0d0185003e031806d000e01bc382800100f600d40268405069e003c00b821711f249d43e194c1104e106455080cb18ae056c00a956f2b2a03ea00bc0070cc65334a60825b002e19ec1b080fb002a032a026c06d00f600d40318327000e198c0378705009a0c5405d8067025e068c10c91cf299a172449d87bb04b6199c0349511026101a60cb81ee80cf001c03788f90f861d14033404d80f600d4143800b010a018c193806f0b3a165c2cd80070cc610dc0f892150f86209c3a28081093201348cc8067299a1eac12d404d80620d543e788190fa61cd400089291f12046406084cf009a025c0344081800e51fca2b800304fa03241e7407b80c601b47c784212446048c03d81310cb202da03dc06f00da048c21b92150f861d1400380678b3a3cf4a6096bd083600d406682870c26002a031c06d00de1674135816f0042018c7c784212446048c6148b0509824982031c16f042e001c03787050cc6309403180d10b92565c2448a3b09ba056c033866700f607ec07b96bb06d21f7439f81451a961fd44198c29093e48da03dc09324fe08da033c16f00de1f940cf823680c701bc000816f184a183406883b300f6024c11b84e308150036090824d03fd) (ReplayFast.packedGroup 6 0x1ddc4278011276a3912008c0071c92035473d4009801a0a9c003803307e21de43bb874f109e0024850802d001a0a9c00380110026127482e4013800e40ac06a90a68023001c79487eb1ea9002600682a700660fc43bc87330ee2434c8c180091faa005c1008f1880131dc48698033001a0a9c0048f4900fa0e7c15140098ee2434c8c18f1304020022007c001001a0b0c16082a71d1a0fc43b88777109e0044009800f0ac2001c4c78013002a0fb41f28e7310021e6c70b93b502b238d473d854d088639d487e813d09e5004e00390a31d0e387472793b51cfd003e008800d05860a9c00082c11d1a0fc40098e1b1c1239f4744800f0a363a0c2218e768027004400682c31ce6003416082c3054e000474683f10eee213c008801504c21dc43cd82eb0032003c00f85ff276a1c8c71a8e7b002615341f9891f1ccd007e00682a7000e392472593a5088622ea00cc261000e384c70c866d131100560038e0d1bf237fc9da8e048027008467180248023003416182a700020b0474683f10ee620ec3bc87330e9e1dc48698007002200b400682c10586000400a401180221584008800d05860a9c00082c11d1a0fc43b9883b0ef21ccc3b890d3000e00641f68d6d00263d247e990d300a2460c317826b152642ac221808f214a400c03a84828027004c78982011f95006600682c3058200a400682c10586009c00380192049004e86980128023003416182a700020b0474683f10ef21d3c0038011003e00b6856903129f23d5a00fc011001a0b0c153800105823a341f8877310761de4399877121a6005600a80179fb63d2404e90b0802b020c10080131fa9004600682c3054e00041608e8d07e21dc48698011030e018c130826b071a005402782a3171d00568c18eb51d720f5c74740118022003416182a700020b0474683f10ef21d3c00a8f45021241748494015800e4082008c00d05860a9c00082c11d1a0fc43b890d305d60bb400a8f490022008401281711fae46b40738daf00ca0472008c00d05860b0400a8f49054e000474683f10ee2434c3bc87330ee620ec00f802d0e76004400b4015801a0b0416182a700023a341f8877121a61e6c00f82eb05da00dc391801500420094038918326122e0a00ac00d05860a9c00082c11d1a0fc43b8801f006e037c86987790e661dcc41d802d002a004600682c3054e00041f8877510921dc441b83f3002100de00682c3054e00041f8877310760b047a081831e2500b601380299e923bdc04e8eb8804f02148dd80131d69007e00682c3054e00041608e8d07e21dcc41d877121a6001c812801f0402004c7dc401f9e4e060c7874019800e3a441008eca8023003416182c1054e006408480111fa608cc8414011801a0a9c16082c3003204243cd90d3044a17fc391815902ca0cac00f8343014e17741b580770ae6247c008807901e2179c91485490309007e0098fc680333d247898d0b1e75005e00682a7213a102c025803704d6023c7fe40159f9a004e0389182801b004c00280c7002a004c00c83d9018e003400b8005000e009c57880290ff2524c3e487d321a61cd400f8005000e031c7a7818704d6000402883bb047a15540b482c91eae0bcc05e8ef102e500a6002800700f62bc2013c013030e09ac00c83d9001a031c0028027005a00a43fc402d800a003400980c7030e09ac01380071af200a426b4027804e001c1c6839d00c6015c6bc4013801a005c0098453005a00a4000850923420662016c017001a004c229803b0052000443891a1005a19cc005403b801a00a400680011a2a578c11a87790fa221f4006800a805b0004af18293005a2e3c3fc9054805b3454000802d00ba378c3e981570ef63f54a008eb4805b1fe426b8fc0802700040028007007e004c016803b0aa6010a01dc005005a01541cc803a805b001c016403f8002578c0028007007e011c034806100a601cc154804e80c3001c03582610955014e0c3826b1a2a04b4030815702e207740294069800a011c68a80012bc6001c11a87790e6601a402880d70aaa2bc4755867280d3345411a87790fa2001c6bc867327123aa2023c00707360e7c578403f800a001c7a78095007d00360068005018e00540068287030e006421080c701260014034804706b602aa023c007008d01a60038858801b005c22a8005001a0052021cdf9055237fa009c00725a9003602180170a820014003807f007e01a40c382310026198c318867f0112003418d4013800215dc1108c1f0382027c009859d036d01a600280070312001406b8080807f0004002800700d21e3c154803e80ff01fc00b800105ca461c227922500b70c8c0c3805b063102060038fb705523c4a03fc043002e1504031806900fe061c13c8f6d02e612ec31c927f009901fe03f8005000e062203fc07f0086018c0348e8d002e112429794170ee620ec0318f850cc619f42b38545030e3e3caac8a6080ff005c0039187089e48944904069800a001c7a784d72a0d010e002801708aa010c00ac007002a385a02ac00729fd01360318323030e0c6440b86b70d820934113403b800e00ec70c4047873e0622021c01708aa010a022c323030e080c18c86b70d8202341268227102d010e002800703120014003839f10b1007e78b82a91f75005e00b801f02fa000441b8005000e40640138e1f1e46)) (q (ReplayFast.packedGroup 4 0x2c00480131322034c1488451001e370a002c011002618c4002401180160036004803c8017001c004806300060a9c00581350276031c008800d26be003c0b480da80230054011400d801611542288003054e04ec09a8323289a1e5c0f9400b80060a9c0068041000e10dc006800900164d7c037918705e2018c00182a70646248404686370099003e0038dbc801b002c1728003054e117489694048017001c178800b03da14b2005c2f10012018c00182a7001e15040088437008a001c7468541089e461c00586a3001a0d8c7cd836707b2001c78280bf1ed63e7401a88650595003ea02800280130ec40a4800f06b6002400d400f801e08bc00182a7001e086c09c818102aa49040cf8677098e24fc024802b0436061c051831b1212024200ac0e5030d003e1d88149001e0ec2009cdb30005004619186b7016605fc18c400f800a003c00182a700da0c8a007c003054e0b9402d8004801b001c7cc80351e0a05040b0400ba3160c72002c0070a59000e00282c1000a00240c3800705da0bac001838d04d600c47148f9b025a3d7a001c007000629740f38f9a8013001c6068e28800f00240068007054e46849eb40098016001e0068001000e0b04161800f04ca061c13580090022386c7268e871d12035474140119ce239cc0038e170a06) (q (ReplayFast.packedGroup 2 0x61c033820300be0c6c47f833d02be14642cc80b906c20d8c0f48e2304da0162007c00d000600240058005003a00bc03182a714ba017c5af831b1eda47f425f8b6f0f562dd2006c00d00170bc400280a50012086c09c806326c6205c6894005800e000c15380050022002c9af84510071002e0088005018e) (ReplayFast.packedGroup 0 0x1000e003c0828c7726be0014004800d003a002c0318003054e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33491 : (runProg 6 (evenMask 217) (s33491,get4 s33491 0) p33491).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 39] [30] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [18, 39] [30] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h30 h40 h48 h84 h86 h88 h92 h94 h104 h106 h108
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u88 (R u84 Z1001 84) 88) 92)
  have u82 := (R u92 (R u88 (R u84 Z1007 84) 88) 92)
  have u68 := (R u92 (R u88 (R u84 Z1013 84) 88) 92)
  have u116 := (R u92 (R u88 (R u84 Z1014 84) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have u96 := (R u94 (R u92 (R u88 Z1643 88) 92) 94)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s33491 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3697,(R Z7481 u108 108),(R u1 Z3 1)⟩,⟨(R u79 Z754 79),(R Z4789 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1969,(R Z5599 u96 96),Z1969,Z1969⟩,⟨(R u49 Z2932 49),(R Z6721 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3879,(R (R Z7801 u40 40) u104 104),(R u65 Z225 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4977,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R Z2238 u108 108),Z5809,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R Z6877 u68 68) u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R (R Z4271 u86 86) u96 96),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R u94 Z1478 94),Z5112,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2515 49),Z6112,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7043 u82 82),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),(R Z4542 u96 96),(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨Z1811,(R Z5387 u86 86),Z1811,Z1811⟩,⟨(R u113 Z2738 113),(R (R Z6424 u40 40) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3505,(R (R Z7254 u82 82) u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3759,(R (R (R Z7615 u40 40) u104 104) u116 116),(R u65 Z26 65)⟩,⟨(R (R Z810 u96 96) u112 112),(R Z4854 u96 96),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨(R Z2027 u104 104),Z5700,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2988 u42 42),(R (R Z6749 u68 68) u82 82),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z267,(R Z4006 u96 96),(R (R (R Z7831 u40 40) u104 104) u116 116),Z267⟩,⟨Z1285,Z5013,Z1285,Z1285⟩,⟨Z2304,(R Z5954 u68 68),Z2304,Z2304⟩,⟨(R u127 Z3166 127),(R Z6907 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z455,Z4334,Z455,Z455⟩,⟨(R u94 (R Z1551 u86 86) 94),Z5157,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u113 Z2536 113),Z6168,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3323,Z7097,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z660 79),Z4584,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1839 u40 40),(R Z5461 u96 96),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2774,Z6556,Z2774,Z2774⟩,⟨Z3563,(R (R Z7278 u82 82) u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3799,(R Z7743 u108 108),(R u1 Z45 1)⟩,⟨(R Z941 u20 20),Z4901,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2135,(R Z5740 u96 96),Z2135,Z2135⟩,⟨Z3018,(R Z6808 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R Z296 u86 86),Z4074,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u94 (R u92 Z1326 92) 94),Z5044,(R u94 (R u92 Z1326 92) 94),(R u94 (R u92 Z1326 92) 94)⟩,⟨(R u48 Z2352 48),(R Z6008 u68 68),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u94 Z3216 94),(R Z6941 u108 108),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u106 Z504 106),Z4414,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5313 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2575 113),(R Z6236 u83 83),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3394,(R (R (R Z7153 u40 40) u104 104) u108 108),Z3394,Z3394⟩⟩,⟨⟨Z706,Z4682,Z706,Z706⟩,⟨Z1896,(R Z5534 u96 96),Z1896,Z1896⟩,⟨(R Z2804 u86 86),(R Z6618 u116 116),(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3617,(R (R Z7357 u83 83) u108 108),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z146,Z3843,(R Z7767 u116 116),Z146⟩,⟨Z1095,(R Z4946 u86 86),Z1095,Z1095⟩,⟨(R (R u106 Z2188 106) u108 108),Z5776,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨Z3068,(R (R Z6851 u68 68) u108 108),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z340 79),Z4130,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u92 Z1423 92),(R Z5082 u86 86),(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨(R u106 Z2393 106),Z6064,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3249 127),(R (R Z7016 u40 40) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4492,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u106 Z1755 106),(R (R Z5364 u86 86) u96 96),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2668,Z6312,Z2668,Z2668⟩,⟨Z3455,(R (R (R Z7183 u82 82) u83 83) u108 108),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z732 15),(R Z4740 u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1932,Z5557,Z1932,Z1932⟩,⟨(R u127 Z2852 127),(R Z6656 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3654,Z7444,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3716,(R Z7487 u116 116),(R u1 Z7 1)⟩,⟨(R u15 Z760 15),(R Z4815 u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1973 u104 104),Z5640,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2947 113),(R (R Z6728 u68 68) u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3885,Z7817,(R u65 Z233 65)⟩,⟨Z1235,Z4982,Z1235,Z1235⟩,⟨(R u48 Z2248 48),Z5816,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u63 Z3128 63),(R (R Z6882 u68 68) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4282 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 Z1482 94),(R Z5142 u96 96),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2524 49),Z6132,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3271 63),(R (R Z7050 u82 82) u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4554,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1815,(R Z5406 u86 86),Z1815,Z1815⟩,⟨(R u113 Z2745 113),Z6436,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3525,(R (R Z7260 u82 82) u108 108),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,(R Z7623 u108 108),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4860,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2095,(R Z5712 u96 96),Z2095,Z2095⟩,⟨Z2992,(R (R (R (R Z6757 u40 40) u68 68) u82 82) u104 104),Z2992,Z2992⟩⟩,⟨⟨Z271,Z4018,(R Z7844 u108 108),Z271⟩,⟨Z1296,Z5019,Z1296,Z1296⟩,⟨Z2326,(R (R Z5962 u68 68) u82 82),Z2326,Z2326⟩,⟨Z3188,(R (R Z6914 u82 82) u116 116),Z3188,Z3188⟩⟩,⟨⟨Z480,Z4350,Z480,Z480⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5163,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2542 49),(R Z6194 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3327,(R Z7104 u116 116),Z3327,Z3327⟩⟩,⟨⟨Z678,Z4588,Z678,Z678⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),Z5470,(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨Z2778,Z6566,Z2778,Z2778⟩,⟨Z3575,(R (R Z7286 u82 82) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3813,(R (R (R Z7751 u40 40) u104 104) u116 116),(R (R Z87 u68 68) u82 82)⟩,⟨Z1048,(R Z4910 u96 96),Z1048,Z1048⟩,⟨(R u106 Z2170 106),(R Z5750 u96 96),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3025 63),(R (R Z6813 u68 68) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z300,Z4084,Z300,Z300⟩,⟨Z1341,Z5049,Z1341,Z1341⟩,⟨(R u48 Z2362 48),(R Z6024 u68 68),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u94 Z3221 94),(R (R Z6964 u40 40) u104 104),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4426 u96 96),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5329 u86 86) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2596 49),(R Z6264 u83 83),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3412,(R (R Z7157 u40 40) u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u94 Z711 94),Z4698,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1905,(R Z5540 u96 96),Z1905,Z1905⟩,⟨(R u63 Z2814 63),(R (R Z6630 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3632,(R (R (R Z7377 u40 40) u83 83) u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z163,Z3854,(R (R (R Z7777 u40 40) u104 104) u108 108),Z163⟩,⟨(R (R Z1102 u24 24) u30 30),(R Z4951 u86 86),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2198,Z5781,Z2198,Z2198⟩,⟨Z3082,(R (R (R Z6863 u40 40) u68 68) u104 104),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z346 79),Z4152,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u92 Z1430 92),(R Z5087 u86 86),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6080,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3253 127),(R (R Z7020 u40 40) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z565,Z4510,Z565,Z565⟩,⟨Z1765,(R (R Z5370 u86 86) u96 96),Z1765,Z1765⟩,⟨(R Z2672 u20 20),Z6328,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3463,(R Z7194 u82 82),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z742 79),Z4745,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1942,Z5563,Z1942,Z1942⟩,⟨Z2870,Z6672,Z2870,Z2870⟩,⟨Z3661,(R Z7450 u116 116),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3733,(R Z7594 u116 116),(R u1 Z18 1)⟩,⟨(R u15 Z764 15),Z4821,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1977,(R Z5660 u96 96),Z1977,Z1977⟩,⟨(R u113 Z2956 113),(R Z6733 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z244,Z3971,(R (R (R Z7823 u40 40) u104 104) u108 108),Z244⟩,⟨Z1248,(R Z5003 u96 96),Z1248,Z1248⟩,⟨(R u48 Z2259 48),Z5854,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u127 Z3151 127),Z6888,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4306 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 Z1532 94),(R Z5147 u96 96),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u113 Z2528 113),Z6148,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3291 127),(R Z7058 u83 83),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4568,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1822,(R Z5415 u86 86),Z1822,Z1822⟩,⟨Z2761,Z6446,Z2761,Z2761⟩,⟨Z3536,(R (R (R Z7265 u40 40) u82 82) u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3769,(R Z7630 u116 116),(R u1 Z37 1)⟩,⟨Z882,Z4866,Z882,Z882⟩,⟨(R Z2107 u42 42),(R Z5717 u96 96),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u106 Z3003 106),(R (R Z6763 u68 68) u82 82),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z277,Z4042,(R Z7848 u108 108),Z277⟩,⟨(R (R Z1310 u28 28) u30 30),Z5024,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2342,(R Z5978 u68 68),Z2342,Z2342⟩,⟨(R Z3201 u30 30),(R Z6922 u83 83),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R Z484 u42 42),Z4374,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5180,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2546 49),(R (R (R Z6208 u40 40) u82 82) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3355,Z7135,Z3355,Z3355⟩⟩,⟨⟨Z689,Z4610,Z689,Z689⟩,⟨(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116),Z5483,(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116),(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116)⟩,⟨Z2787,(R Z6584 u108 108),Z2787,Z2787⟩,⟨Z3591,(R (R (R Z7300 u40 40) u83 83) u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3826,Z7757,(R u1 Z91 1)⟩,⟨(R Z1070 u86 86),Z4916,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u106 Z2180 106),Z5758,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 Z3049 127),(R Z6817 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4100,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1363 u28 28),Z5056,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u106 Z2379 106),Z6032,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u63 Z3232 63),(R (R Z6994 u40 40) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z529 15),Z4464,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R Z1733 u42 42),(R Z5334 u86 86),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2609 49),(R Z6272 u83 83),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3420,(R Z7165 u108 108),Z3420,Z3420⟩⟩,⟨⟨Z715,Z4722,Z715,Z715⟩,⟨Z1919,Z5545,Z1919,Z1919⟩,⟨(R u127 Z2834 127),(R (R Z6638 u40 40) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3639,(R (R (R Z7381 u40 40) u83 83) u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3863,(R Z7782 u108 108),(R Z167 u20 20)⟩,⟨(R Z1153 u24 24),Z4961,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2212 u47 47),Z5788,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3092,(R (R (R Z6867 u40 40) u68 68) u104 104),Z3092,Z3092⟩⟩,⟨⟨Z364,Z4170,Z364,Z364⟩,⟨(R u92 (R u84 Z1440 84) 92),Z5093,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R u48 (R (R Z2476 u40 40) u47 47) 48),(R Z6092 u116 116),(R u48 (R (R Z2476 u40 40) u47 47) 48),(R u48 (R (R Z2476 u40 40) u47 47) 48)⟩,⟨(R u127 Z3257 127),(R Z7027 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z580,(R Z4517 u96 96),Z580,Z580⟩,⟨Z1796,(R Z5374 u86 86),Z1796,Z1796⟩,⟨(R u49 Z2705 49),Z6344,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3488,(R Z7201 u82 82),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z746 79),Z4750,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1950 u40 40),Z5575,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6696,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3670,Z7467,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3746,Z7604,(R u65 Z22 65)⟩,⟨(R u48 (R u15 Z768 15) 48),Z4839,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z2015,Z5670,Z2015,Z2015⟩,⟨Z2966,(R (R Z6743 u68 68) u108 108),Z2966,Z2966⟩⟩,⟨⟨Z258,Z3990,(R (R (R Z7827 u40 40) u104 104) u116 116),Z258⟩,⟨Z1274,(R Z5009 u96 96),Z1274,Z1274⟩,⟨Z2295,Z5862,Z2295,Z2295⟩,⟨(R u127 Z3162 127),(R Z6898 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4322,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R u94 (R Z1547 u86 86) 94) u96 96),Z5152,(R (R u94 (R Z1547 u86 86) 94) u96 96),(R (R u94 (R Z1547 u86 86) 94) u96 96)⟩,⟨(R u113 Z2532 113),(R Z6158 u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3317,(R Z7066 u83 83),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z656 79),Z4580,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1832,Z5428,Z1832,Z1832⟩,⟨Z2767,(R (R Z6542 u40 40) u104 104),Z2767,Z2767⟩,⟨Z3543,(R (R (R Z7274 u40 40) u82 82) u104 104),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3793,(R Z7736 u108 108),(R u1 Z41 1)⟩,⟨Z889,Z4874,Z889,Z889⟩,⟨(R u106 Z2113 106),(R Z5723 u96 96),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3009,(R (R (R Z6786 u40 40) u68 68) u104 104),Z3009,Z3009⟩⟩,⟨⟨Z288,Z4062,Z288,Z288⟩,⟨(R u92 Z1318 92),Z5031,(R u92 Z1318 92),(R u92 Z1318 92)⟩,⟨Z2347,(R Z6000 u68 68),Z2347,Z2347⟩,⟨Z3211,(R Z6931 u83 83),Z3211,Z3211⟩⟩,⟨⟨(R u106 Z498 106),Z4398,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5186,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2550 49),(R (R Z6222 u82 82) u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3373,Z7144,Z3373,Z3373⟩⟩,⟨⟨(R Z697 u30 30),Z4638,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1879,Z5518,Z1879,Z1879⟩,⟨Z2796,(R (R Z6604 u40 40) u104 104),Z2796,Z2796⟩,⟨Z3613,(R (R Z7327 u83 83) u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,(R Z7762 u108 108),(R u1 Z104 1)⟩,⟨Z1075,(R Z4938 u86 86),Z1075,Z1075⟩,⟨(R (R u106 Z2184 106) u108 108),Z5765,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u127 Z3057 127),(R Z6844 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4118,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u92 Z1371 92),(R (R Z5077 u86 86) u96 96),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨Z2383,Z6044,Z2383,Z2383⟩,⟨(R u63 Z3238 63),Z7001,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4474,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1737 u42 42),(R Z5339 u86 86),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z6292 u83 83),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3439,(R Z7171 u116 116),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z727 15),(R Z4735 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1924,Z5550,Z1924,Z1924⟩,⟨(R u127 Z2846 127),(R (R (R Z6644 u40 40) u104 104) u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3645,(R (R Z7396 u83 83) u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3873,(R Z7795 u116 116),(R u1 Z207 1)⟩,⟨(R u88 Z1159 88),Z4970,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2231,Z5804,Z2231,Z2231⟩,⟨(R Z3096 u28 28),(R Z6873 u68 68),(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4254 u86 86),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1468 u30 30),Z5106,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2509 49),(R Z6102 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3261 127),(R Z7031 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z590 u28 28),(R Z4522 u96 96),(R Z590 u28 28),(R Z590 u28 28)⟩,⟨Z1800,(R Z5380 u86 86),Z1800,Z1800⟩,⟨(R u113 Z2727 113),Z6412,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3495,(R (R Z7222 u82 82) u108 108),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z750 79),Z4758,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1958,Z5580,Z1958,Z1958⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6713 u68 68),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3683,(R (R (R Z7471 u40 40) u104 104) u116 116),Z3683,Z3683⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3701,(R Z7482 u108 108),(R u1 Z4 1)⟩,⟨(R u79 Z755 79),(R Z4791 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1970,(R Z5605 u96 96),Z1970,Z1970⟩,⟨(R u113 Z2940 113),(R (R (R Z6724 u40 40) u68 68) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3880,(R (R Z7802 u40 40) u104 104),(R u65 Z226 65)⟩,⟨(R u88 Z1218 88),Z4978,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2240 u108 108),Z5810,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3124,(R (R Z6878 u68 68) u116 116),Z3124,Z3124⟩⟩,⟨⟨Z406,(R Z4274 u86 86),Z406,Z406⟩,⟨(R u94 Z1479 94),Z5113,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2516 49),Z6118,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3268 63),(R Z7044 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z618,(R Z4543 u96 96),Z618,Z618⟩,⟨Z1812,(R Z5388 u86 86),Z1812,Z1812⟩,⟨(R u113 Z2739 113),Z6428,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3506,(R Z7255 u82 82),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3760,(R (R Z7616 u40 40) u104 104),(R u65 Z28 65)⟩,⟨Z811,(R Z4857 u96 96),Z811,Z811⟩,⟨(R Z2028 u104 104),(R Z5708 u96 96),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2989 u42 42),(R (R Z6751 u68 68) u82 82),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z268,Z4010,(R (R Z7832 u40 40) u104 104),Z268⟩,⟨Z1286,Z5015,Z1286,Z1286⟩,⟨Z2314,(R Z5956 u68 68),Z2314,Z2314⟩,⟨Z3177,(R Z6908 u82 82),Z3177,Z3177⟩⟩,⟨⟨Z459,Z4338,Z459,Z459⟩,⟨(R (R u94 (R Z1552 u86 86) 94) u96 96),Z5159,(R (R u94 (R Z1552 u86 86) 94) u96 96),(R (R u94 (R Z1552 u86 86) 94) u96 96)⟩,⟨(R u113 Z2537 113),(R (R Z6172 u82 82) u83 83),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3324,Z7098,Z3324,Z3324⟩⟩,⟨⟨Z669,Z4585,Z669,Z669⟩,⟨(R Z1840 u40 40),(R Z5462 u96 96),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2775,(R Z6558 u116 116),Z2775,Z2775⟩,⟨Z3564,(R (R Z7283 u82 82) u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3800,(R (R Z7748 u40 40) u104 104),(R u65 Z66 65)⟩,⟨Z1023,Z4903,Z1023,Z1023⟩,⟨(R u106 Z2167 106),(R Z5744 u96 96),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u63 Z3019 63),(R Z6809 u68 68),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z297 u86 86),Z4076,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u94 (R u92 Z1327 92) 94),Z5045,(R u94 (R u92 Z1327 92) 94),(R u94 (R u92 Z1327 92) 94)⟩,⟨Z2356,(R (R Z6012 u68 68) u108 108),Z2356,Z2356⟩,⟨Z3217,(R Z6943 u116 116),Z3217,Z3217⟩⟩,⟨⟨Z506,Z4416,Z506,Z506⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5316 u86 86) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6244 u83 83),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3395,(R (R Z7154 u40 40) u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u94 Z707 94),Z4686,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1899,(R Z5536 u96 96),Z1899,Z1899⟩,⟨(R Z2805 u86 86),Z6624,(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3618,(R Z7360 u83 83),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z152,Z3847,Z7768,Z152⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z4947 u86 86),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2189,Z5777,Z2189,Z2189⟩,⟨Z3071,(R Z6855 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z341 79),Z4134,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u92 Z1424 92),(R Z5083 u86 86),(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨Z2394,Z6072,Z2394,Z2394⟩,⟨(R u127 Z3250 127),(R (R (R Z7017 u40 40) u104 104) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4502,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u106 Z1756 106),(R (R Z5365 u86 86) u96 96),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R Z2669 u20 20),Z6320,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3456,(R (R Z7186 u82 82) u83 83),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z735 15),Z4741,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1933,Z5558,Z1933,Z1933⟩,⟨Z2855,Z6660,Z2855,Z2855⟩,⟨Z3656,(R (R Z7446 u40 40) u104 104),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3719,Z7488,(R u1 Z8 1)⟩,⟨(R u15 Z761 15),Z4816,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1974 u104 104),Z5650,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2952 113),(R Z6729 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3886,(R (R (R Z7818 u40 40) u104 104) u108 108),(R u65 Z237 65)⟩,⟨Z1236,(R Z4991 u96 96),Z1236,Z1236⟩,⟨(R u48 Z2249 48),Z5826,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u63 Z3137 63),(R Z6883 u68 68),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4290 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 Z1483 94),(R Z5143 u96 96),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2525 113),Z6140,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7051 u82 82),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u15 Z631 15),Z4558,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1817,(R Z5407 u86 86),Z1817,Z1817⟩,⟨Z2750,(R Z6438 u116 116),Z2750,Z2750⟩,⟨Z3527,(R (R Z7262 u82 82) u116 116),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3764,(R (R Z7624 u108 108) u116 116),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4862,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2096,(R Z5714 u96 96),Z2096,Z2096⟩,⟨(R u106 Z2994 106),(R (R (R Z6759 u68 68) u82 82) u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z272,Z4026,(R Z7845 u108 108),Z272⟩,⟨Z1297,Z5020,Z1297,Z1297⟩,⟨Z2328,(R (R Z5964 u68 68) u82 82),Z2328,Z2328⟩,⟨Z3194,(R Z6916 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R Z481 u42 42),Z4358,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5164,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2543 49),(R Z6196 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3328,(R (R Z7130 u40 40) u104 104),Z3328,Z3328⟩⟩,⟨⟨Z680,Z4590,Z680,Z680⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z5472,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨Z2779,Z6568,Z2779,Z2779⟩,⟨Z3578,(R (R Z7290 u82 82) u116 116),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z88,Z3814,(R (R Z7752 u40 40) u104 104),Z88⟩,⟨Z1063,Z4911,Z1063,Z1063⟩,⟨(R u106 Z2171 106),(R Z5751 u96 96),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3036 63),(R Z6814 u68 68),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z302 15),Z4086,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1355,Z5050,Z1355,Z1355⟩,⟨(R u48 Z2363 48),(R Z6026 u68 68),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u94 Z3222 94),(R Z6966 u108 108),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u15 Z518 15),Z4432,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5330 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2597 49),(R (R (R Z6265 u40 40) u83 83) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3413,(R Z7158 u108 108),Z3413,Z3413⟩⟩,⟨⟨Z712,Z4702,Z712,Z712⟩,⟨Z1906,(R Z5541 u96 96),Z1906,Z1906⟩,⟨(R u63 Z2815 63),(R (R Z6632 u40 40) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3633,(R (R (R (R Z7378 u40 40) u83 83) u104 104) u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3858,(R (R Z7778 u40 40) u104 104),(R Z164 u20 20)⟩,⟨Z1129,(R Z4955 u96 96),Z1129,Z1129⟩,⟨Z2203,Z5782,Z2203,Z2203⟩,⟨Z3083,(R (R (R (R Z6864 u40 40) u68 68) u104 104) u108 108),Z3083,Z3083⟩⟩,⟨⟨Z349,Z4154,Z349,Z349⟩,⟨(R u92 (R u84 Z1434 84) 92),Z5088,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6084 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3254 127),(R (R Z7021 u40 40) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z569,Z4512,Z569,Z569⟩,⟨Z1770,(R (R Z5371 u86 86) u96 96),Z1770,Z1770⟩,⟨(R Z2673 u20 20),(R Z6332 u108 108),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3464,(R (R (R Z7195 u40 40) u82 82) u104 104),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z743 79),Z4746,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1943,Z5564,Z1943,Z1943⟩,⟨(R Z2880 u40 40),(R Z6676 u108 108),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3663,Z7452,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3735,Z7596,(R u65 Z19 65)⟩,⟨(R u48 (R u15 Z765 15) 48),Z4823,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R (R Z1999 u40 40) u47 47),(R Z5661 u96 96),(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨(R u113 Z2958 113),(R Z6735 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z247,Z3974,(R (R (R (R Z7824 u40 40) u104 104) u108 108) u116 116),Z247⟩,⟨Z1259,(R Z5004 u96 96),Z1259,Z1259⟩,⟨(R u48 Z2260 48),Z5855,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u127 Z3152 127),Z6891,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4310 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 Z1533 94),Z5148,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u113 Z2529 113),(R Z6152 u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3292 127),(R (R (R Z7061 u40 40) u83 83) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4570,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1826,(R Z5416 u86 86),Z1826,Z1826⟩,⟨Z2762,Z6448,Z2762,Z2762⟩,⟨Z3538,(R (R Z7267 u82 82) u108 108),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3771,(R Z7631 u116 116),(R u1 Z38 1)⟩,⟨(R Z885 u20 20),Z4867,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z2108 u42 42),(R Z5719 u96 96),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u106 Z3005 106),(R (R (R (R Z6772 u40 40) u68 68) u83 83) u104 104),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z282,Z4046,(R Z7849 u116 116),Z282⟩,⟨(R (R Z1311 u28 28) u30 30),Z5026,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2343,(R Z5980 u68 68),Z2343,Z2343⟩,⟨(R Z3203 u30 30),(R (R (R Z6925 u40 40) u83 83) u104 104),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4378 u96 96),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5181,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2547 49),(R Z6212 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3357,Z7136,Z3357,Z3357⟩⟩,⟨⟨(R Z692 u30 30),Z4618,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1871,Z5494,Z1871,Z1871⟩,⟨Z2790,Z6588,Z2790,Z2790⟩,⟨Z3593,(R Z7305 u83 83),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3827,(R Z7759 u108 108),(R u1 Z92 1)⟩,⟨(R Z1071 u86 86),Z4918,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u106 Z2181 106),Z5759,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3050 127),(R Z6839 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z314 15),Z4102,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1364 u28 28),(R Z5073 u86 86),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u106 Z2380 106),(R Z6034 u82 82),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3233 63),Z6995,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4466,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1734 u42 42),(R Z5335 u86 86),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2610 49),(R (R Z6276 u83 83) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3432,(R Z7166 u108 108),Z3432,Z3432⟩⟩,⟨⟨(R u94 Z716 94),Z4726,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1920,Z5546,Z1920,Z1920⟩,⟨(R u127 Z2837 127),(R (R Z6640 u40 40) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3641,(R (R (R Z7382 u40 40) u83 83) u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z194,Z3864,(R Z7787 u108 108),Z194⟩,⟨(R Z1154 u24 24),Z4963,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2214 u47 47),Z5791,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R Z3093 u28 28),(R (R (R Z6868 u40 40) u68 68) u104 104),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R Z374 u24 24),Z4178,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R (R u92 Z1443 92) u96 96),Z5094,(R (R u92 Z1443 92) u96 96),(R (R u92 Z1443 92) u96 96)⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6096,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u127 Z3258 127),(R (R Z7028 u108 108) u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z583,(R Z4518 u96 96),Z583,Z583⟩,⟨Z1797,(R Z5376 u86 86),Z1797,Z1797⟩,⟨(R u49 Z2706 49),Z6346,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3489,(R Z7217 u82 82),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z747 79),(R Z4752 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1955,Z5576,Z1955,Z1955⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6706 u116 116),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3672,(R (R Z7468 u40 40) u104 104),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3747,(R (R Z7612 u40 40) u104 104),(R u65 Z23 65)⟩,⟨(R u79 Z785 79),(R Z4849 u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2016,Z5671,Z2016,Z2016⟩,⟨Z2978,(R (R Z6745 u68 68) u116 116),Z2978,Z2978⟩⟩,⟨⟨Z261,Z3994,(R (R Z7828 u40 40) u104 104),Z261⟩,⟨Z1280,(R Z5010 u96 96),Z1280,Z1280⟩,⟨Z2300,Z5866,Z2300,Z2300⟩,⟨(R u127 Z3163 127),Z6899,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4326 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R u94 (R Z1548 u86 86) 94) u96 96),Z5154,(R (R u94 (R Z1548 u86 86) 94) u96 96),(R (R u94 (R Z1548 u86 86) 94) u96 96)⟩,⟨(R u113 Z2533 113),Z6162,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3318,(R (R Z7075 u40 40) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z657 79),Z4581,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1833,Z5429,Z1833,Z1833⟩,⟨Z2768,(R (R Z6544 u40 40) u104 104),Z2768,Z2768⟩,⟨Z3553,(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3794,Z7739,(R u1 Z42 1)⟩,⟨Z935,Z4875,Z935,Z935⟩,⟨(R u106 Z2115 106),(R Z5724 u96 96),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u106 Z3010 106),(R Z6787 u68 68),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z291,Z4068,Z291,Z291⟩,⟨(R u94 Z1320 94),Z5033,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2348,(R (R (R Z6001 u40 40) u68 68) u104 104),Z2348,Z2348⟩,⟨(R u94 Z3212 94),Z6933,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u106 Z500 106),Z4400,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R (R Z1631 u24 24) u28 28),Z5190,(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u49 Z2551 49),(R Z6228 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3378,(R (R Z7145 u40 40) u104 104),Z3378,Z3378⟩⟩,⟨⟨Z702,Z4646,Z702,Z702⟩,⟨Z1885,Z5530,Z1885,Z1885⟩,⟨(R Z2801 u86 86),Z6608,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3614,(R (R Z7329 u83 83) u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3831,(R Z7763 u116 116),(R u65 Z127 65)⟩,⟨Z1082,(R (R Z4941 u86 86) u96 96),Z1082,Z1082⟩,⟨(R (R u106 Z2185 106) u108 108),Z5766,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u127 Z3061 127),(R Z6846 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4125 u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u92 Z1377 92),(R Z5078 u86 86),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2384,Z6050,Z2384,Z2384⟩,⟨(R u63 Z3241 63),Z7007,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z545 79),Z4476,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u106 Z1749 106),(R (R Z5341 u86 86) u96 96),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2652,Z6298,Z2652,Z2652⟩,⟨Z3451,(R (R Z7173 u82 82) u83 83),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z728 15),Z4737,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1929,Z5551,Z1929,Z1929⟩,⟨(R u127 Z2847 127),(R (R Z6648 u40 40) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3647,(R Z7397 u83 83),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3874,(R (R (R Z7798 u40 40) u104 104) u108 108),(R u1 Z211 1)⟩,⟨(R u88 Z1165 88),Z4973,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2235,Z5805,Z2235,Z2235⟩,⟨(R Z3097 u28 28),(R (R Z6874 u68 68) u108 108),(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4258 u86 86),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1469 u30 30),Z5107,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2510 49),(R Z6104 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3263 127),Z7032,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z591 u28 28),(R Z4530 u96 96),(R Z591 u28 28),(R Z591 u28 28)⟩,⟨Z1808,(R Z5381 u86 86),Z1808,Z1808⟩,⟨(R u113 Z2731 113),Z6416,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3496,(R (R Z7224 u82 82) u116 116),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z751 79),Z4759,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1960,Z5584,Z1960,Z1960⟩,⟨Z2912,(R (R Z6714 u68 68) u82 82),Z2912,Z2912⟩,⟨Z3684,(R (R Z7472 u40 40) u104 104),Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3703,Z7485,(R u1 Z5 1)⟩,⟨(R u79 Z757 79),(R Z4796 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1971 u104 104),Z5611,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2943 113),(R (R Z6726 u68 68) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3881,Z7806,(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z4980 u96 96),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2241,Z5814,Z2241,Z2241⟩,⟨(R u63 Z3125 63),(R Z6879 u68 68),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4276 u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u94 Z1480 94),(R Z5138 u96 96),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2517 49),Z6120,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3269 63),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4546 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1813,(R Z5389 u86 86),Z1813,Z1813⟩,⟨(R u113 Z2743 113),(R Z6432 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3517,(R Z7256 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3761,(R (R Z7617 u40 40) u104 104),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4858 u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2029,(R Z5709 u96 96),Z2029,Z2029⟩,⟨(R Z2990 u42 42),(R (R Z6754 u68 68) u82 82),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z269,Z4012,(R Z7836 u108 108),Z269⟩,⟨Z1287,Z5016,Z1287,Z1287⟩,⟨(R Z2318 u47 47),(R Z5958 u68 68),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3183,(R (R (R Z6910 u40 40) u82 82) u104 104),Z3183,Z3183⟩⟩,⟨⟨Z462,Z4346,Z462,Z462⟩,⟨Z1553,Z5160,Z1553,Z1553⟩,⟨(R u113 Z2538 113),(R Z6176 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3325,(R (R Z7100 u40 40) u104 104),Z3325,Z3325⟩⟩,⟨⟨Z671,Z4586,Z671,Z671⟩,⟨(R Z1841 u40 40),Z5464,(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨Z2776,Z6562,Z2776,Z2776⟩,⟨Z3572,(R (R (R Z7284 u82 82) u108 108) u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3810,(R (R (R Z7749 u40 40) u104 104) u108 108),(R u65 Z68 65)⟩,⟨Z1025,(R Z4905 u86 86),Z1025,Z1025⟩,⟨(R u106 Z2168 106),(R Z5745 u96 96),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u63 Z3023 63),(R (R (R Z6811 u40 40) u68 68) u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4078 u96 96),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u92 Z1330 92),Z5046,(R u92 Z1330 92),(R u92 Z1330 92)⟩,⟨Z2357,(R (R Z6018 u68 68) u116 116),Z2357,Z2357⟩,⟨(R u94 Z3218 94),Z6945,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨Z512,Z4418,Z512,Z512⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5317 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2594,(R Z6256 u83 83),Z2594,Z2594⟩,⟨Z3397,(R (R (R Z7155 u40 40) u104 104) u116 116),Z3397,Z3397⟩⟩,⟨⟨Z708,Z4688,Z708,Z708⟩,⟨Z1900,(R Z5537 u96 96),Z1900,Z1900⟩,⟨Z2806,Z6626,Z2806,Z2806⟩,⟨Z3619,(R Z7361 u83 83),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z159,Z3848,(R Z7771 u108 108),Z159⟩,⟨(R (R Z1098 u24 24) u30 30),(R Z4949 u86 86),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2191,Z5778,Z2191,Z2191⟩,⟨Z3074,(R (R (R Z6856 u40 40) u68 68) u104 104),Z3074,Z3074⟩⟩,⟨⟨(R u79 Z343 79),Z4142,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z5085 u86 86),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R Z2398 u112 112),(R (R Z6074 u40 40) u104 104),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u127 Z3251 127),(R (R Z7018 u40 40) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4506,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u106 Z1758 106),(R (R Z5367 u86 86) u96 96),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R Z2670 u20 20),(R (R Z6322 u40 40) u104 104),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3458,(R Z7189 u82 82),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z736 15),Z4742,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1934,Z5560,Z1934,Z1934⟩,⟨Z2859,Z6668,Z2859,Z2859⟩,⟨Z3658,Z7447,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3722,(R (R Z7590 u40 40) u104 104),(R u1 Z9 1)⟩,⟨(R u48 (R u15 Z762 15) 48),Z4817,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1975,(R Z5653 u96 96),Z1975,Z1975⟩,⟨(R u113 Z2953 113),(R Z6730 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3895,(R (R (R Z7820 u40 40) u104 104) u116 116),(R u65 Z238 65)⟩,⟨Z1238,Z4993,Z1238,Z1238⟩,⟨Z2250,Z5830,Z2250,Z2250⟩,⟨(R u63 Z3139 63),(R Z6884 u82 82),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4294 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1490,(R Z5145 u96 96),Z1490,Z1490⟩,⟨(R u113 Z2526 113),(R (R Z6142 u40 40) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3273 63),(R Z7053 u83 83),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4560,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1818,(R Z5409 u86 86),Z1818,Z1818⟩,⟨Z2753,Z6442,Z2753,Z2753⟩,⟨Z3528,(R Z7263 u82 82),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z35,Z3765,(R Z7625 u108 108),Z35⟩,⟨(R u113 (R u65 Z856 65) 113),Z4863,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2102,(R Z5715 u96 96),Z2102,Z2102⟩,⟨(R u106 Z2997 106),(R (R (R Z6761 u68 68) u82 82) u116 116),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z273,Z4030,(R (R Z7846 u108 108) u116 116),Z273⟩,⟨Z1298,Z5021,Z1298,Z1298⟩,⟨Z2330,(R (R Z5968 u68 68) u83 83),Z2330,Z2330⟩,⟨(R Z3199 u30 30),(R Z6917 u83 83),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R Z482 u42 42),Z4362,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5170,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2544 49),(R Z6204 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3351,(R Z7132 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z682,Z4602,Z682,Z682⟩,⟨(R (R (R Z1868 u68 68) u108 108) u116 116),Z5476,(R (R (R Z1868 u68 68) u108 108) u116 116),(R (R (R Z1868 u68 68) u108 108) u116 116)⟩,⟨Z2781,Z6572,Z2781,Z2781⟩,⟨Z3579,(R (R Z7291 u82 82) u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3817,(R (R Z7753 u40 40) u104 104),(R u1 Z89 1)⟩,⟨Z1064,Z4912,Z1064,Z1064⟩,⟨(R u106 Z2172 106),Z5755,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3037 63),(R (R Z6815 u68 68) u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z305 15),Z4090,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1361,Z5054,Z1361,Z1361⟩,⟨(R u48 Z2364 48),(R Z6028 u68 68),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u94 Z3223 94),(R Z6968 u116 116),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u15 Z519 15),Z4438,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5331 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2598 49),(R (R (R Z6266 u40 40) u83 83) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3417,(R Z7163 u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u94 Z713 94),Z4706,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1911,Z5542,Z1911,Z1911⟩,⟨(R u63 Z2824 63),(R (R (R Z6634 u40 40) u104 104) u108 108),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3635,(R (R (R Z7379 u40 40) u83 83) u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3860,(R (R (R Z7779 u40 40) u104 104) u116 116),(R Z165 u20 20)⟩,⟨Z1142,Z4957,Z1142,Z1142⟩,⟨Z2204,Z5786,Z2204,Z2204⟩,⟨Z3085,(R (R (R Z6865 u40 40) u68 68) u104 104),Z3085,Z3085⟩⟩,⟨⟨Z353,Z4158,Z353,Z353⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z5091 u96 96),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R u48 Z2467 48),Z6088,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨(R u127 Z3255 127),(R Z7024 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z574,(R Z4514 u96 96),Z574,Z574⟩,⟨Z1788,(R (R Z5372 u86 86) u96 96),Z1788,Z1788⟩,⟨Z2700,Z6334,Z2700,Z2700⟩,⟨Z3465,(R (R Z7197 u82 82) u108 108),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z744 79),Z4748,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1944,Z5572,Z1944,Z1944⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6684 u108 108),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3665,Z7459,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3739,(R Z7600 u108 108),(R u65 Z20 65)⟩,⟨(R u15 Z766 15),Z4824,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z2001 u40 40) u47 47),Z5663,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨Z2961,(R Z6738 u68 68),Z2961,Z2961⟩⟩,⟨⟨Z249,Z3978,(R (R (R Z7825 u40 40) u104 104) u108 108),Z249⟩,⟨Z1260,(R Z5006 u96 96),Z1260,Z1260⟩,⟨(R u48 Z2261 48),Z5856,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u127 Z3153 127),(R (R Z6894 u40 40) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4314,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 Z1536 94),Z5149,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2530 113),Z6154,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3295 127),(R (R Z7063 u83 83) u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4572,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1827,(R Z5420 u96 96),Z1827,Z1827⟩,⟨Z2764,Z6540,Z2764,Z2764⟩,⟨Z3540,(R (R (R Z7272 u40 40) u82 82) u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3773,Z7733,(R u1 Z39 1)⟩,⟨(R Z887 u20 20),Z4868,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u106 Z2110 106),(R Z5720 u96 96),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u106 Z3007 106),(R (R (R Z6774 u68 68) u83 83) u108 108),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z284,(R Z4058 u86 86),(R Z7852 u116 116),Z284⟩,⟨(R u94 (R u92 Z1315 92) 94),Z5027,(R u94 (R u92 Z1315 92) 94),(R u94 (R u92 Z1315 92) 94)⟩,⟨Z2344,(R Z5990 u68 68),Z2344,Z2344⟩,⟨Z3208,(R (R Z6927 u83 83) u108 108),Z3208,Z3208⟩⟩,⟨⟨(R u106 Z489 106),Z4384,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R (R (R Z1627 u24 24) u28 28) u30 30),Z5184,(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R (R Z1627 u24 24) u28 28) u30 30)⟩,⟨(R u49 Z2548 49),(R (R Z6216 u82 82) u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3359,(R (R Z7138 u40 40) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R Z694 u30 30),Z4626,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1873,Z5501,Z1873,Z1873⟩,⟨Z2791,Z6600,Z2791,Z2791⟩,⟨Z3595,(R Z7322 u83 83),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3828,(R (R Z7760 u108 108) u116 116),(R u1 Z100 1)⟩,⟨(R Z1072 u86 86),Z4919,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u106 Z2182 106),Z5760,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3051 127),(R (R (R Z6841 u40 40) u68 68) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z317 15),Z4110,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1366 u28 28),(R Z5074 u86 86),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u106 Z2381 106),(R Z6036 u82 82),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3234 63),(R Z6996 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4468,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1735,(R Z5337 u86 86),Z1735,Z1735⟩,⟨(R u113 Z2632 113),(R Z6280 u83 83),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3434,(R Z7167 u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u94 Z717 94),Z4730,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1922,Z5548,Z1922,Z1922⟩,⟨(R u127 Z2840 127),(R (R (R Z6641 u40 40) u104 104) u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3642,(R (R Z7390 u83 83) u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3866,(R (R Z7788 u108 108) u116 116),(R u1 Z200 1)⟩,⟨Z1155,(R Z4968 u96 96),Z1155,Z1155⟩,⟨Z2229,Z5795,Z2229,Z2229⟩,⟨(R Z3094 u28 28),(R (R Z6869 u68 68) u108 108),(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4182,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1447,(R Z5104 u96 96),Z1447,Z1447⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),Z6098,(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨(R u127 Z3259 127),(R Z7029 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z586 u28 28),(R Z4519 u96 96),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨Z1798,(R Z5377 u86 86),Z1798,Z1798⟩,⟨(R u49 Z2707 49),Z6348,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3491,(R Z7218 u82 82),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z748 79),Z4754,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1956,Z5578,Z1956,Z1956⟩,⟨(R u88 Z2889 88),Z6710,(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3680,(R (R (R Z7469 u40 40) u104 104) u108 108),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3756,(R (R (R Z7613 u40 40) u104 104) u108 108),(R u65 Z24 65)⟩,⟨(R u79 Z786 79),(R Z4850 u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2024 u104 104),Z5685,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2986 u42 42),(R Z6746 u68 68),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z262,Z3998,(R (R Z7829 u40 40) u104 104),Z262⟩,⟨Z1282,(R Z5011 u96 96),Z1282,Z1282⟩,⟨Z2301,Z5867,Z2301,Z2301⟩,⟨(R u127 Z3164 127),(R (R Z6901 u82 82) u83 83),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4330,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R u94 Z1549 94) u96 96),Z5155,(R (R u94 Z1549 94) u96 96),(R (R u94 Z1549 94) u96 96)⟩,⟨(R u113 Z2534 113),Z6164,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3319,(R Z7077 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z658 79),Z4582,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1834,(R Z5454 u96 96),Z1834,Z1834⟩,⟨Z2769,Z6548,Z2769,Z2769⟩,⟨Z3559,(R (R (R Z7276 u40 40) u82 82) u104 104),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3795,(R (R Z7741 u40 40) u104 104),(R u1 Z43 1)⟩,⟨(R Z938 u20 20),Z4892,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u106 Z2116 106),(R Z5729 u96 96),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u106 Z3011 106),(R Z6791 u68 68),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R Z294 u86 86),Z4070,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u94 Z1321 94),Z5034,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R u48 Z2350 48),(R (R (R Z6002 u40 40) u68 68) u104 104),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u94 Z3213 94),Z6937,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u106 Z501 106),Z4402,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1659,Z5191,Z1659,Z1659⟩,⟨(R u113 Z2572 113),(R Z6230 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3380,(R Z7147 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u94 Z703 94),Z4674,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1886,(R Z5532 u96 96),Z1886,Z1886⟩,⟨(R Z2802 u86 86),(R Z6612 u108 108),(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3615,(R Z7330 u83 83),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3832,Z7764,(R u65 Z129 65)⟩,⟨Z1083,(R Z4942 u86 86),Z1083,Z1083⟩,⟨(R (R u106 Z2186 106) u108 108),Z5767,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u127 Z3062 127),(R Z6847 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4126 u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1393 u83 83),(R Z5079 u86 86),(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨(R u106 Z2391 106),Z6052,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R Z7009 u40 40) u104 104),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4478,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u106 Z1752 106),(R (R Z5352 u86 86) u96 96),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2658,Z6300,Z2658,Z2658⟩,⟨Z3452,(R (R Z7179 u82 82) u83 83),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z729 15),Z4738,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1930,Z5554,Z1930,Z1930⟩,⟨(R u127 Z2849 127),(R (R Z6650 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3649,(R (R Z7416 u40 40) u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3875,(R (R Z7799 u40 40) u104 104),(R u1 Z213 1)⟩,⟨(R Z1181 u83 83),Z4974,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R Z2236 u108 108),Z5806,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u92 Z3101 92),(R (R (R Z6875 u68 68) u108 108) u116 116),(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4266 u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1470 u30 30),Z5109,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2511 49),(R Z6108 u83 83),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3265 63),(R Z7034 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u92 Z594 92),(R Z4534 u96 96),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1809,(R Z5384 u86 86),Z1809,Z1809⟩,⟨(R u113 Z2732 113),Z6420,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3498,(R (R (R Z7250 u40 40) u82 82) u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z752 79),(R Z4785 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1967,Z5585,Z1967,Z1967⟩,⟨(R u49 Z2920 49),(R Z6716 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3686,(R (R Z7473 u40 40) u104 104),Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3704,(R Z7486 u116 116),(R u1 Z6 1)⟩,⟨(R u15 Z759 15),(R Z4802 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1972 u104 104),Z5616,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2946 113),(R Z6727 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3883,(R Z7811 u108 108),(R u65 Z232 65)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z4981,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u48 Z2247 48),Z5815,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u63 Z3127 63),(R (R Z6881 u68 68) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4278 u86 86),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u94 Z1481 94),(R Z5139 u96 96),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2518 49),Z6130,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R Z7048 u82 82) u108 108),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4550 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1814,(R Z5405 u86 86),Z1814,Z1814⟩,⟨(R u113 Z2744 113),Z6434,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3519,(R (R (R Z7258 u40 40) u82 82) u104 104),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3762,(R Z7618 u108 108),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4859,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2083,(R Z5711 u96 96),Z2083,Z2083⟩,⟨(R Z2991 u42 42),(R (R Z6755 u68 68) u82 82),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z270,Z4014,(R (R Z7843 u108 108) u116 116),Z270⟩,⟨Z1288,Z5018,Z1288,Z1288⟩,⟨(R Z2319 u47 47),(R Z5960 u68 68),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3185,(R (R Z6912 u82 82) u108 108),Z3185,Z3185⟩⟩,⟨⟨Z471,Z4348,Z471,Z471⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5162,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2540 113),(R Z6184 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3326,(R Z7102 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z676,Z4587,Z676,Z676⟩,⟨(R Z1843 u40 40),Z5467,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2777,Z6564,Z2777,Z2777⟩,⟨Z3574,(R (R Z7285 u82 82) u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3811,(R (R Z7750 u40 40) u104 104),(R u65 Z70 65)⟩,⟨Z1046,Z4907,Z1046,Z1046⟩,⟨(R u106 Z2169 106),(R Z5746 u96 96),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u63 Z3024 63),(R Z6812 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z299 u86 86),Z4082,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u94 Z1333 94),Z5048,(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2358,(R Z6022 u68 68),Z2358,Z2358⟩,⟨(R u94 Z3219 94),Z6961,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u15 Z513 15),Z4420,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5328 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2595 49),(R Z6260 u83 83),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3399,(R (R Z7156 u40 40) u104 104),Z3399,Z3399⟩⟩,⟨⟨(R u94 Z709 94),Z4692,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1901,(R Z5539 u96 96),Z1901,Z1901⟩,⟨(R u63 Z2811 63),Z6628,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3620,(R (R (R Z7370 u40 40) u83 83) u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3849,Z7774,(R Z162 u20 20)⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z4950 u86 86),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2197,Z5780,Z2197,Z2197⟩,⟨Z3079,(R (R Z6858 u68 68) u108 108),Z3079,Z3079⟩⟩,⟨⟨(R u79 Z344 79),(R Z4146 u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5086 u86 86),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6076 u40 40) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3252 127),(R (R (R Z7019 u40 40) u104 104) u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z562,Z4508,Z562,Z562⟩,⟨Z1761,(R (R Z5368 u86 86) u96 96),Z1761,Z1761⟩,⟨(R Z2671 u20 20),(R (R Z6324 u40 40) u104 104),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3460,(R Z7193 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4743,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1941,Z5561,Z1941,Z1941⟩,⟨Z2860,Z6670,Z2860,Z2860⟩,⟨Z3660,(R Z7448 u108 108),Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3724,(R Z7592 u108 108),(R u1 Z12 1)⟩,⟨(R u15 Z763 15),Z4820,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1976 u104 104),(R Z5654 u96 96),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u113 Z2955 113),(R (R Z6731 u68 68) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3934,(R (R Z7822 u40 40) u104 104),(R u65 Z239 65)⟩,⟨Z1247,(R Z5002 u96 96),Z1247,Z1247⟩,⟨Z2252,Z5831,Z2252,Z2252⟩,⟨(R u63 Z3140 63),(R Z6885 u83 83),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4302 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1499,(R Z5146 u96 96),Z1499,Z1499⟩,⟨(R u113 Z2527 113),(R (R Z6144 u40 40) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z7055 u83 83),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4566,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1821,(R Z5411 u86 86),Z1821,Z1821⟩,⟨Z2757,Z6444,Z2757,Z2757⟩,⟨Z3531,(R Z7264 u82 82),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3767,(R Z7626 u108 108),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4865,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2105 u42 42),(R Z5716 u96 96),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u106 Z3001 106),(R (R Z6762 u68 68) u82 82),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z275,Z4038,(R (R Z7847 u108 108) u116 116),Z275⟩,⟨Z1308,Z5023,Z1308,Z1308⟩,⟨Z2339,(R Z5970 u68 68),Z2339,Z2339⟩,⟨(R Z3200 u30 30),(R Z6919 u83 83),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R Z483 u42 42),Z4366,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5178,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2545 49),(R (R (R Z6206 u40 40) u82 82) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3352,(R Z7134 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z684,Z4604,Z684,Z684⟩,⟨(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116),Z5480,(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116),(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116)⟩,⟨Z2782,(R (R Z6576 u40 40) u104 104),Z2782,Z2782⟩,⟨Z3589,(R Z7292 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3823,(R Z7754 u108 108),(R u1 Z90 1)⟩,⟨Z1065,Z4915,Z1065,Z1065⟩,⟨(R u106 Z2179 106),Z5756,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3045 127),(R Z6816 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4098,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1362 u28 28),Z5055,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2373 u42 42),Z6030,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨Z3224,Z6992,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z524 15),Z4448,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1712,(R Z5332 u86 86),Z1712,Z1712⟩,⟨(R u49 Z2607 49),(R (R (R Z6268 u40 40) u83 83) u104 104),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3418,(R (R Z7164 u108 108) u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u94 Z714 94),Z4708,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1918,Z5543,Z1918,Z1918⟩,⟨(R u63 Z2826 63),(R (R (R Z6636 u40 40) u104 104) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3637,(R (R (R (R Z7380 u40 40) u83 83) u104 104) u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3861,(R (R Z7780 u40 40) u104 104),(R Z166 u20 20)⟩,⟨(R Z1150 u24 24),Z4960,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2211 u47 47),Z5787,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3088,(R (R (R (R Z6866 u40 40) u68 68) u104 104) u116 116),Z3088,Z3088⟩⟩,⟨⟨Z354,Z4168,Z354,Z354⟩,⟨(R u92 Z1436 92),Z5092,(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨(R u48 (R (R Z2475 u40 40) u47 47) 48),(R Z6090 u116 116),(R u48 (R (R Z2475 u40 40) u47 47) 48),(R u48 (R (R Z2475 u40 40) u47 47) 48)⟩,⟨(R u127 Z3256 127),Z7025,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z576,(R Z4516 u96 96),Z576,Z576⟩,⟨Z1789,(R Z5373 u86 86),Z1789,Z1789⟩,⟨(R u49 Z2701 49),Z6336,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3467,(R (R Z7199 u82 82) u116 116),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z745 79),Z4749,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1948 u40 40),Z5574,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6688 u108 108),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3666,(R (R Z7461 u40 40) u104 104),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3745,(R Z7602 u116 116),(R u65 Z21 65)⟩,⟨(R u48 (R u15 Z767 15) 48),(R Z4838 u96 96),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R (R Z2002 u40 40) u47 47),Z5669,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨Z2965,(R (R (R Z6741 u40 40) u68 68) u104 104),Z2965,Z2965⟩⟩,⟨⟨Z250,(R Z3986 u86 86),(R (R (R Z7826 u40 40) u104 104) u108 108),Z250⟩,⟨Z1273,(R Z5007 u96 96),Z1273,Z1273⟩,⟨Z2262,Z5860,Z2262,Z2262⟩,⟨(R u127 Z3154 127),(R Z6896 u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4318,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 Z1545 94),Z5151,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u113 Z2531 113),Z6156,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R (R Z3316 u96 96) u112 112),(R (R Z7065 u83 83) u116 116),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨(R u79 Z648 79),Z4578,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1828,Z5422,Z1828,Z1828⟩,⟨Z2766,(R (R Z6541 u40 40) u104 104),Z2766,Z2766⟩,⟨Z3542,(R (R (R (R Z7273 u40 40) u82 82) u104 104) u108 108),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3774,(R (R Z7734 u40 40) u104 104),(R u1 Z40 1)⟩,⟨(R Z888 u20 20),Z4871,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u106 Z2112 106),(R Z5722 u96 96),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u106 Z3008 106),(R Z6783 u68 68),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z286,(R Z4060 u86 86),Z286,Z286⟩,⟨(R u92 Z1317 92),Z5028,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2345,(R Z5992 u68 68),Z2345,Z2345⟩,⟨(R u94 Z3210 94),(R Z6930 u83 83),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u106 Z492 106),Z4386,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R (R Z1629 u28 28) u30 30),Z5185,(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R u49 Z2549 49),(R Z6220 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3372,Z7143,Z3372,Z3372⟩⟩,⟨⟨(R Z695 u30 30),Z4630,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1874,(R Z5510 u96 96),Z1874,Z1874⟩,⟨Z2793,(R (R Z6602 u40 40) u104 104),Z2793,Z2793⟩,⟨Z3596,(R (R (R Z7325 u40 40) u83 83) u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3829,(R Z7761 u108 108),(R u1 Z102 1)⟩,⟨(R Z1074 u86 86),Z4920,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R u106 Z2183 106) u108 108),Z5762,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u127 Z3056 127),(R (R Z6843 u68 68) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4114,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u92 Z1370 92),(R Z5075 u86 86),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2382,(R Z6040 u83 83),Z2382,Z2382⟩,⟨(R u63 Z3237 63),(R Z6998 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4470 u96 96),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1736 u42 42),(R Z5338 u86 86),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2634 113),(R Z6288 u83 83),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3437,(R Z7170 u116 116),Z3437,Z3437⟩⟩,⟨⟨Z719,Z4733,Z719,Z719⟩,⟨Z1923,Z5549,Z1923,Z1923⟩,⟨(R u127 Z2841 127),(R (R (R Z6642 u40 40) u104 104) u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3644,(R (R Z7391 u83 83) u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3868,(R Z7790 u108 108),(R u1 Z201 1)⟩,⟨(R u88 Z1158 88),Z4969,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2230,Z5802,Z2230,Z2230⟩,⟨(R Z3095 u28 28),(R (R Z6871 u68 68) u116 116),(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4186,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1465,Z5105,Z1465,Z1465⟩,⟨(R u48 (R (R Z2479 u40 40) u47 47) 48),Z6100,(R u48 (R (R Z2479 u40 40) u47 47) 48),(R u48 (R (R Z2479 u40 40) u47 47) 48)⟩,⟨(R u127 Z3260 127),(R Z7030 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z588 u28 28),(R Z4520 u96 96),(R Z588 u28 28),(R Z588 u28 28)⟩,⟨Z1799,(R Z5379 u86 86),Z1799,Z1799⟩,⟨(R u49 Z2719 49),Z6410,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3493,(R (R (R Z7220 u40 40) u82 82) u104 104),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z749 79),(R Z4757 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1957,Z5579,Z1957,Z1957⟩,⟨(R u88 Z2900 88),Z6712,(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3682,(R (R Z7470 u40 40) u104 104),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3758,(R (R Z7614 u40 40) u104 104),(R u65 Z25 65)⟩,⟨(R u79 Z789 79),(R Z4851 u96 96),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z2025 u104 104),Z5693,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2987,(R Z6747 u68 68),Z2987,Z2987⟩⟩,⟨⟨Z263,Z4002,(R (R (R Z7830 u40 40) u104 104) u116 116),Z263⟩,⟨Z1283,Z5012,Z1283,Z1283⟩,⟨Z2303,Z5868,Z2303,Z2303⟩,⟨(R u127 Z3165 127),(R Z6902 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4332,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R u94 (R Z1550 u86 86) 94) u96 96),Z5156,(R (R u94 (R Z1550 u86 86) 94) u96 96),(R (R u94 (R Z1550 u86 86) 94) u96 96)⟩,⟨(R u113 Z2535 113),Z6166,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3320,(R Z7079 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z659 79),Z4583,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1838,(R Z5455 u96 96),Z1838,Z1838⟩,⟨Z2773,(R Z6552 u108 108),Z2773,Z2773⟩,⟨Z3561,(R (R (R Z7277 u40 40) u82 82) u104 104),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3797,Z7742,(R u1 Z44 1)⟩,⟨(R Z940 u20 20),Z4897,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2125,(R Z5730 u96 96),Z2125,Z2125⟩,⟨Z3013,(R Z6792 u68 68),Z3013,Z3013⟩⟩,⟨⟨Z295,Z4072,Z295,Z295⟩,⟨Z1324,Z5035,Z1324,Z1324⟩,⟨(R u48 Z2351 48),(R (R (R Z6004 u40 40) u68 68) u104 104),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3214,(R (R Z6939 u40 40) u104 104),Z3214,Z3214⟩⟩,⟨⟨(R u106 Z503 106),Z4410,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5192,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2573 113),(R Z6232 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3392,(R (R Z7152 u40 40) u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u94 Z705 94),Z4676,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1894,(R Z5533 u96 96),Z1894,Z1894⟩,⟨(R Z2803 u86 86),Z6616,(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3616,(R (R (R Z7355 u40 40) u83 83) u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3842,(R Z7766 u116 116),(R (R Z139 u68 68) u83 83)⟩,⟨Z1086,(R Z4943 u86 86),Z1086,Z1086⟩,⟨(R u106 Z2187 106),Z5774,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 Z3063 127),(R (R (R Z6849 u40 40) u68 68) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4127 u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z5080 u86 86),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R u106 Z2392 106),Z6062,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u127 Z3248 127),Z7010,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4490,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u106 Z1753 106),(R (R Z5363 u86 86) u96 96),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2664,Z6310,Z2664,Z2664⟩,⟨Z3454,(R (R (R (R Z7181 u40 40) u82 82) u83 83) u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z731 15),Z4739,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1931,Z5556,Z1931,Z1931⟩,⟨(R u127 Z2850 127),(R (R Z6652 u40 40) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3651,Z7419,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3878,(R (R (R Z7800 u40 40) u104 104) u116 116),(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4976,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z2237 u108 108),Z5808,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u92 Z3110 92),(R (R Z6876 u68 68) u108 108),(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4270 u86 86) u96 96),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R Z1471 u30 30),Z5110,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2514 49),Z6110,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3266 63),(R Z7035 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u92 Z603 92),(R Z4541 u96 96),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1810,(R Z5385 u86 86),Z1810,Z1810⟩,⟨(R u113 Z2733 113),(R (R Z6422 u40 40) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3500,(R (R Z7252 u82 82) u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4788 u86 86) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1968,Z5586,Z1968,Z1968⟩,⟨(R u49 Z2921 49),(R Z6718 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3688,(R Z7479 u108 108),Z3688,Z3688⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33491 ok33491)
