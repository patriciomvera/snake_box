import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s34491 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249018081) (lf 8707908135768241799218) (lf 57349)) (node (lf 8117414157133615939724) (lf 7084333429808762830864) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 178127595151426) (lf 131954281152576) (lf 178127595151426) (lf 178127595151426)) (node (lf 15503777959) (lf 122608834707526) (lf 15503777959) (lf 15503777959))) (node (node (lf 1122439) (lf 3506487) (lf 1099008059235991632) (lf 1122439)) (node (lf 1908903) (lf 1134990677302935576) (lf 1908903) (lf 1908903)) (node (lf 129757137682628) (lf 860280996443275272) (lf 129757137682628) (lf 129757137682628)) (node (lf 7449960495) (lf 6124949611188743929864) (lf 7449960495) (lf 7449960495))) (node (node (lf 1140957193) (lf 3490145) (lf 1140957193) (lf 1140957193)) (node (lf 102816619585683) (lf 117658213859356) (lf 102816619585683) (lf 102816619585683)) (node (lf 9076798002144061571270) (lf 1004410478975811604) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986667575) (lf 9002812825677532119052) (lf 7986667575) (lf 7986667575))) (node (node (lf 31337759285257) (lf 107214061027372) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001394393267) (lf 1117015860944044076) (lf 138001394393267) (lf 138001394393267)) (node (lf 70925010313305) (lf 1004421476105519154) (lf 70925010313305) (lf 70925010313305)) (node (lf 68727329235005) (lf 9002920916466635718676) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1597579) (lf 3211529) (lf 7969885253729721565240) (lf 1597579)) (node (lf 1269911) (lf 8264979093723850162192) (lf 1269911) (lf 1269911)) (node (lf 15503843527) (lf 8043744299713359953998) (lf 15503843527) (lf 15503843527)) (node (lf 136905372803301) (lf 1004423676739420234) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5033385995) (lf 3227973) (lf 5033385995) (lf 5033385995)) (node (lf 102816082649227) (lf 113259898847256) (lf 102816082649227) (lf 102816082649227)) (node (lf 131405532717255) (lf 1004421473286946824) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584194665) (lf 6789167505832317108232) (lf 7584194665) (lf 7584194665))) (node (node (lf 3422724115) (lf 3244397) (lf 3422724115) (lf 3422724115)) (node (lf 7852204053) (lf 927837185984806956) (lf 7852204053) (lf 7852204053)) (node (lf 16711885015) (lf 1004396186532397094) (lf 16711885015) (lf 16711885015)) (node (lf 66528305946681) (lf 8560172032700990390284) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 119309428072601) (lf 1080971125167358006) (lf 119309428072601) (lf 119309428072601)) (node (lf 8389107771) (lf 8265006131814288850990) (lf 8389107771) (lf 8389107771)) (node (lf 942183) (lf 122607895183416) (lf 942183) (lf 942183)) (node (lf 141304224522429) (lf 8707691956389057855526) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1220741) (lf 3522841) (lf 8707908139066776682552) (lf 1220741)) (node (lf 6509830169) (lf 123154966773776) (lf 6509830169) (lf 6509830169)) (node (lf 127557845958852) (lf 123159932829786) (lf 127557845958852) (lf 127557845958852)) (node (lf 7449960491) (lf 127558314950736) (lf 7449960491) (lf 7449960491))) (node (node (lf 9887652997285959254020) (lf 3408207) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11068532865973856059404) (lf 9298167903037351002136) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1728595) (lf 860288693293219852) (lf 1728595) (lf 1728595)) (node (lf 7852679219) (lf 8707745983091911983112) (lf 7852679219) (lf 7852679219))) (node (node (lf 1677893651) (lf 3539321) (lf 1677893651) (lf 1677893651)) (node (lf 9076653869361651925142) (lf 864793387331960876) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733439179) (lf 1044957720237375526) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905641238745) (lf 9002758786880050085908) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12550643867) (lf 7084234350616960499728) (lf 12550643867) (lf 12550643867)) (node (lf 139101174472861) (lf 9298167915131978907694) (lf 139101174472861) (lf 139101174472861)) (node (lf 1089999768121016514) (lf 122608163618876) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 974943) (lf 6936777505910978658346) (lf 974943) (lf 974943)))) (node (node (node (lf 11208417415) (lf 3162411) (lf 8707908141265799938108) (lf 11208417415)) (node (lf 417827) (lf 7084252369413516525592) (lf 417827) (lf 417827)) (node (lf 15772278987) (lf 9150593986731289870426) (lf 15772278987) (lf 15772278987)) (node (lf 13429734148749317144620) (lf 1098997064119607384) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9731956875) (lf 3490135) (lf 9731956875) (lf 9731956875)) (node (lf 7583686701) (lf 8264925057125391384604) (lf 7583686701) (lf 7583686701)) (node (lf 8929206034056095482002) (lf 1044940126306500620) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389599349) (lf 8559955859918876213260) (lf 8389599349) (lf 8389599349))) (node (node (lf 5838921751) (lf 878285499884830736) (lf 5838921751) (lf 5838921751)) (node (lf 136902151184567) (lf 1008919572671741996) (lf 136902151184567) (lf 136902151184567)) (node (lf 16980386013) (lf 122606955659306) (lf 16980386013) (lf 16980386013)) (node (lf 16980599027) (lf 7969822183543728963604) (lf 16980599027) (lf 16980599027))) (node (node (lf 85837127663781805736280084) (lf 9150287701274697891856) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 106115557171361) (lf 105565599039546) (lf 106115557171361) (lf 106115557171361)) (node (lf 2007269) (lf 1004421477313478724) (lf 2007269) (lf 2007269)) (node (lf 9445859000902036996286) (lf 1062942977796210730) (lf 9445859000902036996286) (lf 9445859000902036996286))))) (node (node (node (node (lf 548869) (lf 17248821441) (lf 7748479288848530505784) (lf 548869)) (node (lf 270359) (lf 8264925050528321617936) (lf 270359) (lf 270359)) (node (lf 1459221259480481796) (lf 8855401031261475225664) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 66528037642341) (lf 1044943978019749958) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10268844169) (lf 3440955) (lf 9003074085033454960744) (lf 10268844169)) (node (lf 1515657) (lf 8855220865286147522584) (lf 1515657) (lf 1515657)) (node (lf 1062970471896088716) (lf 1004403881100640264) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16175194319) (lf 7231754255613330292744) (lf 16175194319) (lf 16175194319))) (node (node (lf 44532435656713) (lf 3195235) (lf 44532435656713) (lf 44532435656713)) (node (lf 133053390700723) (lf 136349911810076) (lf 133053390700723) (lf 133053390700723)) (node (lf 9076798001593970114710) (lf 122605479264276) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130743) (lf 7748461250260765179916) (lf 16712130743) (lf 16712130743))) (node (node (lf 84626873552489231146975240) (lf 360483) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 7010609527555859234970) (lf 1135043453861691436) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 106390194929471084095537184) (lf 1062972119552196658) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 114852675792889672121417788) (lf 1062930883168305172) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 872488965) (lf 3178765) (lf 990893079265935416) (lf 872488965)) (node (lf 1237135) (lf 8265006115321614434320) (lf 1237135) (lf 1237135)) (node (lf 127008023109831) (lf 8855419053356566134862) (lf 127008023109831) (lf 127008023109831)) (node (lf 16712016101) (lf 1062960569982378058) (lf 16712016101) (lf 16712016101))) (node (node (lf 11476770955) (lf 3162439) (lf 11476770955) (lf 11476770955)) (node (lf 128654538793098) (lf 119856968712216) (lf 128654538793098) (lf 128654538793098)) (node (lf 999912930287337614) (lf 1062954524547579912) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8657969257) (lf 6789203534629336137736) (lf 8657969257) (lf 8657969257))) (node (node (lf 5570453523) (lf 3441009) (lf 5570453523) (lf 5570453523)) (node (lf 1387172460931514388) (lf 1116988373152940076) (lf 1387172460931514388) (lf 1387172460931514388)) (node (lf 16711884953) (lf 1004403883113906214) (lf 16711884953) (lf 16711884953)) (node (lf 113643749955258445950943288) (lf 945832893065330700) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 7969822190145161576596) (lf 1080977173353726030) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4362575901) (lf 113261375242286) (lf 4362575901) (lf 4362575901)) (node (lf 876579) (lf 1004423675531460664) (lf 876579) (lf 876579)) (node (lf 139104127525053) (lf 7969840207837843128358) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1543577607) (lf 3440925) (lf 8560172059089269456956) (lf 1543577607)) (node (lf 10805813401) (lf 8855401004873196158992) (lf 10805813401) (lf 10805813401)) (node (lf 127557845958792) (lf 131956428636256) (lf 127557845958792) (lf 127557845958792)) (node (lf 16846266603) (lf 134148203995216) (lf 16846266603) (lf 16846266603))) (node (node (lf 10537246859) (lf 3539279) (lf 10537246859) (lf 10537246859)) (node (lf 25841409253391) (lf 819740897712635932) (lf 25841409253391) (lf 25841409253391)) (node (lf 12470512453668972421186) (lf 882782499154460684) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 7718199347) (lf 1062924286098538504) (lf 7718199347) (lf 7718199347))) (node (node (lf 86321931657363) (lf 3375485) (lf 86321931657363) (lf 86321931657363)) (node (lf 4362543159) (lf 1135009369000722476) (lf 4362543159) (lf 4362543159)) (node (lf 1810525) (lf 1098969576328912934) (lf 1810525) (lf 1810525)) (node (lf 9445854497302812360920) (lf 9002776801278559600660) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12550627467) (lf 8264825971336519286800) (lf 12550627467) (lf 12550627467)) (node (lf 138551351550108) (lf 105565330604086) (lf 138551351550108) (lf 138551351550108)) (node (lf 7047258181) (lf 1044940129527726140) (lf 7047258181) (lf 7047258181)) (node (lf 2105583) (lf 7748461266753439596586) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1122313) (lf 3178801) (lf 990899676335702084) (lf 1122313)) (node (lf 10847144912193109418018) (lf 8855139800492854706200) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 129207314800843) (lf 9298276037806919712880) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104396091627) (lf 1062972122370768988) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11745222795) (lf 3277145) (lf 11745222795) (lf 11745222795)) (node (lf 4362444817) (lf 102265050841116) (lf 4362444817) (lf 4362444817)) (node (lf 48934106587159) (lf 1062972117002059788) (lf 48934106587159) (lf 48934106587159)) (node (lf 139104933028069) (lf 6789149493632830849036) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14429659287) (lf 878301992559493136) (lf 14429659287) (lf 14429659287)) (node (lf 12953526425) (lf 14362001452) (lf 12953526425) (lf 12953526425)) (node (lf 1135030266232520860) (lf 1044940128319766570) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16846315739) (lf 9002839851673342902292) (lf 16846315739) (lf 16846315739))) (node (node (lf 103914386186389) (lf 837748699420786704) (lf 103914386186389) (lf 103914386186389)) (node (lf 9445602264933595545760) (lf 119859250413626) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7986815079) (lf 1044942872669577284) (lf 7986815079) (lf 7986815079)) (node (lf 8658067553) (lf 6936804531906789441586) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195139) (lf 8707709980683172020280) (lf 77978150488493595035746308)) (node (lf 778267) (lf 7084369458605781860368) (lf 778267) (lf 778267)) (node (lf 56630687948871) (lf 9298239982621621616704) (lf 56630687948871) (lf 56630687948871)) (node (lf 1621361843598311524) (lf 1062972120894373958) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 1138699) (lf 3375425) (lf 1138699) (lf 1138699)) (node (lf 127555698213000) (lf 8855256894083166552088) (lf 127555698213000) (lf 127555698213000)) (node (lf 61028331806795) (lf 891817738707189768) (lf 61028331806795) (lf 61028331806795)) (node (lf 16040911055) (lf 8707493781512778776584) (lf 16040911055) (lf 16040911055))) (node (node (lf 720655664502898824) (lf 3178857) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 4094107699) (lf 8855446047466539712540) (lf 4094107699) (lf 4094107699)) (node (lf 66526426882073) (lf 1044957719029415956) (lf 66526426882073) (lf 66526426882073)) (node (lf 16577781943) (lf 8707691942095406694412) (lf 16577781943) (lf 16577781943))) (node (node (lf 84628054252200188107194376) (lf 123151745122339) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 9224227823600260169882) (lf 8264961095818015064110) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1013431976714764448) (lf 846777891391242296) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 139105067245757) (lf 8707908119275567382548) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 4630618117) (lf 3326221) (lf 7969939296925250109496) (lf 4630618117)) (node (lf 8191210140627507527822) (lf 113259361976336) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13356277897) (lf 9298167932724164952142) (lf 13356277897) (lf 13356277897)) (node (lf 1974505) (lf 115455096930384) (lf 1974505) (lf 1974505))) (node (node (lf 11476885643) (lf 3293511) (lf 11476885643) (lf 11476885643)) (node (lf 3020251149) (lf 138548666662936) (lf 3020251149) (lf 3020251149)) (node (lf 62128917192783) (lf 1099000913752653832) (lf 62128917192783) (lf 62128917192783)) (node (lf 1153054011731837160) (lf 8707691939896383438856) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14161191059) (lf 3277173) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 927841584031383596) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 67626206978131) (lf 1004410480183771174) (lf 67626206978131) (lf 67626206978131)) (node (lf 113643749955257345633878072) (lf 1062926485121794060) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1269787) (lf 15033983072) (lf 1269787) (lf 1269787)) (node (lf 68723839311901) (lf 123156980039726) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892581) (lf 1062972119954849848) (lf 1892581) (lf 1892581)) (node (lf 9445872513899808129212) (lf 882796791798988838) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4764917767) (lf 3408159) (lf 8707773033276978577468) (lf 4764917767)) (node (lf 10805780625) (lf 8855419019271705673744) (lf 10805780625) (lf 10805780625)) (node (lf 50033081278475) (lf 138554572243056) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943787) (lf 1062964968028889170) (lf 16040943787) (lf 16040943787))) (node (node (lf 10537246853) (lf 3260753) (lf 10537246853) (lf 10537246853)) (node (lf 131403384938639) (lf 10469343260) (lf 131403384938639) (lf 131403384938639)) (node (lf 102158438020456222074355730) (lf 909832137485139980) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16443662515) (lf 9003056017858387312648) (lf 16443662515) (lf 16443662515))) (node (node (lf 85772108734610) (lf 3506557) (lf 85772108734610) (lf 85772108734610)) (node (lf 66524816023607) (lf 981890277923356716) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725987057693) (lf 882810541734133802) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445854497302006923448) (lf 8560090972305744085012) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 51129237069837) (lf 702640709660016656) (lf 51129237069837) (lf 51129237069837)) (node (lf 516143) (lf 117659958689846) (lf 516143) (lf 516143)) (node (lf 15906709733) (lf 891820491177246788) (lf 15906709733) (lf 15906709733)) (node (lf 2056431) (lf 7231970447087142141994) (lf 2056431) (lf 2056431)))) (node (node (node (lf 9739988966106397196292) (lf 3326257) (lf 8707908145663846449220) (lf 9739988966106397196292)) (node (lf 12282355879) (lf 864774695634173976) (lf 12282355879) (lf 12282355879)) (node (lf 13624713357) (lf 122608834625599) (lf 13624713357) (lf 13624713357)) (node (lf 16175177957) (lf 1062977070374420584) (lf 16175177957) (lf 16175177957))) (node (node (lf 13892968591) (lf 3178845) (lf 13892968591) (lf 13892968591)) (node (lf 1369129474180087824) (lf 105563585773596) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 103366625961301253300994070) (lf 860278798225293332) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136355885498596) (lf 9002758782482003574796) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 14429642887) (lf 1080943082922860560) (lf 14429642887) (lf 14429642887)) (node (lf 1116998273120780440) (lf 16643981356) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 778327) (lf 1098971775352168490) (lf 778327) (lf 778327)) (node (lf 16846119099) (lf 846758099175309332) (lf 16846119099) (lf 16846119099))) (node (node (lf 103914654638221) (lf 963849490866208784) (lf 103914654638221) (lf 103914654638221)) (node (lf 581699) (lf 8855446063959214129210) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 1062972120760156228) (lf 6912794663) (lf 6912794663)) (node (lf 8658034753) (lf 846774591849726002) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 8117450199120411656248) (lf 1597573)) (node (lf 1319063) (lf 8855256889685120040976) (lf 1319063) (lf 1319063)) (node (lf 12027664488512300269574) (lf 123159127523406) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175145191) (lf 111057050402890) (lf 16175145191) (lf 16175145191))) (node (node (lf 5033271307) (lf 3522881) (lf 5033271307) (lf 5033271307)) (node (lf 90067113590792198824411146) (lf 8265006119719660945432) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100949364644900102929465414) (lf 105012487913480) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1974385) (lf 666607517010395144) (lf 1974385) (lf 1974385))) (node (node (lf 87970662170760) (lf 3309929) (lf 87970662170760) (lf 87970662170760)) (node (lf 7852236851) (lf 9298239962830412316700) (lf 7852236851) (lf 7852236851)) (node (lf 12691900407449987498008) (lf 1062972117538930708) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 66528440393833) (lf 8560136003903971360780) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 119307817394325) (lf 136352529055788) (lf 119307817394325) (lf 119307817394325)) (node (lf 35738222026781) (lf 8264979110216524578862) (lf 35738222026781) (lf 35738222026781)) (node (lf 843877) (lf 891817741928415288) (lf 843877) (lf 843877)) (node (lf 141304224719085) (lf 8707628905994274553894) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1122437) (lf 3375385) (lf 9002983986652628320312) (lf 1122437)) (node (lf 4362346525) (lf 9150512881256066826256) (lf 4362346525) (lf 4362346525)) (node (lf 15638143173) (lf 123159664394326) (lf 15638143173) (lf 15638143173)) (node (lf 8255283307) (lf 120952655151184) (lf 8255283307) (lf 8255283307))) (node (node (lf 80999653353768227677749252) (lf 3244363) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4094009357) (lf 8855419023669752184856) (lf 4094009357) (lf 4094009357)) (node (lf 1513271053890756686) (lf 1004393985764278284) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 140753663525096) (lf 8560136001704948105224) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 14161240211) (lf 3408249) (lf 14161240211) (lf 14161240211)) (node (lf 101717107859607) (lf 1008906378532012076) (lf 101717107859607) (lf 101717107859607)) (node (lf 50033349713947) (lf 1004418176765280294) (lf 50033349713947) (lf 50033349713947)) (node (lf 136905775325369) (lf 9003074034455920082956) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6107389979) (lf 5756068777307456864272) (lf 6107389979) (lf 6107389979)) (node (lf 68723570745373) (lf 8855401021365870575662) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925351) (lf 1004410481660166204) (lf 1925351) (lf 1925351)) (node (lf 1056887) (lf 1098969576328790054) (lf 1056887) (lf 1056887)))) (node (node (node (lf 11208302727) (lf 3162407) (lf 1098981670956695612) (lf 11208302727)) (node (lf 15100813457) (lf 9150666003643397701648) (lf 15100813457) (lf 15100813457)) (node (lf 12175328513094792527882) (lf 9150566962934502342742) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1941613) (lf 1004423677678944344) (lf 1941613) (lf 1941613))) (node (node (lf 5301739535) (lf 3227987) (lf 5301739535) (lf 5301739535)) (node (lf 1071961176664227982) (lf 1116978477548273692) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1089990970954113218) (lf 122604942393356) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9224480056519836713138) (lf 6789068428839538032652) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237015) (lf 3441023) (lf 1237015) (lf 1237015)) (node (lf 8120639513) (lf 1135012667535654956) (lf 8120639513) (lf 8120639513)) (node (lf 15101305051) (lf 909832139498405930) (lf 15101305051) (lf 15101305051)) (node (lf 8389615675) (lf 7305739396888977145876) (lf 8389615675) (lf 8389615675))) (node (node (lf 51129237020685) (lf 7600761199080276983824) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564847) (lf 136351656640566) (lf 1564847) (lf 1564847)) (node (lf 16443613413) (lf 1004413780731969604) (lf 16443613413) (lf 16443613413)) (node (lf 2023647) (lf 9002857878166480322602) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1188963496839159812) (lf 3506485) (lf 1062968266563715152) (lf 1188963496839159812)) (node (lf 15503646887) (lf 981868287690637336) (lf 15503646887) (lf 15503646887)) (node (lf 15906611397) (lf 1004379691844468744) (lf 15906611397) (lf 15906611397)) (node (lf 1957999) (lf 1099008064269221996) (lf 1957999) (lf 1957999))) (node (node (lf 1140973581) (lf 3375457) (lf 1140973581) (lf 1140973581)) (node (lf 1369155863667114000) (lf 113260167282716) (lf 1369155863667114000) (lf 1369155863667114000)) (node (lf 135804250415315) (lf 828743699524943892) (lf 135804250415315) (lf 135804250415315)) (node (lf 8121147495) (lf 8560054939110678544396) (lf 8121147495) (lf 8121147495))) (node (node (lf 13745439023113) (lf 1116999919636250640) (lf 13745439023113) (lf 13745439023113)) (node (lf 94902964506261946789871642) (lf 1008926169741606956) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1827031) (lf 1004406082942500914) (lf 1827031) (lf 1827031)) (node (lf 70926889558125) (lf 882786896194338836) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 121508719730829) (lf 1116971880478507024) (lf 121508719730829) (lf 121508719730829)) (node (lf 1630403) (lf 8855365002464456196160) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 909835989198389318) (lf 16040911047) (lf 16040911047)) (node (lf 17249050865) (lf 8560172053591711318066) (lf 17249050865) (lf 17249050865)))))) (node (node (node (node (node (lf 90117) (lf 17249018049) (lf 7231970454783723536440) (lf 90117)) (node (lf 8117414155484147122316) (lf 95667175669776) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 178125514752004) (lf 136352327729216) (lf 178125514752004) (lf 178125514752004)) (node (lf 9076870068535266164902) (lf 1004418178912763974) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9731907717) (lf 3522871) (lf 8707908156658962727000) (lf 9731907717)) (node (lf 12416508041) (lf 6715398552731947221016) (lf 12416508041) (lf 12416508041)) (node (lf 120959836651660) (lf 1004396184519131144) (lf 120959836651660) (lf 120959836651660)) (node (lf 7449731119) (lf 6272523563778688778248) (lf 7449731119) (lf 7449731119))) (node (node (lf 44531361882121) (lf 3514795) (lf 44531361882121) (lf 44531361882121)) (node (lf 133603213631667) (lf 119857237147676) (lf 133603213631667) (lf 133603213631667)) (node (lf 8191327264458147414166) (lf 1004411578487455764) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130803) (lf 6936804511016068513804) (lf 16712130803) (lf 16712130803))) (node (node (lf 48929945329673) (lf 107214597963820) (lf 48929945329673) (lf 48929945329673)) (node (lf 103916399583387) (lf 1135030259721961516) (lf 103916399583387) (lf 103916399583387)) (node (lf 70925010313297) (lf 1004423675128807474) (lf 70925010313297) (lf 70925010313297)) (node (lf 68726792364093) (lf 972858889278717972) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1597587) (lf 3227913) (lf 9002902921859335503928) (lf 1597587)) (node (lf 1269903) (lf 8855274904083629555728) (lf 1269903) (lf 1269903)) (node (lf 13893165191) (lf 8265105228598277226574) (lf 13893165191) (lf 13893165191)) (node (lf 16175145189) (lf 1044946177043005514) (lf 16175145189) (lf 16175145189))) (node (node (lf 5033517067) (lf 3260741) (lf 5033517067) (lf 5033517067)) (node (lf 129205167055019) (lf 8855364980474223640600) (lf 129205167055019) (lf 129205167055019)) (node (lf 113813078204559) (lf 1004423672310235144) (lf 113813078204559) (lf 113813078204559)) (node (lf 70926084186193) (lf 6936741458422261956616) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 5570207763) (lf 3309933) (lf 5570207763) (lf 5570207763)) (node (lf 7852236821) (lf 11677319212) (lf 7852236821) (lf 7852236821)) (node (lf 14564384921) (lf 860285396503117862) (lf 14564384921) (lf 14564384921)) (node (lf 70926621024345) (lf 8707745985290935238668) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 119309428007049) (lf 1080971125838446656) (lf 119309428007049) (lf 119309428007049)) (node (lf 33539064438813) (lf 8855301942174068244526) (lf 33539064438813) (lf 33539064438813)) (node (lf 843843) (lf 1004418177973239864) (lf 843843) (lf 843843)) (node (lf 139104664527069) (lf 7231970444888118886438) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 13221666949) (lf 3244315) (lf 9003056044246666379320) (lf 13221666949)) (node (lf 4362346513) (lf 131951059927056) (lf 4362346513) (lf 4362346513)) (node (lf 118760544960648) (lf 131956025983066) (lf 118760544960648) (lf 118760544960648)) (node (lf 8255266891) (lf 129755190755408) (lf 8255266891) (lf 8255266891))) (node (node (lf 9887652997286160605188) (lf 3440975) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1433647) (lf 9150666008041444212760) (lf 1433647) (lf 1433647)) (node (lf 63228026216531) (lf 1004403881369075724) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986896979) (lf 972852292208951304) (lf 7986896979) (lf 7986896979))) (node (node (lf 1946361877) (lf 3187075) (lf 1946361877) (lf 1946361877)) (node (lf 9076653869361651826838) (lf 12482723884) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029675162) (lf 1062954526560845862) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905641238713) (lf 6789167512429386874900) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14698127515) (lf 83572547584016) (lf 14698127515) (lf 14698127515)) (node (lf 105565801365660) (lf 9150666020136072118318) (lf 105565801365660) (lf 105565801365660)) (node (lf 1876069) (lf 1004418178241675324) (lf 1876069) (lf 1876069)) (node (lf 115457138689183988937637950) (lf 6936804527508742930474) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13355901063) (lf 3309867) (lf 9003056046445689634876) (lf 13355901063)) (node (lf 1876101) (lf 85772107743256) (lf 1876101) (lf 1876101)) (node (lf 13893197963) (lf 9298239996915272777818) (lf 13893197963) (lf 13893197963)) (node (lf 13429788193594314407980) (lf 1099000919121363032) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 9731956871) (lf 3539287) (lf 9731956871) (lf 9731956871)) (node (lf 4362461201) (lf 8855220867485170778140) (lf 4362461201) (lf 4362461201)) (node (lf 1761367) (lf 1044957718492545036) (lf 1761367) (lf 1761367)) (node (lf 8121131109) (lf 8707529812508821061644) (lf 8121131109) (lf 8121131109))) (node (node (lf 10268893331) (lf 79167790276624) (lf 10268893331) (lf 10268893331)) (node (lf 12416639129) (lf 1080977167783411756) (lf 12416639129) (lf 12416639129)) (node (lf 15101304989) (lf 1004418177033715754) (lf 15101304989) (lf 15101304989)) (node (lf 16980599019) (lf 8117396136133673811988) (lf 16980599019) (lf 16980599019))) (node (node (lf 85837127663781805736280076) (lf 9297861653864642740240) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 141300197728441) (lf 8265006138411358617658) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876165) (lf 990899676537126980) (lf 1876165) (lf 1876165)) (node (lf 2105473) (lf 8707908131370195288106) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 90119) (lf 9482761497348356702400) (lf 7969840217733447778360) (lf 90119)) (node (lf 270351) (lf 8855220860888101011472) (lf 270351) (lf 270351)) (node (lf 1876165) (lf 8855446067257749012544) (lf 1876165) (lf 1876165)) (node (lf 13282196226605860044900) (lf 1044957722384859206) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 10268844169) (lf 3506491) (lf 10268844169) (lf 10268844169)) (node (lf 1908921) (lf 9150368770466037219352) (lf 1908921) (lf 1908921)) (node (lf 129757137633420) (lf 1004406080123928584) (lf 129757137633420) (lf 129757137633420)) (node (lf 16175194287) (lf 630578719991365640) (lf 16175194287) (lf 16175194287))) (node (node (lf 5435957257) (lf 3228003) (lf 5435957257) (lf 5435957257)) (node (lf 133053122240658) (lf 138548935098396) (lf 133053122240658) (lf 133053122240658)) (node (lf 1777753) (lf 1004418175557320724) (lf 1777753) (lf 1777753)) (node (lf 16577880279) (lf 7969822179145682452492) (lf 16577880279) (lf 16577880279))) (node (node (lf 84628054144109948558278664) (lf 548908) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 9224227824150620029098) (lf 7084369475098456277038) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106390194929471084095471648) (lf 1098976173398679602) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 114852675792886373586534460) (lf 1098959680724140052) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1409359877) (lf 3195149) (lf 1044936275599687736) (lf 1409359877)) (node (lf 1826967) (lf 8855301925681393827856) (lf 1826967) (lf 1826967)) (node (lf 8486466157489704943750) (lf 9298140911126400680014) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1908965) (lf 1062972121162809418) (lf 1908965) (lf 1908965))) (node (node (lf 13624254603) (lf 3211591) (lf 13624254603) (lf 13624254603)) (node (lf 128655344099466) (lf 123155503644696) (lf 128655344099466) (lf 128655344099466)) (node (lf 1071978770998050958) (lf 1062972116733624328) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7584161873) (lf 6936804508817045258248) (lf 7584161873) (lf 7584161873))) (node (node (lf 10134659219) (lf 3482023) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 1135002771930857516) (lf 1499191) (lf 1499191)) (node (lf 1117015867454570648) (lf 846767993639108646) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 113643749955258445950812216) (lf 972854491232206860) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 7969822186296669536392) (lf 14362001443) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8389140541) (lf 8043708253324154880046) (lf 8389140541) (lf 8389140541)) (node (lf 942147) (lf 1044940129259290680) (lf 942147) (lf 942147)) (node (lf 9445872513900345131228) (lf 8560136018197622521894) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 2617319431) (lf 3490077) (lf 8707746011679214305340) (lf 2617319431)) (node (lf 10805813393) (lf 9150548910053085855760) (lf 10805813393) (lf 10805813393)) (node (lf 127557845942408) (lf 136354475212896) (lf 127557845942408) (lf 127557845942408)) (node (lf 15906726091) (lf 1004421478253002834) (lf 15906726091) (lf 15906726091))) (node (node (lf 86321394720901) (lf 3178833) (lf 86321394720901) (lf 86321394720901)) (node (lf 96218744414351) (lf 837755296490553372) (lf 96218744414351) (lf 96218744414351)) (node (lf 12470404365078690807826) (lf 1004410478438940684) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577896691) (lf 1098953083654373384) (lf 16577896691) (lf 16577896691))) (node (node (lf 86321931657349) (lf 3391869) (lf 86321931657349) (lf 86321931657349)) (node (lf 3825655833) (lf 927847081589604396) (lf 3825655833) (lf 3825655833)) (node (lf 68725987057755) (lf 1099000915765919782) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445854497302812360888) (lf 6789203541226405904404) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14698111115) (lf 8855121781696298680336) (lf 14698111115) (lf 14698111115)) (node (lf 532543) (lf 8855301946572114755638) (lf 532543) (lf 532543)) (node (lf 7852630117) (lf 1044957721713770556) (lf 7852630117) (lf 7852630117)) (node (lf 2105567) (lf 7969822195638356869162) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13745036271623) (lf 3211569) (lf 1044942872669454404) (lf 13745036271623)) (node (lf 10847144907794593103878) (lf 9297861658262689251352) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8634058124478159274122) (lf 122604673818632) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175177963) (lf 1099000919389798492) (lf 16175177963) (lf 16175177963))) (node (node (lf 13892706443) (lf 3359067) (lf 13892706443) (lf 13892706443)) (node (lf 7583834157) (lf 8264979100320919928860) (lf 7583834157) (lf 7583834157)) (node (lf 65426781003847) (lf 1098983321835044876) (lf 65426781003847) (lf 65426781003847)) (node (lf 1135043461982863588) (lf 6936723446222775697420) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12282159251) (lf 878307490117713936) (lf 12282159251) (lf 12282159251)) (node (lf 16711688377) (lf 14630469676) (lf 16711688377) (lf 16711688377)) (node (lf 1826911) (lf 1044957720505810986) (lf 1826911) (lf 1826911)) (node (lf 16846315707) (lf 7231970434992514236436) (lf 16846315707) (lf 16846315707))) (node (node (lf 103914386186381) (lf 864770297587662864) (lf 103914386186381) (lf 103914386186381)) (node (lf 1153027620231151776) (lf 123157785346106) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7047274567) (lf 1044957722250641476) (lf 7047274567) (lf 7047274567)) (node (lf 8658067521) (lf 828760193340211250) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 9002857885863061717048) (lf 1106053)) (node (lf 778263) (lf 100065222246416) (lf 778263) (lf 778263)) (node (lf 47834057990151) (lf 9298276011418640646208) (lf 47834057990151) (lf 47834057990151)) (node (lf 1621361844068098150) (lf 1098987168514957382) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 1006739467) (lf 3408193) (lf 1006739467) (lf 1006739467)) (node (lf 1400875) (lf 9150404799263056248856) (lf 1400875) (lf 1400875)) (node (lf 61028331806791) (lf 1004411577682149384) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040911023) (lf 9002641686692668473352) (lf 16040911023) (lf 16040911023))) (node (node (lf 720655664502898824) (lf 3211625) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 3825623061) (lf 9150593952646429409308) (lf 3825623061) (lf 3825623061)) (node (lf 66526963769369) (lf 1062930883168165908) (lf 66526963769369) (lf 66526963769369)) (node (lf 16577650871) (lf 9002839847275296391180) (lf 16577650871) (lf 16577650871))) (node (node (lf 101715094462613) (lf 123151745310764) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548349) (lf 8855256906177794457646) (lf 1548349) (lf 1548349)) (node (lf 9445746397716005191840) (lf 1004406083345154104) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 139105067180253) (lf 9003056024455457079316) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 4630683653) (lf 3195157) (lf 8707809059874974351416) (lf 4630683653)) (node (lf 1318945) (lf 8043708236831480463376) (lf 1318945) (lf 1318945)) (node (lf 15638143175) (lf 9150666037728258162766) (lf 15638143175) (lf 15638143175)) (node (lf 2040041) (lf 122609640030288) (lf 2040041) (lf 2040041))) (node (node (lf 13624500363) (lf 3342663) (lf 13624500363) (lf 13624500363)) (node (lf 7315234859) (lf 8043744270026546003992) (lf 7315234859) (lf 7315234859)) (node (lf 53331750412305) (lf 860268902083624972) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507124990184) (lf 9002839845076273135624) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 12013723795) (lf 3309941) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 12214255660) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398278171) (lf 1004411579695415334) (lf 51133398278171) (lf 51133398278171)) (node (lf 136905775554793) (lf 1098955282677628940) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3959660571) (lf 16643981347) (lf 3959660571) (lf 3959660571)) (node (lf 4094009373) (lf 131953073193006) (lf 4094009373) (lf 4094009373)) (node (lf 1925349) (lf 1098979471933562936) (lf 1925349) (lf 1925349)) (node (lf 9335178535360133824700) (lf 891803991053746214) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4765048839) (lf 3440927) (lf 990895278289190972) (lf 4765048839)) (node (lf 12953329817) (lf 8855446040869469945872) (lf 12953329817) (lf 12953329817)) (node (lf 58829979607051) (lf 138555109113976) (lf 58829979607051) (lf 58829979607051)) (node (lf 16846250187) (lf 1062972121699680338) (lf 16846250187) (lf 16846250187))) (node (node (lf 702640716170477700) (lf 3293521) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 855780147877691534) (lf 963856087935975452) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 133605361377491) (lf 1004413776973873164) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880243) (lf 9003074032256896827400) (lf 16577880243) (lf 16577880243))) (node (node (lf 83572884127876) (lf 3539325) (lf 83572884127876) (lf 83572884127876)) (node (lf 66524279136281) (lf 1008911876090232876) (lf 66524279136281) (lf 66524279136281)) (node (lf 1567320846489067610) (lf 1004410480452206634) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 9445854496202495295672) (lf 8707664924895688933396) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 18143888187405) (lf 6420169578360718196752) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581247) (lf 119858981978166) (lf 1581247) (lf 1581247)) (node (lf 16443580645) (lf 1004411581708681284) (lf 16443580645) (lf 16443580645)) (node (lf 2056415) (lf 846770193803214890) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1188959098322862084) (lf 3375413) (lf 9003056050843736145988) (lf 1188959098322862084)) (node (lf 11745419399) (lf 927825091356885016) (lf 11745419399) (lf 11745419399)) (node (lf 15906611403) (lf 122609103093823) (lf 15906611403) (lf 15906611403)) (node (lf 16980517101) (lf 1099005865245966440) (lf 16980517101) (lf 16980517101))) (node (node (lf 7600842263877932630150) (lf 3244381) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1369155863667130412) (lf 8265006121918684200988) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 103367511432038939215151126) (lf 1004393986301149204) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 138554908754148) (lf 6789167508031340363788) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 14429905047) (lf 1080971122617221136) (lf 14429905047) (lf 14429905047)) (node (lf 1531963) (lf 16912449580) (lf 1531963) (lf 1531963)) (node (lf 778319) (lf 1099000916034355242) (lf 778319) (lf 778319)) (node (lf 9298289549712696230074) (lf 8560136008302017871892) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 103914386137229) (lf 981863889644126224) (lf 103914386137229) (lf 103914386137229)) (node (lf 614467) (lf 9298167921729048674362) (lf 614467) (lf 614467)) (node (lf 16040927463) (lf 1098986074036666436) (lf 16040927463) (lf 16040927463)) (node (lf 8657969249) (lf 8707709977384637136946) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 1138823) (lf 3293443) (lf 8707746009480191049784) (lf 1138823)) (node (lf 1319055) (lf 9150404794865009737744) (lf 1319055) (lf 1319055)) (node (lf 12027736546106338197510) (lf 131955220676686) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712016103) (lf 122609103142986) (lf 16712016103) (lf 16712016103))) (node (node (lf 2885804043) (lf 3547567) (lf 2885804043) (lf 2885804043)) (node (lf 90068884532267570048622626) (lf 8855301930079440338968) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 100949364644900102929465358) (lf 74773166686216) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856946281) (lf 8707529810309797806088) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 87970662154376) (lf 3342697) (lf 87970662154376) (lf 87970662154376)) (node (lf 7852154901) (lf 819750793317302316) (lf 7852154901) (lf 7852154901)) (node (lf 1549304248486510616) (lf 1098983322371915796) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 70926621122665) (lf 8707709956493916209164) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 101715094446217) (lf 138551552344108) (lf 101715094446217) (lf 101715094446217)) (node (lf 68723839311931) (lf 8855274920576303972398) (lf 68723839311931) (lf 68723839311931)) (node (lf 876645) (lf 1004411580903374904) (lf 876645) (lf 876645)) (node (lf 141304224719069) (lf 6936804525309719674918) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 10000375941) (lf 3408153) (lf 8560280143281303289912) (lf 10000375941)) (node (lf 6509830173) (lf 9298086833846011674640) (lf 6509830173) (lf 6509830173)) (node (lf 14564237449) (lf 131955757547606) (lf 14564237449) (lf 14564237449)) (node (lf 7315742795) (lf 122610311200848) (lf 7315742795) (lf 7315742795))) (node (node (lf 9887580933094851559428) (lf 3260747) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7315365933) (lf 9150566928849641881624) (lf 7315365933) (lf 7315365933)) (node (lf 1513262256791076880) (lf 860280996711710732) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1990771) (lf 8707709954294892953608) (lf 1990771) (lf 1990771))) (node (node (lf 14161436819) (lf 3424633) (lf 14161436819) (lf 14161436819)) (node (lf 100617327796375) (lf 1080963973643681836) (lf 100617327796375) (lf 100617327796375)) (node (lf 67626072694811) (lf 1004421475300212774) (lf 67626072694811) (lf 67626072694811)) (node (lf 141303956283625) (lf 6789149498030877360148) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 85232590957988797898440714) (lf 684626311150501904) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 106115557187741) (lf 8855419035764380090414) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990887) (lf 1004411581171810364) (lf 1990887) (lf 1990887)) (node (lf 1056863) (lf 8707908129171172032550) (lf 1056863) (lf 1056863)))) (node (node (node (lf 13355786375) (lf 3211559) (lf 8560262131081817030716) (lf 13355786375)) (node (lf 15101075617) (lf 9298239956233342550032) (lf 15101075617) (lf 15101075617)) (node (lf 12175328519691862294538) (lf 8855446079352376918102) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 68727060930605) (lf 1044957723592818776) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5301723147) (lf 3277139) (lf 5301723147) (lf 5301723147)) (node (lf 8781505959233624260750) (lf 1134992876326191132) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 981902380672499858) (lf 1004418175020449804) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007157) (lf 6936642381429482881036) (lf 2007157) (lf 2007157))) (node (node (lf 3691192343) (lf 3473791) (lf 3691192343) (lf 3691192343)) (node (lf 66524816023577) (lf 13825065004) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103322218715) (lf 1004413778987139114) (lf 139103322218715) (lf 139103322218715)) (node (lf 8255266907) (lf 7453313349478921994260) (lf 8255266907) (lf 8255266907))) (node (node (lf 51131384569877) (lf 85771570872336) (lf 51131384569877) (lf 51131384569877)) (node (lf 1581121) (lf 8265123229802647207990) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 107758515519556) (lf 15906676933) (lf 15906676933)) (node (lf 2023615) (lf 882798990822244394) (lf 2023615) (lf 2023615)))) (node (node (node (lf 9731907719) (lf 3359031) (lf 1098997064119550032) (lf 9731907719)) (node (lf 1035927981531652230) (lf 1008889885857513496) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14832672909) (lf 1004384089891045384) (lf 14832672909) (lf 14832672909)) (node (lf 7584211023) (lf 1099008059235991647) (lf 7584211023) (lf 7584211023))) (node (node (lf 1140973577) (lf 3408225) (lf 1140973577) (lf 1140973577)) (node (lf 1466419) (lf 7896134290838605381660) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 1004403881905946644) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147479) (lf 8707628891700623392780) (lf 8121147479) (lf 8121147479))) (node (node (lf 48929945346069) (lf 107212584615960) (lf 48929945346069) (lf 48929945346069)) (node (lf 94905178124558541550665754) (lf 1117012562409111596) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827023) (lf 882810542271004722) (lf 1827023) (lf 1827023)) (node (lf 70926889492573) (lf 8707745989688981749780) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 6936696433977169445004) (lf 1134986279256424464) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1663171) (lf 117660629778496) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 1004413780866187334) (lf 16040911015) (lf 16040911015)) (node (lf 17249050849) (lf 9002893911361545863218) (lf 17249050849) (lf 17249050849)))))) (node (node (node (node (node (lf 155653) (lf 17248952545) (lf 7305757431078695960632) (lf 155653)) (node (lf 8117414157133615890572) (lf 7895990169053459496976) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1459221259480481796) (lf 138551351017536) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1908841) (lf 1004421477447696454) (lf 1908841) (lf 1908841))) (node (node (lf 10268778629) (lf 3359035) (lf 9003056061838852423768) (lf 10268778629)) (node (lf 15637880999) (lf 7084333434206809341976) (lf 15637880999) (lf 15637880999)) (node (lf 129755929673868) (lf 1004400582565707784) (lf 129755929673868) (lf 129755929673868)) (node (lf 16175194347) (lf 6789032397843495747592) (lf 16175194347) (lf 16175194347))) (node (node (lf 5435957261) (lf 3539297) (lf 5435957261) (lf 5435957261)) (node (lf 133603213598867) (lf 123155772080156) (lf 133603213598867) (lf 133603213598867)) (node (lf 9076798002144061571222) (lf 1004413777510744084) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130791) (lf 7231952416195958210572) (lf 16712130791) (lf 16712130791))) (node (node (lf 48932092846101) (lf 107215269134380) (lf 48932092846101) (lf 48932092846101)) (node (lf 138001394393259) (lf 1117024657037197356) (lf 138001394393259) (lf 138001394393259)) (node (lf 53332555735073) (lf 1044940128856637490) (lf 53332555735073) (lf 53332555735073)) (node (lf 114852675792889672658419772) (lf 990873288056635412) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 873778601320824964) (lf 3293449) (lf 7969903268128231079992) (lf 873778601320824964)) (node (lf 1564827) (lf 105562780467216) (lf 1564827) (lf 1564827)) (node (lf 15503909063) (lf 8855401038958056620110) (lf 15503909063) (lf 15503909063)) (node (lf 16175145189) (lf 1044957722653294666) (lf 16175145189) (lf 16175145189))) (node (node (lf 9597722763) (lf 3293509) (lf 9597722763) (lf 9597722763)) (node (lf 102266259726474) (lf 9298086838244058185752) (lf 102266259726474) (lf 102266259726474)) (node (lf 131405532684431) (lf 1044940126038065160) (lf 131405532684431) (lf 131405532684431)) (node (lf 8657969261) (lf 8707628889501600137224) (lf 8657969261) (lf 8657969261))) (node (node (lf 5570224147) (lf 3342701) (lf 5570224147) (lf 5570224147)) (node (lf 1387141674337452052) (lf 1008901980485435436) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 16711950553) (lf 1004400584578973734) (lf 16711950553) (lf 16711950553)) (node (lf 66527500640313) (lf 9002893890470824935436) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6789122479188201341064) (lf 13825064995) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 68723570860061) (lf 9150449847353957941294) (lf 68723570860061) (lf 68723570860061)) (node (lf 843811) (lf 972882535221231672) (lf 843811) (lf 843811)) (node (lf 139104664527037) (lf 7305757421183091310630) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1105927) (lf 3375389) (lf 9003074058645175894072) (lf 1105927)) (node (lf 6509830161) (lf 136349106503696) (lf 6509830161) (lf 6509830161)) (node (lf 127556637982856) (lf 136354072559706) (lf 127556637982856) (lf 127556637982856)) (node (lf 7181262891) (lf 129749620613200) (lf 7181262891) (lf 7181262891))) (node (node (lf 86321394720907) (lf 3457359) (lf 86321394720907) (lf 86321394720907)) (node (lf 3154468903) (lf 9298275989428408090648) (lf 3154468903) (lf 3154468903)) (node (lf 50033618214931) (lf 1004406080392364044) (lf 50033618214931) (lf 50033618214931)) (node (lf 8255332435) (lf 990866690986868744) (lf 8255332435) (lf 8255332435))) (node (node (lf 1677893637) (lf 3219847) (lf 1677893637) (lf 1677893637)) (node (lf 9076653868811560468630) (lf 1008908577555300396) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029609626) (lf 1062972118746890278) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905641107641) (lf 6936741465019331723284) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12550627475) (lf 7895891089861657165840) (lf 12550627475) (lf 12550627475)) (node (lf 138551351550138) (lf 9298239972726016966702) (lf 138551351550138) (lf 138551351550138)) (node (lf 7315726437) (lf 1004421476776607804) (lf 7315726437) (lf 7315726437)) (node (lf 2105595) (lf 7231952432688632627242) (lf 2105595) (lf 2105595)))) (node (node (node (lf 13356032135) (lf 3326251) (lf 9003074060844199149628) (lf 13356032135)) (node (lf 1867908) (lf 8043483061248158040088) (lf 1867908) (lf 1867908)) (node (lf 15772377291) (lf 9150666047623862812768) (lf 15772377291) (lf 15772377291)) (node (lf 13429788191944845590572) (lf 1044957723861254236) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 11745239183) (lf 3178841) (lf 11745239183) (lf 11745239183)) (node (lf 7583834159) (lf 100066027552796) (lf 7583834159) (lf 7583834159)) (node (lf 48934106587207) (lf 1062954524816015372) (lf 48934106587207) (lf 48934106587207)) (node (lf 13724936103172250681444) (lf 9002677717688710758412) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10268893319) (lf 79169333854224) (lf 10268893319) (lf 10268893319)) (node (lf 16711622839) (lf 1117005965339246636) (lf 16711622839) (lf 16711622839)) (node (lf 139103322218653) (lf 1004421475568648234) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980599003) (lf 8560117993903508357140) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127663781805736230924) (lf 783705503087034384) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 869299194305118368) (lf 8855301948771138011194) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1892455) (lf 1004423676336767044) (lf 1892455) (lf 1892455)) (node (lf 8658067577) (lf 9003056036550084984874) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 155655) (lf 3162371) (lf 8117414170323392626744) (lf 155655)) (node (lf 778273) (lf 9150368766067990708240) (lf 778273) (lf 778273)) (node (lf 1613957) (lf 9298167925027583557696) (lf 1613957) (lf 1613957)) (node (lf 13282196226605860044900) (lf 1062958376529264710) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1187977) (lf 3522875) (lf 1187977) (lf 1187977)) (node (lf 1908873) (lf 7084369463003828371480) (lf 1908873) (lf 1908873)) (node (lf 1695823) (lf 882810539452432392) (lf 1695823) (lf 1695823)) (node (lf 16040943823) (lf 8117197971152999383048) (lf 16040943823) (lf 16040943823))) (node (node (lf 79724190736521) (lf 3309923) (lf 79724190736521) (lf 79724190736521)) (node (lf 133053390676114) (lf 8265105201110486532124) (lf 133053390676114) (lf 133053390676114)) (node (lf 66526963769431) (lf 1004421474092253204) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577880247) (lf 8117396131735627300876) (lf 16577880247) (lf 16577880247))) (node (node (lf 84628054252200188107210772) (lf 1597484) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 9224227824150620029082) (lf 100067235512366) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 106390194929471083827036192) (lf 1099000916571226162) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 139105067245805) (lf 8560262109091584475156) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 4630585349) (lf 3244301) (lf 1062950674377605176) (lf 4630585349)) (node (lf 1564815) (lf 9150449830861283524624) (lf 1564815) (lf 1564815)) (node (lf 14564253893) (lf 8855446074954330406990) (lf 14564253893) (lf 14564253893)) (node (lf 16712081641) (lf 1098989367538212938) (lf 16712081641) (lf 16712081641))) (node (node (lf 11476787339) (lf 3227975) (lf 11476787339) (lf 11476787339)) (node (lf 1053944579064422538) (lf 131951596797976) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1071978770998018190) (lf 1098983321566609416) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 111225898279995991999184976) (lf 828737103596027912) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 10403094675) (lf 3506545) (lf 10403094675) (lf 10403094675)) (node (lf 31339772796967) (lf 837769590141796396) (lf 31339772796967) (lf 31339772796967)) (node (lf 1794139) (lf 860290894061338662) (lf 1794139) (lf 1794139)) (node (lf 113643491687329514818043960) (lf 990868890010124300) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 7969822190145161576584) (lf 14630469667) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 35738221912093) (lf 8855364992568851546158) (lf 35738221912093) (lf 35738221912093)) (node (lf 942115) (lf 1044957721445335096) (lf 942115) (lf 942115)) (node (lf 9445872513900345131196) (lf 8707709970787567370278) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 4764803079) (lf 3522845) (lf 9002893916859104002108) (lf 4764803079)) (node (lf 12953329821) (lf 9298122862643030704144) (lf 12953329821) (lf 12953329821)) (node (lf 1663051) (lf 138553498501216) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 1004423677276291154) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731940485) (lf 3211601) (lf 9731940485) (lf 9731940485)) (node (lf 131403384971431) (lf 864776894657429532) (lf 131403384971431) (lf 131403384971431)) (node (lf 12470512451469747699730) (lf 891817738975625228) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16846332147) (lf 9003001974662858768392) (lf 16846332147) (lf 16846332147))) (node (node (lf 702645114753925252) (lf 3416479) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 8120639543) (lf 12885426220) (lf 8120639543) (lf 8120639543)) (node (lf 53332555816989) (lf 1004403883382341674) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445854497302812229816) (lf 6936777493816350752788) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14698373275) (lf 9150269686876188377104) (lf 14698373275) (lf 14698373275)) (node (lf 516155) (lf 9150449851752004452406) (lf 516155) (lf 516155)) (node (lf 7315693637) (lf 1062972120223285308) (lf 7315693637) (lf 7315693637)) (node (lf 2105535) (lf 8707691958588081111082) (lf 2105535) (lf 2105535)))) (node (node (node (lf 13745036271621) (lf 3244337) (lf 1062957271447371844) (lf 13745036271621)) (node (lf 10847144912192639614982) (lf 783709901133545496) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14832722117) (lf 122605479125012) (lf 14832722117) (lf 14832722117)) (node (lf 16980484331) (lf 1062977068226936936) (lf 16980484331) (lf 16980484331))) (node (node (lf 11745222791) (lf 3391835) (lf 11745222791) (lf 11745222791)) (node (lf 7583670289) (lf 8855274910680699322396) (lf 7583670289) (lf 7583670289)) (node (lf 47834326425623) (lf 1098955282677751820) (lf 47834326425623) (lf 47834326425623)) (node (lf 1135043461982863588) (lf 747674509326467084) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14429642899) (lf 927848735286345744) (lf 14429642899) (lf 14429642899)) (node (lf 136902151184537) (lf 15033172012) (lf 136902151184537) (lf 136902151184537)) (node (lf 794719) (lf 1062954526829281322) (lf 794719) (lf 794719)) (node (lf 16846250203) (lf 7305757411287486660628) (lf 16846250203) (lf 16846250203))) (node (node (lf 88521223348365) (lf 927820693310373904) (lf 88521223348365) (lf 88521223348365)) (node (lf 1153027620231119008) (lf 131953878499386) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047274535) (lf 1062957277017636932) (lf 7047274535) (lf 7047274535)) (node (lf 8658034801) (lf 7969822200036403380274) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 1138821) (lf 3227907) (lf 882806687403638840) (lf 1138821)) (node (lf 86441664369572614215221262) (lf 7896026197850478526480) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 56630687883271) (lf 117661569302606) (lf 56630687883271) (lf 56630687883271)) (node (lf 1621361844068098148) (lf 1099000917913403462) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 1812045835) (lf 3440961) (lf 1812045835) (lf 1812045835)) (node (lf 32438747504683) (lf 102264782405656) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535523106831) (lf 909832137216704520) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040714415) (lf 6789068426640514777096) (lf 16040714415) (lf 16040714415))) (node (node (lf 79724123619464) (lf 3228009) (lf 79724123619464) (lf 79724123619464)) (node (lf 7852204083) (lf 9298167905236374257692) (lf 7852204083) (lf 7852204083)) (node (lf 1549304248956297302) (lf 1062954525352886292) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 9150697582724241866934) (lf 7231970430594467725324) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 119307280507029) (lf 123158389325868) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362575931) (lf 9150404811357684154414) (lf 4362575931) (lf 4362575931)) (node (lf 1153045214564941984) (lf 882810542673657912) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 139105067180221) (lf 9003074038853966594068) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 9463472261) (lf 3277077) (lf 8560262128882793775160) (lf 9463472261)) (node (lf 2214830105) (lf 8265069165716397735952) (lf 2214830105) (lf 2214830105)) (node (lf 14564253833) (lf 9298239990318203011150) (lf 14564253833) (lf 14564253833)) (node (lf 1925227) (lf 118753631862864) (lf 1925227) (lf 1925227))) (node (node (lf 1155085) (lf 3162443) (lf 1155085) (lf 1155085)) (node (lf 59927477723179) (lf 8855401009271242670104) (lf 59927477723179) (lf 59927477723179)) (node (lf 62127843434513) (lf 1004384090159480844) (lf 62127843434513) (lf 62127843434513)) (node (lf 140753663541484) (lf 7231970428395444469768) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14161207443) (lf 3252619) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957911) (lf 963870381587218476) (lf 101717107957911) (lf 101717107957911)) (node (lf 67626206978123) (lf 1004413778718703654) (lf 67626206978123) (lf 67626206978123)) (node (lf 136905775554777) (lf 8707908114877520871436) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 6107144219) (lf 16912449571) (lf 6107144219) (lf 6107144219)) (node (lf 8389107757) (lf 136351119769646) (lf 8389107757) (lf 8389107757)) (node (lf 1990885) (lf 1099000916973879352) (lf 1990885) (lf 1990885)) (node (lf 9445872510601273245884) (lf 972868784883367974) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 9597689991) (lf 3490079) (lf 1044938474622943292) (lf 9597689991)) (node (lf 15100813465) (lf 9150593946049359642640) (lf 15100813465) (lf 15100813465)) (node (lf 12175328519692063694914) (lf 8265123247394833252438) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846250155) (lf 1098993765584724050) (lf 16846250155) (lf 16846250155))) (node (node (lf 1140973579) (lf 3342673) (lf 1140973579) (lf 1140973579)) (node (lf 1071961176664260774) (lf 1008892084880769052) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 120410953375891) (lf 105012756348940) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846315699) (lf 6124985642184786214924) (lf 16846315699) (lf 16846315699))) (node (node (lf 85771907383428) (lf 3359103) (lf 85771907383428) (lf 85771907383428)) (node (lf 4362543129) (lf 1080969471201902636) (lf 4362543129) (lf 4362543129)) (node (lf 1567305453124927516) (lf 891817740988891178) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 2056315) (lf 6936804515414115024916) (lf 2056315) (lf 2056315))) (node (node (lf 51129505521677) (lf 6715317483540607893520) (lf 51129505521677) (lf 51129505521677)) (node (lf 1564859) (lf 123157516910646) (lf 1564859) (lf 1564859)) (node (lf 15638241477) (lf 909834889686761540) (lf 15638241477) (lf 15638241477)) (node (lf 2056383) (lf 8560136020396645777450) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1188963496369373188) (lf 3391797) (lf 9003074065242245660740) (lf 1188963496369373188)) (node (lf 15503581351) (lf 10200907800) (lf 15503581351) (lf 15503581351)) (node (lf 14832722061) (lf 127558314950719) (lf 14832722061) (lf 14832722061)) (node (lf 16980484325) (lf 1099005860212703327) (lf 16980484325) (lf 16980484325))) (node (node (lf 1187857) (lf 3277149) (lf 1187857) (lf 1187857)) (node (lf 1369155862459154448) (lf 8855301932278463594524) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 103367511432038939215052822) (lf 1004396185324437524) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 138555110105316) (lf 6936741460621285212172) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 7896026202252887867526) (lf 1116971880478433296) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 33539064487979) (lf 1008923970718318636) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843423) (lf 860288695843356722) (lf 1843423) (lf 1843423)) (node (lf 2072701) (lf 8707709960891962720276) (lf 2072701) (lf 2072701))) (node (node (lf 121506572181645) (lf 1008885487811002384) (lf 121506572181645) (lf 121506572181645)) (node (lf 680003) (lf 9150666026733141884986) (lf 680003) (lf 680003)) (node (lf 16577798375) (lf 1098986069003329604) (lf 16577798375) (lf 16577798375)) (node (lf 8657838145) (lf 9002857882564526833714) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 1204359) (lf 3326211) (lf 9002893914660080746552) (lf 1204359)) (node (lf 1564833) (lf 9297978747454954586128) (lf 1564833) (lf 1564833)) (node (lf 12027736550504384708614) (lf 136353267253326) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16712016103) (lf 1004418179181199434) (lf 16712016103) (lf 16712016103))) (node (node (lf 5033287691) (lf 3178821) (lf 5033287691) (lf 5033287691)) (node (lf 90068884478223274941366282) (lf 9150449835259330035736) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100949364644900102929432590) (lf 122604673957896) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 70926084186217) (lf 9002677715489687502856) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1204243) (lf 3178861) (lf 1204243) (lf 1204243)) (node (lf 4094107669) (lf 837765192095219756) (lf 4094107669) (lf 4094107669)) (node (lf 15101272279) (lf 1098959680724262932) (lf 15101272279) (lf 15101272279)) (node (lf 66528306077785) (lf 9002857861673805905932) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 119307280490633) (lf 11677319203) (lf 119307280490633) (lf 119307280490633)) (node (lf 4094124077) (lf 105564793733166) (lf 4094124077) (lf 4094124077)) (node (lf 827459) (lf 1004413779926663224) (lf 827459) (lf 827459)) (node (lf 141304224653533) (lf 828753596270444582) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1155205) (lf 3424537) (lf 8707854095871248138296) (lf 1155205)) (node (lf 2214797329) (lf 117657408552976) (lf 2214797329) (lf 2214797329)) (node (lf 15637979273) (lf 136353804124246) (lf 15637979273) (lf 15637979273)) (node (lf 7315742763) (lf 127556167467088) (lf 7315742763) (lf 7315742763))) (node (node (lf 9887652990688889487364) (lf 3342667) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7315234829) (lf 8855446045267516456984) (lf 7315234829) (lf 7315234829)) (node (lf 1513271052884099088) (lf 1004396184787566604) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 8255348851) (lf 9002857859474782650376) (lf 8255348851) (lf 8255348851))) (node (node (lf 7748434236364146507923) (lf 3449251) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 1116992771199516716) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 67626072629275) (lf 1004423674323501094) (lf 67626072629275) (lf 67626072629275)) (node (lf 141303956283609) (lf 6936723450620822208532) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10537361555) (lf 6420151563962208682000) (lf 10537361555) (lf 10537361555)) (node (lf 139101174472891) (lf 9298140893534214635566) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990891) (lf 1004413780195098684) (lf 1990891) (lf 1990891)) (node (lf 1007735) (lf 9003056034351061729318) (lf 1007735) (lf 1007735)))) (node (node (node (lf 11208351879) (lf 3227943) (lf 8707836083671761879100) (lf 11208351879)) (node (lf 319523) (lf 9298275985030361579536) (lf 319523) (lf 319523)) (node (lf 99740291233317385788735498) (lf 9298167937122211463254) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13429788193594314408036) (lf 1062968266563772504) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5301723143) (lf 3359063) (lf 5301723143) (lf 5301723143)) (node (lf 4362461229) (lf 7084333436405832597532) (lf 4362461229) (lf 4362461229)) (node (lf 1089988771729391762) (lf 1004421473555382284) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727597867123) (lf 7231790286609372577804) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5838675991) (lf 3506559) (lf 5838675991) (lf 5838675991)) (node (lf 12953526455) (lf 963883575726948396) (lf 12953526455) (lf 12953526455)) (node (lf 16980353243) (lf 105014769614890) (lf 16980353243) (lf 16980353243)) (node (lf 8255135803) (lf 828743700665794580) (lf 8255135803) (lf 8255135803))) (node (node (lf 51131384569869) (lf 8264843985735028801552) (lf 51131384569869) (lf 51131384569869)) (node (lf 4362575929) (lf 8855446061760190873654) (lf 4362575929) (lf 4362575929)) (node (lf 1941733) (lf 122608700489796) (lf 1941733) (lf 1941733)) (node (lf 1958111) (lf 8707746001783609655338) (lf 1958111) (lf 1958111)))) (node (node (node (lf 9731907719) (lf 3408183) (lf 1062977062656868432) (lf 9731907719)) (node (lf 1515687) (lf 1080947480969183256) (lf 1515687) (lf 1515687)) (node (lf 15906414733) (lf 860278797419986952) (lf 15906414733) (lf 15906414733)) (node (lf 7584210991) (lf 1099008066416705644) (lf 7584210991) (lf 7584210991))) (node (node (lf 44531361898505) (lf 3440993) (lf 44531361898505) (lf 44531361898505)) (node (lf 3959873587) (lf 8265069172313467502620) (lf 3959873587) (lf 3959873587)) (node (lf 119311441649815) (lf 1004406080929234964) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147447) (lf 801717704855011340) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143619751945) (lf 13087473688) (lf 18143619751945) (lf 18143619751945)) (node (lf 103916399648939) (lf 1135026961187029036) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843297) (lf 1004410480989077554) (lf 1843297) (lf 1843297)) (node (lf 68727329366109) (lf 9002893894868871446548) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8117288054694580748428) (lf 6715398548333900709904) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1728707) (lf 119859653066816) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 108864469598278) (lf 16577781959) (lf 16577781959)) (node (lf 17249050817) (lf 1098976173398556722) (lf 17249050817) (lf 17249050817)))))) (node (node (node (node (node (lf 286725) (lf 17248952513) (lf 846777890384609336) (lf 286725)) (node (lf 270363) (lf 8043564121643404345360) (lf 270363) (lf 270363)) (node (lf 1459221259480481796) (lf 8043744292016778559552) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 66528037642343) (lf 1004423676470984774) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1122437) (lf 3391803) (lf 9003074076237361938520) (lf 1122437)) (node (lf 15637733513) (lf 95667712540696) (lf 15637733513) (lf 15637733513)) (node (lf 129757137682572) (lf 860288693024784392) (lf 129757137682572) (lf 129757137682572)) (node (lf 16175194343) (lf 6936606350433440595976) (lf 16175194343) (lf 16175194343))) (node (node (lf 2214731785) (lf 3162467) (lf 2214731785) (lf 2214731785)) (node (lf 102266796662930) (lf 131951865233436) (lf 102266796662930) (lf 102266796662930)) (node (lf 9076798002144061472918) (lf 81370236452884) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130775) (lf 828739302619283468) (lf 16712130775) (lf 16712130775))) (node (node (lf 48932092846089) (lf 113262784528428) (lf 48932092846089) (lf 48932092846089)) (node (lf 138001260109979) (lf 1135039055815114796) (lf 138001260109979) (lf 138001260109979)) (node (lf 106390194929471084095537232) (lf 1044957721042681906) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 114852675792889672658288700) (lf 1044916484390387732) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1089541) (lf 3326217) (lf 972878680488017976) (lf 1089541)) (node (lf 1826971) (lf 7896071233846752313360) (lf 1826971) (lf 1826971)) (node (lf 14430036103) (lf 8265123242996786741326) (lf 14430036103) (lf 14430036103)) (node (lf 16712016101) (lf 1062960575552520266) (lf 16712016101) (lf 16712016101))) (node (node (lf 10403029131) (lf 3342661) (lf 10403029131) (lf 10403029131)) (node (lf 128655344124075) (lf 117657945423896) (lf 128655344124075) (lf 128655344124075)) (node (lf 1071978770998051014) (lf 1044957718224109576) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584194641) (lf 9002776794681489833992) (lf 7584194641) (lf 7584194641))) (node (node (lf 5570256915) (lf 3285391) (lf 5570256915) (lf 5570256915)) (node (lf 1387172460931514418) (lf 1080959575597105196) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 15101272217) (lf 860288695038050342) (lf 15101272217) (lf 15101272217)) (node (lf 113643749955258445950943320) (lf 891789697402585100) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 7969714099905612644488) (lf 1080977167783411747) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4362575917) (lf 9298023799943902789678) (lf 4362575917) (lf 4362575917)) (node (lf 942187) (lf 1004421476508172344) (lf 942187) (lf 942187)) (node (lf 139104664395965) (lf 846767994779959334) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1006706695) (lf 3391773) (lf 882808886426894396) (lf 1006706695)) (node (lf 6510092321) (lf 138548129792016) (lf 6510092321) (lf 6510092321)) (node (lf 1044953874094915720) (lf 138553095848026) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16040960235) (lf 129757338239056) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731940491) (lf 3490127) (lf 9731940491) (lf 9731940491)) (node (lf 3154436111) (lf 783712100156801052) (lf 3154436111) (lf 3154436111)) (node (lf 63228026183699) (lf 882810539720867852) (lf 63228026183699) (lf 63228026183699)) (node (lf 8255332403) (lf 1044909887320621064) (lf 8255332403) (lf 8255332403))) (node (node (lf 10182728842672787832836) (lf 3244411) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1515577) (lf 1080966172666970156) (lf 1515577) (lf 1515577)) (node (lf 9224371956382669815962) (lf 1098983323579875366) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141303956054201) (lf 8560054943508725055508) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14698111123) (lf 8043465042451602014224) (lf 14698111123) (lf 14698111123)) (node (lf 138551150198940) (lf 102266795671606) (lf 138551150198940) (lf 138551150198940)) (node (lf 7852597349) (lf 1004423675799896124) (lf 7852597349) (lf 7852597349)) (node (lf 2105591) (lf 828755795293700138) (lf 2105591) (lf 2105591)))) (node (node (node (lf 7305658333200028598407) (lf 3440941) (lf 909834882237677636) (lf 7305658333200028598407)) (node (lf 1368103) (lf 8264843990133075312664) (lf 1368103) (lf 1368103)) (node (lf 14698504331) (lf 9298240000213807661152) (lf 14698504331) (lf 14698504331)) (node (lf 13429788193594314358828) (lf 1062970465587028060) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 13892722831) (lf 3211609) (lf 13892722831) (lf 13892722831)) (node (lf 7583686673) (lf 8855256896282189807644) (lf 7583686673) (lf 7583686673)) (node (lf 65426915254355) (lf 1062926485121916940) (lf 65426915254355) (lf 65426915254355)) (node (lf 139104933028083) (lf 6272640659568023879692) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12282175639) (lf 107212047745040) (lf 12282175639) (lf 12282175639)) (node (lf 136901614297241) (lf 1135020364117164076) (lf 136901614297241) (lf 136901614297241)) (node (lf 16980353181) (lf 1004423674591936554) (lf 16980353181) (lf 16980353181)) (node (lf 16980598971) (lf 8707691946493453205524) (lf 16980598971) (lf 16980598971))) (node (node (lf 86322065875085) (lf 819734300642869264) (lf 86322065875085) (lf 86322065875085)) (node (lf 1153027620231151800) (lf 8855364999165921312826) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449944167) (lf 1044942878508122180) (lf 7449944167) (lf 7449944167)) (node (lf 8658067569) (lf 9003074050948594499626) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 155659) (lf 3187075) (lf 8560136028093227171896) (lf 155659)) (node (lf 221207) (lf 9297942718657935556624) (lf 221207) (lf 221207)) (node (lf 1630279) (lf 9150666030031676768320) (lf 1630279) (lf 1630279)) (node (lf 1621357445551800420) (lf 1062958370959122502) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 1253513) (lf 3350935) (lf 1253513) (lf 1253513)) (node (lf 15637880969) (lf 100065759117336) (lf 15637880969) (lf 15637880969)) (node (lf 44535523139655) (lf 1004410478170505224) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943791) (lf 8559919828922833928200) (lf 16040943791) (lf 16040943791))) (node (node (lf 88520417976457) (lf 3342691) (lf 88520417976457) (lf 88520417976457)) (node (lf 1089973376620322962) (lf 8265123215508996046876) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 53332287348761) (lf 1004423673115541524) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577781975) (lf 8560117989505461846028) (lf 16577781975) (lf 16577781975))) (node (node (lf 84628054252200188107210760) (lf 117660831105068) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 9224227824150619963546) (lf 8043600166933097791534) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1153045214564942040) (lf 846777889243758648) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 139105067245789) (lf 9002983966861419020308) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 1409392645) (lf 3293453) (lf 1098979471933440056) (lf 1409392645)) (node (lf 1826959) (lf 9298023783451228373008) (lf 1826959) (lf 1826959)) (node (lf 15637995717) (lf 9150593980134220103758) (lf 15637995717) (lf 15637995717)) (node (lf 16712081641) (lf 1099000918181838922) (lf 16712081641) (lf 16712081641))) (node (node (lf 13624270987) (lf 3260743) (lf 13624270987) (lf 13624270987)) (node (lf 4094009387) (lf 136349643374616) (lf 4094009387) (lf 4094009387)) (node (lf 8781650092016033906830) (lf 1098953083654496264) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1153054011731837160) (lf 7969822176946659196936) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12013707411) (lf 3178869) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 864791188308672556) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398278219) (lf 1004406082137194534) (lf 51133398278219) (lf 51133398278219)) (node (lf 113643749955258445145505848) (lf 1044912086343876620) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 7969822190145161560200) (lf 15033172003) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 68723839311917) (lf 119858445107246) (lf 68723839311917) (lf 68723839311917)) (node (lf 106994141370981130044981282) (lf 1062954527768805432) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445872513900345000124) (lf 9002857875967457067046) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4764852231) (lf 3359007) (lf 8707755018878469062716) (lf 4764852231)) (node (lf 15100813469) (lf 8265123208911926280208) (lf 15100813469) (lf 15100813469)) (node (lf 58829979639883) (lf 136355548954736) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943819) (lf 1044957723190165586) (lf 16040943819) (lf 16040943819))) (node (node (lf 10537279629) (lf 3244369) (lf 10537279629) (lf 10537279629)) (node (lf 131403384971407) (lf 927827290380140572) (lf 131403384971407) (lf 131403384971407)) (node (lf 12470512453668770955282) (lf 1004411577950584844) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16443662547) (lf 8707908112678497615880) (lf 16443662547) (lf 16443662547))) (node (node (lf 702645114753925252) (lf 3441021) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 35737953558553) (lf 963875879145439276) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718605853) (lf 1004406082405629994) (lf 68725718605853) (lf 68725718605853)) (node (lf 9187586568371679461560) (lf 801722102901522452) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1286173) (lf 9297843639466133225488) (lf 1286173) (lf 1286173)) (node (lf 516151) (lf 113261912113206) (lf 516151) (lf 516151)) (node (lf 7852564549) (lf 1099000917242314812) (lf 7852564549) (lf 7852564549)) (node (lf 2056439) (lf 9002839863767970807850) (lf 2056439) (lf 2056439)))) (node (node (node (lf 9739988966106397196292) (lf 3309873) (lf 1098986069003206724) (lf 9739988966106397196292)) (node (lf 88859811120685952352403462) (lf 819738698689380376) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15906463941) (lf 122606687084582) (lf 15906463941) (lf 15906463941)) (node (lf 139104396091621) (lf 1062977062656868447) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13892706439) (lf 3539291) (lf 13892706439) (lf 13892706439)) (node (lf 7583834129) (lf 9297996768450533867548) (lf 7583834129) (lf 7583834129)) (node (lf 103367511432038939215151174) (lf 1099000914021089292) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 138555110105330) (lf 8707610877302113878028) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 12282159239) (lf 1080943082922598416) (lf 12282159239) (lf 12282159239)) (node (lf 16711622809) (lf 16107044908) (lf 16711622809) (lf 16711622809)) (node (lf 778331) (lf 1062972119015325738) (lf 778331) (lf 778331)) (node (lf 16846250171) (lf 7453331363877431509012) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506840682645) (lf 9664036880) (lf 121506840682645) (lf 121506840682645)) (node (lf 565315) (lf 9150566947541339553850) (lf 565315) (lf 565315)) (node (lf 7449927751) (lf 1062957271447494724) (lf 7449927751) (lf 7449927751)) (node (lf 8658034785) (lf 8560118010396182773810) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 7969876246530466807864) (lf 1204357)) (node (lf 1319067) (lf 8264961079325340647440) (lf 1319067) (lf 1319067)) (node (lf 12027736550504854511682) (lf 119860592590926) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136905372803303) (lf 111063492853834) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 2885787659) (lf 3506497) (lf 2885787659) (lf 2885787659)) (node (lf 58827026571307) (lf 105563317338136) (lf 58827026571307) (lf 58827026571307)) (node (lf 43435743043599) (lf 1004413776705437704) (lf 43435743043599) (lf 43435743043599)) (node (lf 8855513644349823500462) (lf 6936642379230459625480) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 87970662170764) (lf 3260777) (lf 87970662170764) (lf 87970662170764)) (node (lf 4094058517) (lf 9150666010240467468316) (lf 4094058517) (lf 4094058517)) (node (lf 1549291054346977304) (lf 1062930883168428052) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 2039929) (lf 846753701128798220) (lf 2039929) (lf 2039929))) (node (node (lf 119309428007063) (lf 131948911886371) (lf 119309428007063) (lf 119309428007063)) (node (lf 35738222026797) (lf 9297978763947629002798) (lf 35738222026797) (lf 35738222026797)) (node (lf 1153045214564909216) (lf 1004410481391730744) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 139105067049149) (lf 6936741474914936373286) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 10000343173) (lf 3326229) (lf 8707836081472738623544) (lf 10000343173)) (node (lf 2214830097) (lf 8855364976076177129488) (lf 2214830097) (lf 2214830097)) (node (lf 15637995657) (lf 119861129461846) (lf 15637995657) (lf 15637995657)) (node (lf 7449976939) (lf 122610042732624) (lf 7449976939) (lf 7449976939))) (node (node (lf 24740957921293) (lf 3195211) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926403964941) (lf 8265123213309972791320) (lf 59926403964941) (lf 59926403964941)) (node (lf 62128917192721) (lf 860278797688422412) (lf 62128917192721) (lf 62128917192721)) (node (lf 140753663541480) (lf 846751502105542664) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 12013756563) (lf 3375481) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669491) (lf 981884780365135916) (lf 135802102669491) (lf 135802102669491)) (node (lf 67626072694859) (lf 122606687223846) (lf 67626072694859) (lf 67626072694859)) (node (lf 136905775554745) (lf 9003056020057410568204) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 6107127819) (lf 1117024662070427760) (lf 6107127819) (lf 6107127819)) (node (lf 8389107741) (lf 138550143057966) (lf 8389107741) (lf 8389107741)) (node (lf 1876163) (lf 882810542942093372) (lf 1876163) (lf 1876163)) (node (lf 1056891) (lf 1062940778772955174) (lf 1056891) (lf 1056891)))) (node (node (node (lf 10134560903) (lf 3522847) (lf 1062952873400860732) (lf 10134560903)) (node (lf 12953329809) (lf 9298167898639304491024) (lf 12953329809) (lf 12953329809)) (node (lf 12175256455500754599946) (lf 8855419057754612645974) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15772246187) (lf 1099000918718709842) (lf 15772246187) (lf 15772246187))) (node (node (lf 3154255887) (lf 3162451) (lf 3154255887) (lf 3154255887)) (node (lf 1071961176664260750) (lf 1080949679992438812) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 133605092909203) (lf 76972189941772) (lf 133605092909203) (lf 133605092909203)) (node (lf 16309182643) (lf 6272559594774731063308) (lf 16309182643) (lf 16309182643))) (node (node (lf 85772108734596) (lf 3383707) (lf 85772108734596) (lf 85772108734596)) (node (lf 8120705081) (lf 1116998268757737516) (lf 8120705081) (lf 8120705081)) (node (lf 1567320846489067548) (lf 1004411579963850794) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 8389615707) (lf 7231952420594004721684) (lf 8389615707) (lf 8389615707))) (node (node (lf 33537050976269) (lf 7084252365015470014480) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564855) (lf 131953610063926) (lf 1564855) (lf 1564855)) (node (lf 1908965) (lf 909834883244310596) (lf 1908965) (lf 1908965)) (node (lf 2023663) (lf 8707709972986590625834) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1188963496839159814) (lf 3424565) (lf 1044953867785797712) (lf 1188963496839159814)) (node (lf 12282290311) (lf 963853888912719896) (lf 12282290311) (lf 12282290311)) (node (lf 15906463885) (lf 860264503768612872) (lf 15906463885) (lf 15906463885)) (node (lf 1135039063399416036) (lf 1099005867393450088) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9346855575561) (lf 3318163) (lf 9346855575561) (lf 9346855575561)) (node (lf 1369155863667130384) (lf 9298023790048298139676) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 119311441748167) (lf 1004400583371014164) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147507) (lf 7231889365801174908940) (lf 8121147507) (lf 8121147507))) (node (node (lf 1253401) (lf 1116971880478695440) (lf 1253401) (lf 1253401)) (node (lf 67623924949019) (lf 1117010363385823276) (lf 67623924949019) (lf 67623924949019)) (node (lf 1827035) (lf 1004403883919212594) (lf 1827035) (lf 1827035)) (node (lf 68727732019293) (lf 9002857866071852417044) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 121508719730837) (lf 1080943082922672144) (lf 121508719730837) (lf 121508719730837)) (node (lf 1614019) (lf 113262583201856) (lf 1614019) (lf 1614019)) (node (lf 15638257863) (lf 1099000917779185732) (lf 15638257863) (lf 15638257863)) (node (lf 17249050873) (lf 882803388868755506) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1204363) (lf 3178761) (lf 891813886658396216) (lf 1204363)) (node (lf 1826977) (lf 102264245534736) (lf 1826977) (lf 1826977)) (node (lf 14430101703) (lf 138552290541646) (lf 14430101703) (lf 14430101703)) (node (lf 1908967) (lf 1004421477716131914) (lf 1908967) (lf 1908967))) (node (node (lf 2885902347) (lf 3195205) (lf 2885902347) (lf 2885902347)) (node (lf 90068884532266470469812234) (lf 9298023787849274884120) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 100949364644899552838074382) (lf 1004418174752014344) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129722695761) (lf 6936723444023752441864) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1812111379) (lf 3195245) (lf 1812111379) (lf 1812111379)) (node (lf 7852236857) (lf 864786790262095916) (lf 7852236857) (lf 7852236857)) (node (lf 136904298930391) (lf 1099000914557960212) (lf 136904298930391) (lf 136904298930391)) (node (lf 66528306077753) (lf 882782498147827724) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 119309428007061) (lf 11677491246) (lf 119309428007061) (lf 119309428007061)) (node (lf 4094124061) (lf 7896071250339426730030) (lf 4094124061) (lf 4094124061)) (node (lf 876647) (lf 101161445752888) (lf 876647) (lf 876647)) (node (lf 141304224653501) (lf 7969822193439333613606) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 13221601413) (lf 3490073) (lf 9003002001051137835064) (lf 13221601413)) (node (lf 4362346521) (lf 119856431841296) (lf 4362346521) (lf 4362346521)) (node (lf 15638143113) (lf 138552827412566) (lf 15638143113) (lf 15638143113)) (node (lf 7449960523) (lf 127550328922192) (lf 7449960523) (lf 7449960523))) (node (node (lf 9887652997286160605194) (lf 3359055) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 59927477723149) (lf 9150593950447406153752) (lf 59927477723149) (lf 59927477723149)) (node (lf 1513271053890756624) (lf 1004400582834143244) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 7852679251) (lf 882780299124572168) (lf 7852679251) (lf 7852679251))) (node (node (lf 1220629) (lf 3506553) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 1135007169977434156) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357895706) (lf 1044940128051331110) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141303956283577) (lf 8707610881700160389140) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10537361547) (lf 6715299469142098378768) (lf 10537361547) (lf 10537361547)) (node (lf 139100906021021) (lf 8855446057362144362542) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990851) (lf 103360469008444) (lf 1990851) (lf 1990851)) (node (lf 1007711) (lf 9003074048749571244070) (lf 1007711) (lf 1007711)))) (node (node (node (lf 13355835527) (lf 3309863) (lf 9002983988851651575868) (lf 13355835527)) (node (lf 352291) (lf 702645107706527768) (lf 352291) (lf 352291)) (node (lf 14698537163) (lf 8855446081551400173658) (lf 14698537163) (lf 14698537163)) (node (lf 110016824881924623630630956) (lf 1062972122102333528) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5301985295) (lf 3424599) (lf 5301985295) (lf 5301985295)) (node (lf 3154485265) (lf 95667980976156) (lf 3154485265) (lf 3154485265)) (node (lf 1089990970752647314) (lf 1004423672578670604) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8121131123) (lf 666609716033650700) (lf 8121131123) (lf 8121131123))) (node (node (lf 3691175955) (lf 3539327) (lf 3691175955) (lf 3691175955)) (node (lf 106115288719513) (lf 981897974504865836) (lf 106115288719513) (lf 106115288719513)) (node (lf 14832853149) (lf 93464864358442) (lf 14832853149) (lf 14832853149)) (node (lf 114248065300118170422165562) (lf 7748461254658811691028) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 85835946946058649289785356) (lf 8855139796094808195088) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 96718788228421268288241696) (lf 9150666024534118629430) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443547845) (lf 1004418178778546244) (lf 16443547845) (lf 16443547845)) (node (lf 1958079) (lf 9002893906963499352106) (lf 1958079) (lf 1958079)))) (node (node (node (lf 10268778631) (lf 3424567) (lf 1099005860212703312) (lf 10268778631)) (node (lf 1368201) (lf 1116976278525018136) (lf 1368201) (lf 1368201)) (node (lf 15906611341) (lf 1004393985495842824) (lf 15906611341) (lf 15906611341)) (node (lf 7449960527) (lf 5460866824533992112136) (lf 7449960527) (lf 7449960527))) (node (node (lf 18143082815497) (lf 3473761) (lf 18143082815497) (lf 18143082815497)) (node (lf 63225878470707) (lf 8855364982673246896156) (lf 63225878470707) (lf 63225878470707)) (node (lf 135804116164807) (lf 882810540257738772) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986798679) (lf 8560090967907697573900) (lf 7986798679) (lf 7986798679))) (node (node (lf 48930482233365) (lf 1080971123154092056) (lf 48930482233365) (lf 48930482233365)) (node (lf 103916399648923) (lf 1080987063388209196) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555800657) (lf 1004411580500721714) (lf 53332555800657) (lf 53332555800657)) (node (lf 68727329366077) (lf 9002902902068126203924) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8117414157133615939732) (lf 6862972500923845558288) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1613893) (lf 123158187999296) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 108858027147334) (lf 16577781927) (lf 16577781927)) (node (lf 17249018097) (lf 8560262125584258891826) (lf 17249018097) (lf 17249018097)))))))
set_option maxRecDepth 524288 in
private def p34491 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18f41f7825f012e00c414f90e30811229647b88a4a26f085c11081aca26b17843765133807a0992898c7a70ddd44be4538837911e20da896c8090b2944ae404825b07d544a60728116a24f0f04892c7fd07d5448e3f583dea243095c1f5511f87de10162e684048803025c20050bd8b9642f288ed0ff0fee1f8288dc3f90af615e421550ed84b243b288cc8092231046e051829c822b046c10d8114a23315d412d8596835f06bc83685cf210106be2e585cd20dd06ae0d58219035d445e09d84e0865f0f3c1975115805a101403891138ea6227a888c02d0809443e1fc805f01e210aa886c4d5182d442e10e822d0225442647d8847929a211a883c253220b05a40d651038a26433a87fc7630ec2170287ac25721db039408c50e787a6200c1b083eca1b70f4c1f6503987f2095c08c805f01ce10aa255c57b01e212aa818c8971203240c480502584ae04627f6c03b21860092490c75d03720dea430c3d50ede1a143f048218dae04ec185420581ca095c08842038406085c10248178b5e43fc332480f8be2014c20e4753928a208203ec07d0bae40d22d5c03b03e6055203ec07d0bc616aa3a7c7530f8e1d3a2d6c7f90f5516ae302844a8a5b1df433244018052040c05e407da1da14b42d5807d0b86100444e880f10c2205c78580a91f9617742d648b5915222722d6c5e1207214b43608fed0b5a169c03e8091003e40dc15985b51169205e2f090390a5a1b047f685ad0b56169c2d0807d0122007c2e185b50bba438481b889d101e218440b8fcb056e22d614f885986e60c3240bc03121ea43a415f900a8a5b439c03e85c30bc6405c87088a1102e14b44909025016602ac7e58f0b0c7a0adc87e452d8bc61814813869f10b2203c296844090b3170c48888588a5b18ec03e85e3202e0fbc048801f003616dc2da85b1116a235c22d84590a5a123421584df09c6178c80b83ef0b6a369c81890db099a04a41858feca20316bc87fc91d1286241a87ec6a10cc1244e34f88138c76198203ec07d1e16244c40950fb87de102285ac63d056e1982409c5e3202e00c41f785c30812204c44f49138bba1a8481b407d8bba40dc03e900b216a1a842ee90370bc240e43bf89130cc542d680585dd057640da489c5c31026247a32fc6a10c1d01f66d38da5007201f42db80250cbe3d842f1901707de177481b85e12072170c86f889f0d42204e409891310b309fc30785ed1f3d197e08781f321860434069407d8b6e004c00e807d0bba40dc32f900b0bc6405c01880331e163d840f9807b01a5197e2e185e12072011402c8f9f00b640842f5801d00fa197c7e582b50c7a1dfc42c880f2169216615a863d000609742da885910c209b414f831906560dcc1878fec8cbf01f402b80550026178481c85b31b4a369c2f185dd202e40dc01880331e163d8415482c30cbe43e606981e703da08c232fc0f50cbd43de1c1823080fb01f47e580591f3e178c80b805b204217ac1f880450b86101444e880f10b209742d982a9058609aa87ac5c3080a227440789070bba40dc2d790f30d821dfc7f690e9201501f62f190170bba40dc31e805b20420fc42f090390b8601f480582b50efe43ce202866521e32284877c935124101f602c8f9f0bc6405c2ee90370c7a016c810825d07e2170c159807d1e16025c202889d101e2184162829c80fb015c02a80131b4a369c087823103d601f4069410f83e2043c06950ed8bc6405a871d0e310c143ae3898173068143a62da837d0619439e2ee9036a1cb22d4871c943113943861f78400a1bf173c0198408a1bb1b543b8830ca1b71c4c0b9850491db08ec10a8589109e255c47c4835924e20d2428c53f042a23b44a68850a1b31ccc39d87e0a1af057437d818f0e5e435641f8903127d434e10d821905b21f5c1a150d18d160b62867c3cf02b61bf4198872f10f6255c49b41578eca150a0a8c157002e054235cc0a901a5199e2ba85968cc7199c2cd86628d671acc3e486b8a19b18ec332486ba02209f47d6465f8d42171415d877f05ea21ac4368813102e247c48a865f0b3e183a861c12d025608c23dad0c310b112ae34a84aa85af0f6416b47b38f661f143da50b78012000c85b50cb8af612aa864c5d70bc241ca458c8f71161431e4a188b49153203c45450c5800e00042f6826aa187250c48850c19286218285fc8ab116d42f63bf866491b705a411848199032236a85dc009000217ac20d50b99026244a455c813115542de31d8458a16b2474332485b928a216a859c5d70bc6177483842d387b20b4a858c94310b142be3f487f30cb942b62f68610a157092c06581fca15305b40b88024979b05bc0b58024953b05940b1802487d70f4c1f54a938aee117c25546f5877609341f54083825e0c2a03dc07b01060092377c6f50b6a1bba546ca93153a0d641a68a8c953b2a4c5e6834b15392a4e1ab834906aa2a4a7ebc2bd05623f5a1cec39d074e0e545a1439d969a0e745f050a7948a29042868a3ca14b1aac3539040a14704bc368830aa14309240b381aca13f171c38f86e4a13b427484f8feb063240ba84fc31f06223ff284ecff1200e0c5482c509b8b760c0c13d50998f9a1f140e0838ca12f1a9c3559060a12b1a9c3559000a127403c34f9010a12301740308230a11f0b941778a0ca11b00ec0aa440387de100a845c24707bd) (ReplayFast.packedGroup 6 0x15848d151e385a60b6434782aaa3c319cc8e351b18ac21fec8d851df845206928eecbcd0685476e3b88546a3b31a2c8ebc6310d6d4756129836921b5474e04690f4a3a302241288110a39f059c1a043058ed607141828390a39b20841c851cb909220f40c651c9839a15128e3c6310d65254e4268952a38b023408a51c38c62434a8e0c301067946fe0b38342a37b022c8c451bb85520e422b2c24f0aca16528dcc5610b2946de1118112a36b10d408c51b388be15128d8c25b0b2944b6127912ca35f07343b88544a35b107c25451ab883e12b43eb8506a353039416b51a7a212078a8d2c80d1139468e12c8594a3431a2c16b519f8d2a0b5a8cec8191145466e11481aca30b24c447d43ed87a60fb28a5c52704aa199a896c5630b29448e452885290cb219442a5115903a23e2888c42b0889015602a80570461440e12990daa1f3085448650f38d121aba86bc41f0a0d434e34486b6a19f1fa42a88588a1171ae406980e905a5257e34582d492bb04ec36b830c92b7004c00e815492b302d408a495787b246124aac03b21f123b62b688ec929b0fbc879494b87b2452a4a3c3ef2229251628890d692870d4c867452d8b9614b249ec3532205101e0168406926b15d4896492b8796448a481c3ef2221046e322811a88030adc20048f7843a434a087c035021d0a6e12f829a853b097c14e445d87e611722c5c56d0b15105e1f88416883b0fc420e4331879e0cc2136c25d04d909a612e826884d70974135426f84ba09ba22cc3f308b1231e1e5908a87bf0f2c1ef489b8066100a266c3f5099910661f8841888370fc420d44c987ea1322268c3f509a1132e1fa84ca8a7f15bc29f449b8ae6126a427c89b109d226644d8898911b226c44648839136220a420c89b1081085648182149097240c425488f9206231a41fc903107d0046447801090e3223c4384831911e20c2413c88f104d206e47b881a91a723dc469482f91ee20ba462c92b118921de49e887691bf24f446f4931929a252a443c94d110d21d64a688749213255c484481d92ae2072475c95711d523764ab88dc917f255c45f488592ae221243dc95710f5249e493893091eb249c47a48e9924e23a23afc9350ebd06ee49a81ba91e724d447948cf926a233a45cc935117121b649a886c905b24d441648e7928a239a466c9451199215e4a18856901b250c40648d79286235a3e1c95b0f85243e4af87c2921b25743e1490b92b21f0a484c9550f851d7e4a3875e8b5f242c2d74907921216ba42bc9070b5d215648785ae90a724342d7421590aa0852427c8570429210e4298214903b213c10a41bb908606ea008c81d0021206e40d8010902b2054008481190220042406c80d00210de61e6837886f70f341bd44ef8ae213ba279c57109e513c62b884f089eb15c427a449f8ae6127a24cc573093112762b9849c88af0fcc22b445b87e6116a22ac3f308a9133e1fa84ce8b1315b42c445878ada161a8bec24722f945e61ea917882af15dc0ab45978aea165a8adc3d322b50fb612d83ec8b2715d42c9513d8af244f28afc3d522bd438e32290e2a22f1b5c88b50df87de437a490c3cd1241203e1f8880ea1a30f6486850c98bc6432216ac3d905a90b6e1ec82da895f15ec257446b87f611aa254c57b0951129e2bd84a6895b15ec256433f87ae0cfa1a1c3d706850d161eb834489b30ff426c439187aa0e421c5c3d507150e261ea838889c30ff427044db87fa136a284c5790a11141e2bc85068a0b15e4282433d87ae0cf21a0c3d706811bd61ea86f488570fe421544df87fa137a280c5790a01140e2bc850287cf0f4c1f343e987a60fa21f2c3d307c92a4e3448a928a8f15dc2a345438aee150a2a2c5770a8916462ba85908b1f15d42c745958aea16528c1c3f9230545fe1b3917e8bff0ff42ff5127849a449a875c3d721d546662e986eca32f1a2c35b5195831a464e47e883d927a20f28c8c03321f5463e2dd86eca31b2204470c90311c121fe49e887ea3171a2c358518984a204628c3c8a5126519be12683ea8cd319a433785c0a30b1f841688230a3070194300842aa30303b40748024a2ff0f5c3848167068145f62b687f50b1113761fe84dc909b226c426517b84a206928bcc767071516362b6858ca2ef1a1c34285c0a2eb0f5c0b3833ca2e723f449dc93d1275137636b84dca2e315e438784250a0d137609d84dca2df0fec32b85c0871b0f541c6516d842e08840d245938a4e09542c94865911e21928b5c21f045606928b4d165049208840ff51678af215d429545ff8aee15e426c45fb8bfe17ec3f05165849206928b1c2e7174945861fe813109b9457e3b3838ca2bb18f412f82b5102d456e3fe83e8a2b30ff426e51579232209647b8824871f0f541c7515587aa1d9c1c751538cae02cc15551518fca1b843c342d987b20b628a7c3d3049a0f9277dc5e104c93bd677d8ef505663c6a77dc2bb055e3bea7ebc2b91fad45362e486108533097c04b8298a2970b548a4c6930d1e170228dc4e50a350a7e12f8097053d165e402859688130adc20443ed90120fb2203c5c9080d451e13e834104f54516082810b1d093a867508f4303063f2a8a1c041029945063e787c50ea144fe3f38786a27b05a4282513b87aa1b343688390880b00c42025139842e08840d350e384be028c14f44098b9a)) (q (ReplayFast.packedGroup 6 0xf5c51182fd143133c69838dd10bd609f46ca8d850c221c7c6f985e119fd2e2e3e687db009a4ca40398b8b1df61d2a5c5c17707ae0f4c5c58cf11b930d4c1ad8b2e97170f641e982e905be2e2c5d24dab87aa0f5c1ec82a725e60a926c2c27d2666379c2e68e6d0b9e39cc1ea83d31b564c846c2831125ca3722999c5c30b92171c67fc27d1b2a099498e8041062633fa998c15d253e4cbe86a818ca65b17643d186eaa657150426c5329809a01d2993c5bd0dd94bc60bb92f081730404406882901714c96009801d02a54c8e026818100e94c861ea83d707b20c2418385bb263f007413d531d87aa0f5c6f993031af54c6e05482aca633025c05e5317a60e0f5c1ec85e50bd609ec02c8c90a62b0f541ec865701660ab2989c63d10ad480e9018880a623144c62a48af903222ba987c50f18c14c362b980df04294c2e3ef87cd0d6e08b42568ce1199a3344984c48f0d5628da983c3d707b24c16300806504f54bfe3168748a5e716e400d827a9a8f061c03a4d438bd6105a69fc69f0cc12e2e1eb83d907a62e2c1a98a849a5b1b3c3754d27981e0d4c5e54d2387aa0f649794cf187ae0f4c65bcb57069e2cf263ec3d507b247f23ead2ff19e234b497f8d47260a31f43ea83d50f9a0f4c89983c30bc207e43d54c7d996e351c6a18cf10fbe08b43e6821d1a46349c144828b18fa044469f86b102021a84521530587aa0f4c1e252f58b8a43f2691c3d507ae0c4c1908d229a8f0f541e992f5078a33c4696cd2d07aa0f5c6a352f599e20f541eb92f51a5a351e19183171a47351c69193038da20c2297ad30107aa087411283d30f524bd2980c5dd22654bfe9058d4707ae0f549328d2325fe4c041ea83d307854c0690583d707aa499469180410faa1f341e982650bba4c040fb87ab07894c066a392ff863234b297ec09701814bee3ba86f286eb0dd431e829ea5f31e9437752f78f461bba8c6d18d257d4bd60fe83c2a5e702a415242ff85fe215a978c71706e14bbe2f5914ca5db13dc8b052eb811e06b2974c6c902521332973c13102a54b963d283c4a56b144495a52e3875624aa970c3cd0eb2242296fc4d70a114b7640391d4a5b71ffc31786b08da71b5436952d9900a468a96bc21b21954b560b481a6a5a71f1c3eb86b0a4c7152c3ab87e9047648041db9262a4db091406c926d0b194b46067824b04014b3e12983e4a59b012c01680752226100a965c6fb02ba1fbc120818d107220fc46e893f09ea1cbc964c40f0c0a1112963c1cd0ee2150a962c0e101c60092961c25523731fec8dc493584b624d22c5c7e90a96162a960c2590ccd4afe380816106614af612b92bb86d64ac295cc2d923c61f2437a52b787720e945a352b582ba1bec27952b390fe2222958c80321b54abe2c692ab110624127f6c0a91fd94ab62a78c4ca34f08ec0da854d234e162294dc35325354aae1a9815b0dfa0cc2954d2a920821c8484452a98e3a1c9482252a78a2230e2952c65b0f154a8e0b98508a3d309048f44a6b8a9629aa950c241031d4a7e37d872aa53b056c0ae8b34a537056c3f782410a2647a294cc23f07561fac1aa83dea52f0f540e08230958b07041c74abb958a152c55d5295819e0452617cc2f18ca29642598c32985f4a5425b84b5185d4a5652a84b114714a4e34a80f109594a460438264a30f173c87d91870dc94a3e2068264a51b4a2c941525982c24962945c01504c94a26064846309054a1e0549282a46f48dc87d5285811a0462941c64d05514a0615480ad0152045a8c9c3bf232549fe1a48a1aa22b1b443784845806a034a0c4c56d0a1e057488a858c81f706cc1e6823701f6077c07c8101108620f40c440fb9092211441e881d01f6062293ec5d90dd949ee025826ca4b71a5492d52798b6a44ca93bc655055549d63ab8788a397472c0f2527382d60cf2938c2d305422f32937c301230149b624d88ff918a23fa935c2fb068949a617e8920a4cf0bf41bd5265825e0c1a931d1850f0d4986197925f9106243a92ed18105b1496e07882d8a4b31c04197446788ce072c2a2525788be1f143e492558a8a088c8654bef8eb21d5c5f7525386ba436c3e387c9248149464a981e2a49f067c0a85243a4862912926c5c921f5490e9218c4ea4970b9c59452498076034a923c16921ad49161118544a47f09c416a82d30fae48fa921c2ed16e1490613882d9247f08a41a1519f81e2467a91ec03121f648ee05e8831114d48e645390faa46f184491ad0b9113d48ce034923184ce181414851ff849e47fa917c03700aa0092916d1850b1148ae1118118a453174c37851b38eca46ca913c423095148962d985bd0de1472615482a50cae4722911c5d72265488601c921f8bba099290ec41f0881486e10d83eaa433237447c858ca42f0c040125121900e44820dec1bd037e0092892c2572249464e0e09154832316348c98190a42b19944188924a4271fec3b387b0a4231c2c3f0520f8d06126a369c6d30fc14836126880707d5482e0208efaa413010413252078f920b62902c897240724042c652018aa21fa42c551ff900a16528fec64d054d47ee06791c491b715e446d51f9900a44b28fbc8070d6d47d64988892a3e7052c0a48024a3e3223c48651ef91be13d22b2c7fb0ac947b640491d4a3d7158c1278934a3d316348c9818ea3cf0d0c54651e58ff6) (ReplayFast.packedGroup 6 0x4bc8a151e784561f2c10f87d9005a31e40ce828904fe436c661874b23cd4cfe36785fea67704c426d533987fa445a97cd31d0b9243ec44e88a7113e42c441390b9262e4be499bccc3051209f463c8cb90bda012c672c60f19ca01ca97cc7170e3e4be46775321a642333a99ac5790af605dc0ce8c79265201d4667804b2643460c65c531d806632d498dc5dd24114c5e2e485790af64bbc6679183215a32e298ac6770c96120a985c7e90f154c2658593078a962c0a981c771039a0e3a972c63b254717346e8526184a60db486d4a6ba2e61caa532ca6514d6299a8dbc3630685442e91a860ea20317243ea50f1842e46da85fc05304d51a06135826d0d0242de37e9260910f221c1bd4e798b4e133a736c37d22a5390e8808d3e9c7b040c0614e27813202f20d0c3f5024e025440641978342065c1184e238bda012c1354e0d8132383270bc5eb009a106a706c63b08b10a7e31e82b7053d216e42d88109c131c4c9514dfd8856016c225486d84d60bd442ec86d10b936be668872a9adb20744484d698e8a44c268ac5d30d9e1d043784cff8f46176437942ad81220ab2678cd231aa133ae0c1807499cb0b9c1354ce18c7a199266ac7450de1334644c89409983453448c8cbb914a4382659c5b3264d32a6889807498ef0f541eb8cff061216d463b913319d531de66a83d707aa0c242da8c77064244cc6594c7787aa0f5c18383090b6a16f41ec801f055a1aec6548cf118ee44cc6634c77a2660fbc257825d198232ec144828b0c7a31dc67084070bda448a499cd69126532a667f8dfd19aa38247068d1519ca32a41908dae99530fbc25783d507ae0c242de8289051633446548e6d1c2e35b2706c3ef19aa12bc63e9301197638346608289051631dc6708e178096101c2f682c5113a42c41354e0d864232ca678ccf10b9e172c704ccc7260237b2678c3d507ae33c42e693031bfb33ac9808e789bf318f43304dd1a1f643c43304d69914a437a6aec04b1ce533fe1ea83d7260501be025818100dd33c617d931c99ab0f541eb926499a30f541ec931a999b18f42964ca5813214bc22d4c998bd601343078073096a106a64ac01f061d32462f58c8d8d3e183a5c5c5eb0c191f5639286108c1b1aac30744afa66a1f5430684af1716338413f802919492e2e3ea827f0c1a12bc5c587d5260e32340148ccd0bd6355448a90ef1ad218f431d8cd0991b12bc63b8b8b0cb24cd43ef822d0f9a087408886b1193112be2578b8a9903123c85b90bf21752e2e30687d504fe2e2c6408c91191a00b40148cc6991b32340188c7699231f5413f9335260e1f7c3e6846f22161adc6488ca5267631da648d3350faa4c1c0148cd4990333940148ca89717000c99a87d5260e2e2c238847d1c86389c7368e0d091e42ec45688b908b219146d58d6c97171f5413f93368c1b4cd43ea930726721834640827f04fa00f46488c8d1ba2379c6788d95123220945c54c918faa09fc99a87df045a1f3410e847d0d5e390c08c8e6d19521aac0858cfe99031834257d3390faa08b410e827f02321f7c3e693350cb21ac43ea827f095e1a846408cff0c7a18ec97284711c2e042c64a44afa66a379c25784711c4532063ea827f0fbe1f3499a86590d624c1c2e286a119fe3204330891f217235746fe810b192132061ec83d317470b7c1748ba2895f1f7c3ea9307045a113425787cd266a19643588e09194a38f4353848f021628da306d3350faa1f7c11687cd043a320413f81110d6218346528e6d19c2040467f86a71c79366605e8d7590561d4c039460d8fbe1f3499a87d50d6208b410e827f022209f46cc860d0c7a18ec6688c998d423262668ccbb262a334264cc7d504fe33fc0808105193133fe13e83d707a628ac50c932119fe0d246ba4d998fbe1f3499a86b1045a087408887d5260e38346548daf19ca17ac026810100e6209c48d8d990d56390a6ccc3d707a6184c5158351143118363068d698b8a1f54350866105660af46d58cba9abb17ac6aac5c50cbd18363ea827f260e248c48f882f2172357430685c50d420af464387d5260e32446aa8101262a02f404c8df89abb171466686a1190f17ac307460d923e42e4491882f123a43043ea8097056e0a7405e85c504fa09fc1eb83d30d420b8c0808bcb262e321c1a6860c9ab34cfc4914c81a672366499a87d5260e1f7c11687cd043a09fc63e81111aa235a46408d551976040423784ad1aba1adc9848d589b334ce499a87d5260e09fc6cc8de71c123294670846f02020ac404b8e3d1c464c6424786451052431c22c4d99a68211bc3ea827f1b324c2a9a0c7d504fe4cd46468cf1198e04041588919267f20bc98c530b845a087408893350faa4c1c99f8c7719ab3354085930aa67f1f7c99a87cd0d6e1f54983933b020201cc411882d05624c626ccc7d504fe08b410e8111260e4cfc2378d9918ee0134666533f991a01346e84d998fbe4cd43e687d50d6e09f413f930707ae0f4c99d804d020236646fe86ab14564cf61a48a18a67708b43ef84ad1922326464a86ab020a123c51b48638d6e045c3558105146d0dd61ba8863105e4bf299cc7d504fe1f541ff9337a66a4c1c222533585021f52999c6cf22b14bce1a789e6a5cb354498a8dd49ce700b46f9d0fb222601ca6c2c02d114e227c41390b900ea0d4c8a64cff87aa))) (q (q (ReplayFast.packedGroup 6 0x38941178575043e15dc2bd8c41182e390424784b31c1646d451f45db9ce20dd405a85db106a4e54241539d865a361a9cac8351cca0dd499f93949467040c2478a32a72f02d410f82270aee04fc0ec81fd0a5e2c0a41ad397106a34443d1935507fe1bbc67f85bb0d9e1b447278d871bfa0c4c3a28dac906b1e8c273935508f24cec72786ef19fe16ec2948dfc8bb739c42ed8e65263620d29cdc19f0337066c22551f58aea15dc62087cb0fb2396c3a4850d188920d673b8d1123ea393c9ce883511464e6a9cec123005e15d42bb81470646073c6e587a90ad147d62bc91f4954b445c552539ba1be4e5e23c8dea8bb739c42ed802f006234449cb8dea8bb739dc2ed939706ea15249ccc0b509054e5e1ba933b272b393c712852f0aea15dc2bd8c41182e39042bf848f1cb610b470545db9a224e546f585db251d4e560ec831b21be361c4539369106e393c0918146a7234c6c688538d8bc64a3a666c2b719990dd62bc857706ea393c2bd938d08d6007c26d538d86ea393c2de85fe86eb15ec2bb837519c602ac235935d8b6644ca6fec5790af6396c6fe935c9cdb15d42bb8b0b188e15346264375a71635ac7368d11263639c415b83751cca4e349c853938036451a9c8d20b1cee1df45b9538d9cda344498d83750fa61f2c55d437589ce39b4688931b1ce24e2c6b582b70c7a0fd41ba81f7271a1dd43d38e770b9611b43328deb271f248c4528404a71b15d42bb856886eb39c49c587d3044e372c1c7938d271635ac15b80970c7a15d42bb856908da073c0a48deb006203041ba88311b0e249418690bd0da239da9c6c7d30f96482c3d6538b8aee15ec9c4c0b30cae11aa9c3c12f270b1b441864e6d824600bc7368e7108de11cc6f58e6503b2051c41a937b9146100a736ce6d26f64e046f5813f016a08bc10f82270876329c23681fd1c82044c9c1c10313b54e06017812307ea44bc202537b9cda00bc091813f07ea139c9aa822b043e396c0d384e51c16051c41a8431114610146f54e6d8aea15dc0e781d903ae39946e58e6d1cee4dd63d385689cdb04fc273822b043e39b404781a69cdb075c6e581d91cca139c2368deb1c82437c190831b114e36b46c388310346329c2008e6d1ad54dc63ba856894cb006c06944e789ce396c117821f26e2338c5328e2526ea382c21a8e410226329c08189c294cb29943ee87cb08e64dea9bad37526ff123c72053758af62a828fac4dd154b0c6c6c344e7a6ea4d24552935526fa1d5c9ba86db0aea15dc53287750ad2152463a87dd045e15e410f82270ad615ec27284e71c16460c5558aa10fd247d49b881fb07261e1c4a489090d060b64543537194ca1f743e5847f26f547d63ec850b0f964dc43a8937d26ea15d42bb8a65154a1dd42b481f723ea372a9bec577155147d61a386db0fa615d41138aab23ea0e8454b8a9506c2428c1c653758a164dd2552caa50fba1f2c9bdce410d5e4dda9bcc43102254dde2ba857b26e72aac55084b11559036e06d80dd10194dc69aa85750af214ac9b98e5a954b29949b88aa50ace05429b8d3711a214dd69aa87cb0aea1f6472d874926e72abc2868aaaa6e3299423f8ce3154a159c3d48dcb03ae298a552ca651c8211fc1178575043e15ec5528ac10966045c4e74a6594ca39942bb93710a962aa29b8c57515554dbe10f822726db4c6c98081fc957f17848994a659562299473287d3045e1f2c10f8227157e34449b687ab26020a2467181fd0222329c0ec810113714db655f8e65043e089c2f0913303fa4d7a9b5d1671cb54d7e2ba857726bd4da62bc857726714d9e1be83c2a6b30d141b84abf8fa61f2c98d8abba4161eaa54fc12f02a529965328a9f1cee36b419093591a212a7e3e587d914ca1d2c73b8e650aea15dc55f8abb0dc236b43e5821f06ae436c54f4abf95821b8455f535f95522aac2a68a6294cb39949af8a6526c317849b04a658aea15dc53285e12266338c0ec9368a6bf39949af9366a6d3054468853678bc244cc67181511a2207645315365863a0c446889363a682361a9afc7d30f96087c113935f04024c043d8535fa6aa0f049af86e926c3482c9ad535f9b5a08ac2ba85790fb215ec2958a8d1cb60d041a184dd2306393c9aec4e51c154d6e10f8227226607f29acc7d30f961b6c98d87aaa6af14a437753558af22a9c9aa8e650af215dc61b857518721534580822f043e39049a880cf26694d562bc8575187215ec60a9355187612c472053558af215d461c87dd045e1f2c10f8e410d5e4d4423f9334a25f44bc0a353538a2e239e473889ea6a315e42bd8c15096628f29a7d283058a35aa9a6c7dd0f961ada9a5c7dd0f961ac29a4d33f1c9d4d1e4168822a68b09f416c53358116044a97cc04b128d47d612387f50eae152c1d592e323ea1e1a8f3d2f9266a479a9a1c2c504d54c5e1448c78a3cf479c66e8ce319de1c7498b53378af215dc35d86bf19b64c7609884e0a62f172498b8919114a4c7487d52f999c6479c65a80330b9243ec44f90b9262e32d401985c921f6227c85c88a7104e22748588cdd0e4a4cda8f3cce30b924be466291e7196a00cc87d889f21724c5c38b9343064633ba9a1c5d90de21b4418b8cbea3cf479c99ac5d92411479e67185c90aea15e48f390fb114e227c41390b9266a4c5c38b852aa67715e42bb933aa683) (ReplayFast.packedGroup 6 0x389404c83b5018105ee72d88a71062227446b800d267e393c0388c750f9615d42bc856b0fb215dc2bd850f0a2630544d58c37187a1d442c08c3f0a9639942b481b9039e0b24712817b1a221de42ed8d870d9213320bdc7570fd2143c12088d707ea048c0bd84cd01b61b0c4278905121e12442c54581868e01c428785790a2630f42bb8c37135615ec60a824111ae003499f8e4f07ea31d42b585db099a036c3648d870ef234440bd8143160223ac1c987a7078239945fd85330b0235b41ef48eb843e089c2b381fe8ef300341b290a28bb7003499f8e4f00e205dc273c11d02464d5468843758aee15ec615852f08e23892006c00d1bd60dd423d8e651cee1f743e987cb0aea15ec720847d1ce21eac357877d189a307c2588c5086eb00346f580710f9615d43ec83750876396c3a484e70a22143c62544e79cee00346f583750876396c3ec87cb0e92139c71287d30aea15e4236846f1cca390473887ab0afe1df462e44e78862382c03885790af639042478c1d0a2230521bacce3001a37ac73b87d3045e1f2c10f8ca706ea3894720811308da11bc0818e651ce21eac3be8a4686eb0dd46538ce3001a37ac117821f1c82044c081848f1c16176c2738e650fba1f2c2ba8a41096211e43578a428dff15e42bb84db0bfe007437cc5bb2235139e2a4852f09ce393a2edc42d0bb5139e7328ce3043e089c99d8d1103fa07644ed4375994e338c117821f0af63904089809d820628c2007c74b22cd003600680331a2200c46718e77001e36b418f939f2669003e0168289194d003673b85cf00e21f2c2ba87d921f6227445388a311ae21c4493800f06ea1afc0068123099a139c372832102860c8c6d686f90dfe0274285850f0e92312a37fc7dd045e1fac3f387791ce24c042ee8ce304ca0a2413e8015194e350416c8101269e0bda37cce770aea39942a5877d160a4dbc738409d9b961d5c3ba807121f6227446b84cd02ba229c41883ef18ea15d42b585770af615242b481b9059207e47128ce3013a026460c89af0176113c06d880d10ae08f442184130dfe47ba0dcc539037238949c5847308ea35ac738840919c503de9c58d6a813b09042c488fd11f220f4475881d031e14fc04e80f70175139e0388e7706ea1afc2e790fb113a235c0068123099a05dc55242c9a71611cc23a8d6b1ce2338c137c2b725f9049604e804f08b216a4008400da3ea344473b83750d7e003c2e790fb114623d444e88d7216222a41ff807102ee0d64370930f1cca14bc2998e25271635ac00693110aad003603882410fde144c273857900e2144c3f7824118ea15ac2bd84cd001a04940c68839107e207449f872f0df21bf420e8e0b23063504164826ea61f39dc0388177261e07dc6e583191b0e04bc9aac04102a54c3e038817702a147d66888e7706ea1afc2e790fb1146249c453883100e205dc37291f51cca4c3c738877f1b964d260fb8150a66b01c40bb831526c54c3e6888e6500e205dc9879311839e0542987c47f08e6338c7208e250132041405d51f58efa4c6c73843759cee15e42bb8374801f39dc2bc8577001e0dd61ba8e4e917b237c42145db80e21f2c2ba85790fb215dc72d87490bb64c3c62c45db8aea15e42bb851126210dd61fe91171b0e4cec1ba400f9cee173c87d88a3124e227446b807102ee1afc26484cf0246003c45e85db0dca2a9638b851126d522f603881770f961f641a3874b117a143c9b548bd8aea15dc62045db80e215d42bb8c4102ba090428787e9024f46542c4400f9cee173c87d889d11ae1afc26781231a22049c08e800f00e213240ae88a3124e229c418817718ea1f2c2ba856b0fb215dc2bd8c41182e47d4120850f22ce1c5c3a586e5068e15440c6815102a620e4068881d19c6036405d44e7928a01a496540fd80b6446a038c5db0cb21f743e585790aee390435780fd09ce01c49ca437586363442038c5db00e237ac2e69355098a130c45e8ca706ea227487043758bb601c46f585cd06ea389431d83f30af215ec8638459091e382c8c1805b1a82446c12e85e510ad22f62ed80711bd617341ba8e250c760fcc2bc857b005a240c44e90c708b2123c70591831a820974025880c89cf176c1ba8e250af61144084c6a7183501c6038847b0fba176c32c87cb0d5e39041ba8e25045e15d410f857b02123064624848f096a382c9bc8a4082131f742ed86590f961abc72083751c4a139c117821f0212123c25884b31c164de45214109845e087c2bd8c1b096e4cd451840fd8af615dc60b857518821f743e58e410d5e20d2038c0fd1c9e01c473b85db0cb20dd471287d30f9615dc73287ab0a5e1df462340fd8aee15e40388e77267634441fb8aa480e34d2436d85db0cb20dd471283f309ce4d5463a87dd0f9615d42b5857b2742396c21d8ca7241634448b5812300560d1c3a2842d1c821abc70584ed09d6123c02693a3117a22dc41388ab00e2106c07a810901fa169461780110e5a028449d8842a7474e8472d8e4106ea38942168e0b091e176c31d84551c1a14bc671847b1cc94e8627393550456087c28584e51c1610c490581a6a73f07cc6e545db8af215dc2ed93959c9e0ff488b933b267e361c688831b1ced20d62588c428bb7176c6718e7106ea38942ba857708fe399429788351cb631042bf8e40906b0dd4712852f06ea)) (q (ReplayFast.packedGroup 6 0x5ec04d8e0682f738ec05a822f0af2087c2bb857b230610c469e81131946097402593510052040c0398a3f103e131440641259c7602d411785750af2087c61c84e51c0e10c408981b7194503de99f80b5045e15d410f857b01ee392c719857f1832123c7018431022606dc64f40f7816a14bc1178575043e15dc2bd8c17188203dc2bf848f096638149bc8a3e81ef15d42bb8c410af230dc3e587d91c6e14342878c4526fa0dbc3a8409f816a08bc2ba8579043e387470f8e211c3615fc61c84e51bf610c408981b7192d025605a933f045e15d42bc821f0ad615ec21d842d0226027c6398e1d1c42386c64b8dfb012a040c2998531148228c451e85830b0a124c24a84eb09da43e204fc0b5045e087c21d8113085a15ec04f8e3b194605ec703409f816a08bc10f843b022610b499f857b012a14bc7198c9f02f6380a04ac43b016a08bc10f81130aea15dc2bd8c17188228fc2598101193901c6097830c809f1784948400d9c8203dc72d809f009e37ac006933f1c9e01c40bb8575043e089c2bb81251cca02542bf8d11188214bc712815108e20802092c07101ee396c04f8dcb001a013c6f5933f1c9e05dc2bc857b08f6338c2368e2508f239c415f812502a2073c0bf8e0b230610c46a08ca7009600a40818d751c7905fe272848f02fd06e628992a6824b338c07b8e5b013e372c03885750af2087c1138d1103f6075c092417f8af215ec60a40f7809e37ac117821f0af610ec2168ca71c82382c07b8e6508f611b467181131c4a05ee081848f146103de0278deb001a10b47058e41013e372c99f8e4f0fa61f2c2a480f708fa11c473887b11c4a1e0c247837481ef15240278deb1c8210ec653809f1b9608bc10f822719c60804089810303ba276a04fc00d009e37ac99f8e4f07ea01c40bb809f1cca0254688804302a6054408e812f03e6361c671826102fe329c014817b1cb610b47208e0b02060134039881f101a026404b80f682f7027c732817f194e0254688807102ee05440f98ce3045e15d410f817b0a1e390408981b7820629020bdc5750af205ea0bfc04f1bd6003499f8e4f0aea15e421d843102fe396a04ac00d009e37ac99f8e4f00e215d42bc80951cb6060c653843102ff382c272817b9c8215fc61c409f809e37ac006933f1c9e01c42ba85790aee15ec3d3856903ee11b46888e411c4a025472d8183194e10c4705809b89ca123c60a4095809e37ac006807102ee15d42bc843b0a56329c3a281811b59013e0068095009e00cc9058d10812b0ffc00680710aea15e410f82270b86173473880952602338c04f8dcb01361b443788cff0e8a39941008e5b03ba0496580850f1609026e04a822b0fb2026c13e8344813f1e9437782890e8a112a04dcd87012a4c0467187d3045e087c113838d0512329c088810114260bf450f40959b5a02546c3831327210256006807102ee087c11386d10de633fc98087a51b9608049b2404f801a4cfc727807102ee139c0bd90fb113a0a5c1648e0b001a15d42bc807102ee14ac3a2850b11ae4cfc72783f50aee15ec0278c17135a30dc26780db08261b1440680950136027c05080f68137003499f8e4f0aee15e461b84eb00e205742bd8c17048231d42b5884f1c82124c2c1890e812b01c42bb8579186e05741208c750f96087c2b58e65012a213c482917d21b62ff204ac0950142338c23a8e24809f05ec87d889d052e0b24705800d267e393c02781b900e20a5c2ba857902ee14ac9bf80710482235c454800d267e393c1fa8c750ad638949c58d6b04be036c04d84cd0b421aec364841d1b0e0494362805110a1049600685790a92152c2a68c3f16021ba48c9830d025e4d6a04dc3f5098605fa027c17b21f6227414b82c91c1601c4120800d0af2142c45090ef218e22a4453933f1c9e0fd463a87dd0f9615ac2bb857b182a26940ae84eb1c82013c406841b012206dc2cf85ef024a38949c5846b1ad6192c04b809b1ce21abc6718215183611d43518e650a622432092c1b700e20904006933f1c9e0fd463a856b0a6e14bc04c81251cca338c427847f121e42bc738404f801a4cfc727857b0af2305427584c300e205744d2824107ea31d42b5804f082a215c0dc884f042a241447784910a5e18ec73285891ce21fa43d18c1e89231d6c63a856b1c4a14fc9c585831ad6190448641b98a6606e473240f781ee389216dc0530be2106a164c00d0aea15e403881770a561d146d6822b0fb215ec8c184351a820d0c6538e410302012c7398d110966428c9ce8bce852f00342ba857900e205dc29587451b5a4cfc72783f504561f642bb857b188230e460c89af098a130c0bf8e0b23060d0c1a58bd482ff15dc2bd84130822203442b809108a218d42358e2482f743ec4538831113a0ffc006933f1c9e0fd40388c750fba08bc2ba85790ad615dc2bd8e5b02f6310461c8c19135e057426284c309ca036c7059183059234440bf8dfd0b72179442b844f0cfe389424f938b08d623246b582db012202ac4278bb119c606d414b80c0859305ec2ba857900e2396c006933f1c9e30e427288a311ea229c418817702a2073c16487750aae159c73242c98aea0034038817702a215ec2bc8e0b230635042bb8c41267e393c3ee822f189a0b24732852f1c4a4e2c6b582db058a2ec2164c1cf03ea07dc1648ce31b96) (q (ReplayFast.packedGroup 6 0x37dc6b9803121f60adc31e88a121de43f229bc00d1a3214dc2e385808a6f003422d8007271635bc29b8001005232ac723827f1a8a0ac408286ab0bb70b144364537801a346429b90fb0aae37c22c0d20b1cf9155e2f192088a6f227c85c8e4708b6183226dc8750651116e2bc857b0bda17ac263417f8c7a430442b829f0d921afc1b98d7d270e37da0afc54d18cd025633983c880a337c46a9863d21f9003e2ba85770ad2073c0604009825e0532003c051012a003c0188007269a11e400680b5045e087c6ee81170d5614fa003c029006200343ee87cb0d6200240038df1087632aa003d33b006200a400687dd0f961ac4004815f000e00a405a822f043e10ec08b84db1939057e6ef843b193d00260148031267605fc0048e1d1bbe327c2188e03190238ca004c0b5045e087c003815f022e136c71b40078b8a00c40048003000e15e46ec84910c761a8415e90fd123a431c42b845b098630ea0afc557043e08bc05a81170b8a00a400085750af218ec26d8c9d0d420af421890fd1c0217ac272815f18b5136e34f853e82ff38ac6f88cab02fe391a007c051012a00343ee87cb0fb214dc2c086db0bb61ac42f7800f1cbe1d2438e858b189d003e7158099001e32ac08084db1b31003e3e587d90512067400745ef80824cec72986bf0b8e15d42bb82b91b9a07dc13285e31be243ec451889f124e42e42f78e5f249e15a46d88775213d17be2bc857b0e3a453497785ed098d176e98d809485b7123c16d45818fba1f2c35b8051012a14dc98d800d0f96087c73e849f1b9a0fac2c0858b8d56391a2c0c0b5045e087c60083dd1b620a2465581110202290a2abc6a1016a08bc10f8e1b022e14fe0828a4289df15d42bb88a7114220c427745378cb2025405a804104ca178c24244efa1de030433281cf26e105fe99d8e53086210ec708817f1cbd136e2bc857b009a012c263ce112306351224fc1f70aea15dc9ba417b8c9a0aaa04acd05012a34242478d09016a00343ee822f0f96087c2bd886282bf247448f88a921721074286860a81ff1a7c60d40959a0a01440068d03012a03fc680815f08f234620afc57b0af2460c679843118f6012c01486ff1a16097404c83f30b0a171431d815f12223234684415f901a131c42b40ff80a234146818099001a172401890fb02f6346431d815f0eea03fa0bdc0310b9243ec44f90b9114e20c42bd85850aea15dc307817b0ad2073c05d8d09096e12d460c417b8b9200c487d889f217216142bd8579230633cc30887170f46347c38e8d0d086a459c6848c7b02ee040c97c415f914243bc2e4863b0d42197207fcd05001a15ec2bc8d03230633cc12e85850062172487d88a507e6214c35d88a121de227c85c86a10cba182c36e8717226a347a04acd03043e089c05a80ff03f605ec680800d012a31ec21a805b093e446c68f85b10b761e9c3794095806217242bd85791a06460c679825d01320fcc2c28c6d0ad6012c04a90fb1a3e227444f933f2162431c40690b91a1609b422d815f025218443078d850c861fb434040ff9a0603fc680817b886231ec05a800d0fba08bc3e5821f0aee11e468481131a321abc081869f14a103fe00680ff0132172401890fb113a431c22d863b02f6346224fc099006200342e48d0d21f622748638457113e42e42c287cb0aea1f642bb86db0e3a1d243058c61096234220bdcd0d001a1f2c2ba87d90aee15a43d18d1f0e921c7462240ff8af615e4681918319e602642c28c6d0aea15ac2bb843518f600a429b8d01012a172487d8d1f113a431c2b4845b0f4614fa04ac5c7009600a404c90fb113a229c44f90b1218e209c85c826d04d6116c22b80730c22183c37e80df0cfa190c081871b23e21272028c0b5001a15e410f82270ad615ec04a817b1a1e341463681fd1a3e0fcc04c85c709b6340401890fb113a229c44f90b1218e209c41890b90aae142c2c2805108b616a431f864309de340c8c1843519e631ec02580ff101a453403a826d02be1c6438f871b093e0632277cd1f1a1e34042e3803121f622748638099016a087c11381fd0a16014422b848f1a1101462c285c7006243ec4518927113a22a41f98c6d0af215ac2bb852f0a6a342c1fe911719ee098436085810e321c6c42b863f089e2434470858b09de13cc028841a8b1715d42bc857b1846153457d45858af215ec2f685eb19e6160e8c18d028b031b042ba821f0dca1dd43c0854b0a9e33f458992bb0791155e68f8d0f001a1f2c2ba87d90aad136e68f800d0f9615d43ec84db0aaf34343a4871d082b1054625854d1611136e26d8d0b0a5e14da29fc63b1a3114de68480b5045e087c2bb857b085a10ec6818c7b022628ca26dc3f701320fcc2bc8577222e33dc2ff84db04c216ec08e801d0876446c63d8d031a1200a4247804d102222ac70b4531833e459a273c4e5187913162bc857b0bda17ac69a91831bf5075687290fa81ff00c40ea80ff0175127e420890e892b005415544939072237427a44918af215ec2f685eb090f34c48c18dd2882b15dc62243758512112a164c5790af634ec8c18e04852f15e42bd8d4b230638520dbc5790aee4c720bdc0b52636121a092c5790af617b42f580f79a7a460c7034095812a4e6204fc8312471026e3268676812b4cfc04a809f01ee39647268e3b01320fcc2bc857b024a) (ReplayFast.packedGroup 6 0x460c148419b80a210040fa8151249e11ec0cd440180a2001c65a920b19de003429b8ccf0bd610242008ce90b8a4cec66d87cb0af21f642c581f7249e1d2466e871d09cd162e6748cef0b164cdc99d8cdb07ea1f4c3e58cc50f5a457465e938b19a618ec15d89b5102d14de204840119d200343ee822f0f9615e410f857b230614dc677849f05120fac35882d902221a846008a4305c62eca29bc57b0af2460c65c85c52676336c1fa93370a6e24bc2c586e50e2e1c742988cdc8b1715d42bb87750efe15a40fb8cc48a6f17b412e85c50bdd1026006822b0f961f646618409068632e429b874b19de1c7c2c545ef90ae057c31d8cbd2716334a2c5c53719de01045ec832d197e04bc0aa81f7063e331229bc49f214633141888cbe881315ec2bc9183199e1004674800d0fba1f2c10f90db0d6209fc35085eb0b8a4cec66d83f5045e087c63c8111009a197c48888a9083a10240af8cbd1802290c9c582e919a618ec4cb885688134cec66d85770986310a200d1e708f2332a0afc25f0b8a4c4a028c7d30f9601442008abb08020144003815f0a6e162c2f780410f96087c77d858107d610222f7c7dd0fa608bc3e5822703e644cc13e82d907920f1c2d985b523aa0d748a18083003e46ea2c5ccdf19d21df49058cee8b0339f473587831b9d14de90585370f96087c6778e7d1cd61e0c6e781f321b60f2229bc7cb043e436c204c5370efa1e0467484091b9914de66f8e690efe371c204c1f3079106de185839082bf100402880070fba1f2c3588041001a1f6477d815f0e96087c3e590db18a21a8473e8db10e3e2e241758c1282bf1f74117827d24120b642e185b30b6a178c14481b702be39a469e8de519461a840258b87178a0b7c739415f845e1f7416c85750aee14dc204815f0d42162a0afc15f163114de11787dd05b215dc2bd84090a6e4e2c23580ab19d232f435082b3170d14de3e5821f091214b40f980cf0d420fac5c38a5b05d23042296ce2b0a5e394a204cb7d18c60b845de44019a1e014468c84011a3e1df43e987cb0f56001c65a84090a5a153429b80cf1a3200343ee822f0f96087c35886a1170e296c17482df18222f149a290da8a6f346400687dd0f961ac43508b188a5b346400687dd0f9615dc35886a118c5102668c800d0fba1f2c2ba86b10d42319a200c007157e32d2028c00726364c0465a4007801a001c9c5805108de4c6c67a8d091a02172401890fb114e20c4158810526310146003800d0a6e014420480510a5a3434003938b19ea14dc68785811a3e18346668d01124610ec4178d09080231ea2c0c00d0a6e0144003938b19ea14b468680b50fba08bc3e5821f0b02340421d86af1a1231ec089869f0206290a2c0c5e10c7a0adc2c285c50b0110269c58cf50b8a1022296c0072716014467a800d0a6e1714296840988da340401884088a5b0144687853700a214b22c0c0310b02253435d92fa8a5b00343ee87cb0aea1abc684869f0afe3122277c54f01af15446204051801a14dc2e280072716155c028933b09de14b400680070a6e155c02880d70bde4e2c90585ff1ae518fe0c392cc8bff171401890fb113e42e49c5871d1ac21a7c30a45ef801a14dc2e28031000e155c02880d721f6228487788a71062227486083ef09de142c2a487cb0ad61f642bb825f012e0adc31e920b0bde0a7c05e894d25fa198442b8749079a0dcc5f781b3074a08dc34d869d0bd20784426890e89df4cec2e2938b0b4e1aec2ff803121f6227486084ef0d7e1b249058d8d1ae604bc42c829e89df171401890fb114243bc9c58d63056e34fc71940d7a6764e2c06b85ff0c7e13bc6b1463fa7161afc90584ef1ae517fe99d87d3044e377c35f86c91bee35f424f838f270d035e99d85c52716035c296cd530922377c12f82b70c7a0fd47218ddc81af17149c5803109de359406b871722ce05dc0ce819f21f6320c6a688a70e3e209c6b9932900ea17843788d57008a1be2277c0310b8a102687d863d056e025c01884ee81af171406b920b1ae505fe91a914c81af0fbc2ba8577080a228c49386e50eea1dfc2b481f71a9d01462ab800d0b8a4e2c06b80511ace354c1f7933b1ac61014451889f124e42e420486bf02fd102600685ff229905fe3be86e480a30adc12f8557001a17149c5933b0a5a17fc2048ddf07ea05fc48e8050881300342ab933b0a5a17fc2e285810d76482c72b86c9081236341b980708bff00342f685eb24160a5a2c0c3ef0c7a097c2c0452d8c7a097c2e2852d07de18340928e4d0d7e160689184048a5b18f415b825f0b8a377c248852d1bc9035e2ab800d0b8a4e2c2c0933b2416035c6a98ddf092237946fb825f056e18f4296c3f50efa1afc40b40d78b8a4e2c226803121f6229c450883121de035c6b38d730e3e35340cf82bd0aee15ec296863508d6024400f80c1039e450a06bc031056e18fc2ff863d056e025c01885c50aea15ac2bb857b129a17bc87d877b0eee1bdc44e88a71142430441890ef053e0a7497e93191a7e19841e6854f0aa2035c34d8c2723e2483a2ffc5ff1cd518fe15b80312676183472686bf0bdd16069c5800d0b021c746b28de11cb218361f7938f199917fe31e87170b8a25342f787750d7644d22c0c00d2716482c2c045ef8c7a097c2e283ef21f62274450885721de181c33045818b8a))))) (q (q (q (ReplayFast.packedGroup 6 0xfc406a85770af64e2c690825f02be215c6a286350bba13c2261c37d078d121e07e83f101aa4e2c2398d2102be3512137c0fd08a634c430284c70b9243ec44e88d7218e116c69c84e104de34d429784cf0b4e121c22a426f88b634e422986051a62131c2e490fb113a431c46b88a7106209bc45090ef113e42e406a8477033634dc6a286350b6616f434f865d0c161dd438b86ec84df152427085770af632e40ec826f0bb2130c69a864b09e34a2c23544c38a5e39e4652426f99723514244938b04de3482229c45b1a7213841648d3b01fa15dc2bd843b18fe34dc01584c31a6a123c2298c170b8a14bc6a284791a79130e69b8c7f027e08bc10f822708da11c469e81fd1972044c0ec938288a701341f880d50af215dc2bd848f134a305460b8e17098622cc455801108a6241a22dc5790aee116a270c5790aee048c0908d3926723492263c03300a1116e1fe9117267e349418d8d4a85930b2407e840f0c0a142c22044078afe1a7c2478c2c8593116c69a80fd0592101c69e42c9859211e46a242c98c0a116c69a80fd0af21964164933f1a724d2c2728d370d3e30ea164c0fd0a161f2c3ec857b0c0a1d241648c1d090f123c69b445b81fa142c207860508b611b4220445b8c0a03f4207850b090e32e422d8006890f11c4220445b81fa142c2078605088204fc69e8575043e089c2388cb903fa076469b844f8afe2c12203c5750af634dc247857f18310b266a5871d1a750a5e2f08cd4824b00ac99140fd81fa172424385c7052e1714263860500a2049423e82c908f2160c2378e071bf64cfc9cb860c81fb03f43028051024a17bc09f934d080e19848b544079c024ddc0c086610b1503f6302805101fa0a5c2f086ff0c1a0fd409285ef00560b242438407114e227c41390b90896113c8b381770de216ec2ff444f81aa1c5c8a642c98af615e48c1813f0bde1f7411587cb0aea087c21682c9034e34dc0c18aab0afe4ddc69e84790d5d03f637f860d07f203f4302805108b604942f7802b0cbe15ac1fa844f0e2e1c7438c82c922ce05dc21684870d86101a227c3f901fa1b6c2bd8579230604942f780d50f961f64302844f0e92184448c88a5080e10b4243444f81aa18442bd8c1d0aea312c2bb8c45136604942f780d51222246448b8857114a249c22784070dca34d4243854b08da34f2263c5790af6131a243c5790af6121a262c12f02a912468c684f088b7048c09084910c1a1b5c2c2412588b60492248c5790aee047409184e10c19116e2bc857b230634dc355857b0af2460c2188d310c0a01442e4803321f6227c85c80d50c1d102609f805081fb15e42bb86bf0d82183488b858481ab17942f685eb01aa17bc07e85ed0bd603542f7812584fe34ca06ac5eb0bda179406a8585024a34cc88d80130cfa0c6c77d8296824b17b42f580d50b0a049413e858a824b1814189805081ab035428580690bd617b411587cb043e1f6430281250b1606b43a881870e4a2aba092c0d50a1601a42f585ed04561f2c10f87d90c0a19f409f8183034e049414b87490e3a2aba092c0d50cfa17b42f593690c1a048c0c185e50da2049455f802b0b06075c0a3827d106634cc3a985fe824b17b42f593690c1a19f409180d5030600ac2d185a50bca15e42bd84092306446c2ff81251a5e011400e881f0b062034186809706fa3482204c7dd045e34cc6dd833306160c2400e837d05ae09ea092c5ed0bd64da4306812301aa060c01585a30b4a17942bc857b2306446c2ff8d2f008a007440f8827101a0c34453837d080e348424880a308e2131206ac60500a217ac2f68409052e0b2433f8491005a197c2f485990b4215ac18d90fb113a229c46b8837104e16149b4860d01aa048c35140d58bda17ac2048297063616149b4860d059219fc248802d0b3243ec44e88d70b420504267817d0bd617b4164867f0922102414b814101aa197c0bc856b0bd21684016859921f6227446b831b0b0a4da430684cd09ea238c42788df113e42e42f385330a7214ec09284c5121611cc38d845b0d3a18522c2c5790af6190206ac02d0b3243ec44e85a30b4a011c40680d51ce510262f585ed05921a0420485850e8a19fc248802d0cbe17a42cc85a10aea15e42b5933f0a5618340bb812321f61b0e44e88a711ae20dc41386a3899a133c0a381b500f201d411b8049008e22f427a46818c0a01442f585ed0b1601a409f916b030217ac2f68681052e0b2433f8491005a197c2cc85a30b4a15d42bb857b267e459c3068717024643ec5558aa115522274453889f01b620dc41390b9028e01d430a81b50a9a01243f988ec8cff17ac2f6867f0b161a0414b869b8bbe4a3a340c6050642014233fc42d0bd617b4330467d8c0a0142330c27d1a65197e2bc857b18e2460c63746419afe460c692460d8af215ec69c91831c0517fe88d804500e917be2bc857b1926460c63f458b8af215ec6cd91831a51160e2bc857b264114de858881e8a6300ec0a944e781520aa2204c7450a6110068f38cca833715dc2bd80ab08d50146200803d1df6066c68f819b081200342e38585080201443ee87cb08ea11ec23f8d051a0234643578d0907e618ec34f84e70af215ec12e89a719e6123c2c144e79976214a204c5790aee1afc3608d0b267233da0cdc0510802066c23d81f502a215e42bd808f088a) (ReplayFast.packedGroup 6 0x18143eb87c90bc21d2c1f38afb07361aac816831f21012c4e58983ab072a2d22589cb4107422d6257dd06520221c7c5c28b5705ca0d541a48b2914fe2cf413891be95af039455dc24b023128ce099830a936700b40258e230a6e01ca482c24b03f521ae482886b0b66170c2f185e104fa0a241318abb057a0aec1598a3315ae17b457d8eb51fa23554054891113660aa257dc6ab0b66170c4a68aa51d460b0c2734ad78d5616dc2d985c30b621f5c7d18faf1d3e3e5c085871b005a02a4296889d114e227c15488a9104e21c485c82c30d2a3264039807905ee18547d2804502ee0f6c38b871d085600941b88fa909fa0c041a24abb8d562dba435c6ab10d52a962f68a3c90d70d1c2e187d10f92178c2f082890f5a21ac4d6839a947b183c48889192162229486290fa94673c54775894d1d0d26ce16189afa162388a4d6c3b507660e9c58c866f182121ae825886b129a3aea4d5c031134b442c87d439b8fa21f242f087ad073525362f689a4924f17b4307490784960442482c5b3129a241415d88ef124e269c16684e687372e1c1cd83ab076e2d5437a8ad6920b2534483827d134e1a845c3877f120924be49b872a920b178c2f0828920de3ee4765871b0bda24ba1cdcb87168e24141cd866f16a9269e2e18fb70bda178c144906d1d92269601689978e36012c44e88a7113e42c441390b919c925362e190570bc609f414490471f4e3adc2f6893d920624be91a8d54924f249c15d82b91e61249e78b82bd20ad248e00d82a8922f02c41544913859a0a9a483c7d10f9217843d6490595ae4adc5c348ef91de0aec1578fe091df415c1598fd291db172491b48eb8a224cc20c8c2410321062612081888b7f1c2c2df449182c2124246ec5c51919231e2e28d3e917b12cc936465f8fce4a922f9c5f30cbd051e286814690c717248c848598bda4402428c03121f521362e28c9090831714489483787a24c32419c54d255920be3f7893c8c1b201c86d416f82de183240bc167236d204638592de8ef708ec90047798aba46ca202c3ef0809046e12f811a8eb71fd4463400f801e35023a9c3c903820e4238dc5c912051c662f191328dff173c87d46f9a3c60a9237bc04103ee05522dfc5bf2152009421385068dbb430c0aa46c588c603ac25446c3806e06740a945f58be617d43f046c18dfa0cba351c5d705211a7605480a505ad1a36359868188fa04520e1c1c30a8519fe12785908cfb1f5c3e886d922ed1986110821903f9193e327846a8cbf191c2e885c08c83017c118460d84ee0d0a2ffc5ed04d517be2bd80e70461161611085848bcf08fc0c644078a1a101a2f2c8f311b1169e5788143152d169611e824114a9168e34685c08b17156422f92570b2a085c10d85450fa2432a2c2c24b03fa42ac0628a9c8b07036425a867b093914b605482aa89e31f243e887aa89c31fdc3a444c790064982243c24d07d1113e54e81a4880f1fbc94f42c99c5e4e2c6b941478fde090490c92b481ff03f410f82270c0a051c164933f080e113c66e8e4b000e04fc07f81fd0c0a001c72c81d90fba1f2c2ba857b272e2c1457c8e1f08de38dc35784b1160d03fe3ee87cb0af6181423684791c3e397c35780ff1c6d113e164933f01fa1f743e5857b0c0a113c2438e4d08da11e470e8e530d5e38cc07fc48f01fd121e30284090c0a03f416484e50aea15e42bd848708f2305461c934b187612c43508e46890f18140288147089e003c13f822b0af2087c0d38ca303062a9a227c0fd080e181422784e50a9215d42bc821f044e121c58081fd027e001c61c857f19b1121e27285750af2131c2a68c38889f1524203933f0aea087c113860519b6001c0ec813f03fa113c719440785924cfc07e847b090e11c43ee87cb0af215ec302847d0d5e101c71d8e4d1c4239a434f848f09ca3092203c7dd0f96181435785750af6138429684f11c3a101c71944f18af213942978c3b0d3e386a270c4c70fba1f2c30286af0aea15dc7298e330d3e15fc62f44c78af215dc2728c36890f0b2423d8471267e051c07e85770af6181470f8e591c9614bc23e934b1cbe38dc34f848f1851114e36886ec828f003c1178575043e15ec3028051027e0b2421d827d22d64d348b38453090e327408c86ab028d121e302805103023684117821f02321aac22dc10b1485114e117821f155a4aec08c8a9705de270a164c00f01fa09fc964426fa6122c120d1c7ef234d051e60d8c490966290a007c60500a2003c6a581470d76068c38b85e10de1068e2298d310b9203f430284c721f6227c85c92ee828f114c6988605098e172487d84e1114e20dc2ba85770592051c0e781a304de15a469e42c981fa114c6988605098e172487d889f21720b2469d817722ce1c5c977426f8eea114c6988605098e172487d889d001e352c45090ef034634f424387a70f4634d46978d45076643320d1c00f04de352a007c0fd08a634c430284c70b9243ec4518927114e209c22d8d39059234ec2ba85790d7e0c840078d290eea1b9438b852b02ee068c9948c7e801f035422d8d3908a634c42e486bf0c0a131c87d889d11ae1384267889f2172229c4188837059234ec2ba8577064634bc2788d350a5e34f42b481cf03f2051c65c8177013202ec8b3800f0e2e14ee176860a89e303f42298d310c0a131c2e490fb113a)) (q (ReplayFast.packedGroup 6 0x225441e887f0a3e34840c6451f82ba056c59a851f167134862f085d70fae1f243a48d2106362db428f8b3324b22da2690c0f50bae17842e190c91aba3ef2686cb2f02b634346158233049609645668b531a23050c687d1950b1934361c987d10f9202d406783c9159a1eac11a81430a92472a681ca7105de26ea67fc3bd061933d679b8ee106363bfa679c827114e447a672c18d041e077a671c2511856337463a45ab8b5606da66ac51316f9329e0a181e48b571a845b741b78bae17841cd87c90fae06dc66a874b208216ac5c2835706b22d548ea8a7c8b57175c66a90410bc242242db8263194e0c5419090011f2204bc96285ab23a205341258116994f175c2f090890fae1f243a58263208216d46718f3519ca436c8ea821919e60d0c13f8ca71d9e04041ac89ba99e70c54190900101063e42672cc5b06ae2d32671d0410fae1f243a5908919ca47546388ce299cb304c62d869506ae2d2c4f584b520f9338e1908f9099ab2dbc66a80f50bae0a24767827d1f76012c85985c31ce533762d987d7197933562eb82891d9e09f47dd804b04c6178485985b50b86335479a8cdb820239ca66ad08910d60da41ae8c711f22333c18d9000999f0c2418583bb18dd30ae6158ccd845204420dbc1b716dd32f60728bbd023214b41be821904a24d6265dd17d20621d6a5bec7f5240a1d6a4d3d15700e506de1cd89a7036e02343eb85d70bc21f243a581b719721aac3518b7d16ae0b945948271167a0d248164cb984ae436a0dbc5d70bc21f5c3e4874b0d56178c0db886b21b6475410c8cb904fe0d0c5be8a7f167a0d2c80d8fa11e2200c42f688ec99731f242f085d7036e21ac8ea87d70e961aac3518b7d194d32d60268e72994f27e43af8a7f04e22cf41a58eb102023c42652c71f210d32761ab89ea98b72d5c519c2ef13f106de2eb85e10fae1f243a586ab007a06dc13f8a3321b6086c0f886b905a61d7c5bed02d0e3e4202519c7d10f92304c51987ab03f2422a519c6ab16fa316c84041b78f92178401e86ab0b6a1a8c0db91d5007a31c42f0902d21020c847c441b78fa21f246098271059a255c3d581f901a60f0c00f80a7036d255e16687d10fba1f243eb83c5079207040f88a3312ad32664f78c9385ce2c8a648c14325951d7e92589f88b5f190c3af85ae991b0f841448c7f8b6616c487a8c758d2e039c08c4c7396e61b845b84c7183e60534637c01f01a531b65de80e523a204441b8821904964d9c1a24585878a0f2406281f303f207c494b8bcd0b0a0dc262dcc5b0dc227e261dc235239528ce51983909827304c17382e513d5304e58f82ef13c9269e13e89a697df033c1e449a78d56269a5becb59135b0bbc4fd486b969a0bbc4f7439b90d626b41cd8b7d05660aec15e87c907ce16cc3e887d70bc2175c3d6874b20c6403c78c8fd501520aa41668c1317de0ba461d4b7d90d626b41cd8b7c98c705cc62fc271068530a6138881696fb1f241f387d10fae17842eb87ad0e9630a45aa8b87170a2df41ee877f20852df62f08b7c985317843e485d707ce16dc3e88c2918be2d641ee82e505de2c4c8218b2b13f60ea4191831915b63d947f78ac5025e0b34150807b0d45317e2f085d718521a9c3bf907e98b70bbc5a6439b8bc20e6a615c5b30b621f7c87881110bde039434b40c38dfa1cba05fc0c3000602fa611c6fd24bd2d8e2598b628737178c2eb827d05120e6c15d90491f563ae4025802d0576170c82a810b1be5304e15d8c1287371f443e487ad05120d1c615839b0d4e1a9462d877f0632308c1b5836922560fac1ae8b8915022e0c1198b3f0a26056c90186c098bb45cc2c64c2396b20b9417783a9184627ec56b8ada98b7175c353907e98572dbc614c5d718271a9c82a4afb83820e324d6c86b15f617844d685d721120c7c82049ad90d626b457d49298d5a1cbc49d8928977b039416949ad8fa21f243d685d704c642245de82b9055e26b479a8fe305d60bb460983eb0cde095c35c4c13876a28bc1d980cf15ed2ef62eb82891d9e098c13e85b50fbe1f443ee839b18262c4c5de82e505de308c61482cf075627ec1d4832306322b6c7c890010382092c0418335046130a61c7822305a5308e1d58b2a98271f241f5866f04ae304c35c8f35020227ec1db89d09827086c10b8fbb0fa20b4c7f1838f058a2c741d08b2a977b2d6419183190dc23e448008b5706ca020a57dc5d720c121ae2f08afb10d62ef43e887c90f5a18143eb87c90e960acc15d82bd0d420f9c2e185e304c6304c61182e905ba30ac6148c3b8d460d5c1aa8a5901122b0a614c27f059a30a2615cbc316fa2f12614cea31fb23f4438f8c258c2a2464452871a984716dc2d98c0f17de0d641a68f1d1fb22a6c5e580a90a5a473c0b792169827178c15982bb057a1a842d985c320063c0c7e180a905520b0c1668aa51f352fbe60886e1181d2ef62f08bbc979f27dc593c2e3164d2ef635087c907ce2d5430287d10fae1eb43a58b87170a0e6c5bec6e106ae404a57dc5e115f621ac3e487d10f5a0f9c5be82af135a0bac17682e1177a2f3c16686a3076a02345174bcf876a2e9a5decfcd063e3f9a5bec6050fae1f243a583e70b6e16d43e8906520221c7c131831506423fcc7ba812f00e20c2c0b7802503920e3c1508b49181e0b745e14b4985d60b845d24afb90d6) (q (ReplayFast.packedGroup 6 0xdfe55685131891098e3708a6b0b1907c60a08bd6824f036c1cd85d70bc601b42d88c7f07c207c413e812717660b7c52141f198fe0f842f185d70896142c222840f0bc20d1c3e4827d04c647541ae836b06fe1a5420f8d3703e2294c52c8a491432057437d92cb09ea050c47189df11060eec36082fd144507c616f81f117862efc5c98bb90216056c37e849325410dfe2db85b50b6616c43ef87dd0d2e02842d284fd09ee08c416780e9230223fc1bf8a4291ff0f041de8151061204f21bfd24306fe205447f810102163ccc0fc80d291ff3b4c1598ea6902b1b84628437f8fa2150c327848083770af4772414585d2302c5fc8c0f048a036425987ef093a23fc2c6411f85d23002050c22306fe0b4a035c6e10fca03642b9823d0e5624fc49b883f111e08549708909031a063c24d811f01421d5c0a1814500d606ec40a4d3793960b7c5444d259a4a08a49384d258fbe1f743eb823124de0d1263fcc0118bf0ba45214ba387c231fa51ccc0b05ba2efa4bbc54919762bd42d381e5064a21dc4244141848205020f8c2df17862e4c54481f1177d25d65d18a2b05ba282a0f8c2450283144c37e815b0fde050206dc39b0bae178c1a3806d0f920bb4170827d1a6e07c41f091d506ba31fc06d8a030b62049e222844b0a3a169206dc2e105da175c2f085e30fa21f2406d8a0d137a27f450487ed1a4a056c2898241141e0f043d589d30a92050c09341418b1a23f406ec83d10fe24ec06e40db8d2a175c2f185c30cf21114225840f0a16036c35586a71d9e3eec859804b0a3d036e17689c305da050406d45a58d2a1f7c3ee842b221e006c62f41418fda2904120858d11fa20f443f893b1426056c37e80dd8d82063418d872a81b7286c52a897512ee28e42d2815b0fe616348f488fd11f220f445f818d093a05040a280dd01b634ee40f80729a731a8483641f180da07c42d58c9185da0bac51241f1873601b469b82ed05d616cc2d881f1144a31b41288c7483e30e6c0368d3705c20bb417585d70bc60d1c2d985b1144a31b434b8b49150a2e840738513022a046422281f1083e2b746488b9e9a6f0bb417585d70b6616c41b5836f144a34e434b80e71a6d34e617582ed144a175c0728d37822a04640f885a71a630544697cd311a5d34d628981a29a670bf43604d258cb61b846928ed31f7e26cc83a4c6d84fa1f5c6364d318d561a9c7c84d2f9f121a847c34d258cb61b848444cf58fca1b843954a65802629920b5c16b0619041e0838b3d06922d5a66ec35906ae29c266ac34b06aa2cba653c5130a222dd2646ca7f1702143c5bb41eb83d6034a638c03b18e1317e03191e321ee0b4a458c85f1162203a42ec26b10ba0bc25bec24716f92b6644a896390fe4afa352c6a516ad250e1a88a6e8ebf316c0448a7e8d4b0b9459445ab84b216cc2d890ed18e9147e0858e7286ff0e0c05891e286530e0c155406d80da2dba0dbcf3702023b420bcc23f19a901b62d581b70bae17843e487d70d4e01b43a5817921b632e410c8253049a0dfc1948a7486ff1d7c53f8ad902860dfc1a58c5f16790dfe0a88f6482f301b40db86a70b56175c1cd886b02f2147c1bf902b06ae29c4128808918550dfe2d985b10fbe1f5c8158357020e033c538881702ce473c1e1825104e20dfc2f786968a3f1a9c194c35920550a6e5a6817d85ca2c8a0bcc5d70bc21f5c3e4874b0d4e2d5c1728b2901ca05e48de8a7e82f31f5c3e4874b16ae0d548154107869a0d5c597406d836e16ac1cd851f191a0a242eb806d0d4e3b1a036c36900da29d2048cca921f501b61a383e106d60da41ae924304c61a9435385d70bc216d43e4806d012241dc28981070cce27d2083c1011e5d02461c98ca7127e24dc49c883f10f621d404883290dc205e4083823513a20f044fd41798a1606340ad8b32812305e40a180910202279c4e88cdd0d81024609f8f3719ea1b8418d83090d820ef459f406d8d4e175c2f085b50cf231c4667817d012201b44b1829a80db16cc27386a50bae17842858ca7127e24dc41f887b00da0b9c4f3815b12861b040c682c506363f92036c06d13c902462eb817d0d4e178433c82c30d2a258c048829a82fb041c0be823513ce3d444e88cdd85fa0eec4f4496383063e1a14dd0851f1a0c6c7ff409187b61a94353850b194e24fc41f888f00da25944b189e705e227b40ad894310d2063402590b10056050413580db0be21272036cca7127e20fc49b850b00d601b4599887b0bae17842d985c3079e1bf40ad8943031a1b0412e814106360bf48648e7507de43ec484889d0c724304406829b01223f9406983bb0555329e285872f0dfa2cca28fc1b70b560a2435385d71d8e0e6c0db85ab051209f43eb851f0e2e21ac6538cdd05ca31b42d985b10d2e29b4671c0e72311337638b85b30b62338c5384ca790d60e6c2f081b70b5609f414482630a3e1c5c1a386a507262d34172823f07be225c4258115072616dc2d985b10fa21f743e480b519ba1a5c07385850f5615240fc8ca7158d348605482d29a1b086c0f886b905a5147e144827d068e1a9435385d70bc21f243eb886b1a1a1d241b7851f14e20b9453680e50726348411981189a43142c5be852514f534363eb8b5705ca2ca4636ccdd18d9147e144827d068e175c2f083930f921f5c3a483650a16343411f83df16fa) (ReplayFast.packedGroup 6 0x2ce42b9875905fa056c85b4ea98a3a165a73cc6710d6539c60b9834480db01b43118e710d6539de1db810e9ce319c40364e6ba45a4c2a671c08b19c539960b084f2828b0ecc0a24e5f8b4a478a0a2c6e10289396e0a18b06965b050c568492997020d4c59c47858dfa0f3c3e486790dea449c5f88c6705fa1d643f286c7a4be1b020c8c3b3032105ae3e486790dea449c5108a570eb24b84370816a8b5f144c12081410b1a279c47d893103222b2437a9127165a2cfc37087590f090646120858d11f6211c0a18d0f0322083c08081de8937050c06c84b50ae61bf40ad83cf06b21fb40c6892900d620e4303887b117e207448486c109360ddc0da86c70b5d391e25b8e469c9f0d843a54e4b96c627da723c4b113d9390e582814115c93906599814116d934ce72082df172634cc5cd4e419432288c699c15b1a6538f637087e5107620fc498893f1c6f1e143de872a9c673cbc38f8f329777294416f8bba9c4b277c16f8ae29c3f00548f14e1d8dc22e0a70ac7c90fae0dac3a54e0b85c20bb450649fd85c20bb44fe4e039c06381617682e71649380e50482e113e922c645889569c03056c3f6929b25421aac6fec83f127e030a6fdc9cb05d22a6a6f9c5590b1d37ae10b85429bbb0d6c1a78bde876315441d88cba92531fb44944dcb82b647a26e3c15b0d8136ee3f78d6a9b5b24c449c4d6b848235aa6ccc7f30b19361e43f83309aff0e545964d7587522b226b6cb5314e209046b64d6f87522df26b6ca7116a62cbc5a58b570fe612c49574d6ba556144c9014d6785a2304c4fb8b27964e2d52036c5dd00d935961d98af49ac729c453682e514f92a2654482e105d62a12544ca9b05ba2a226b0c9a7190d355e2898b70999f163447e88f910fe22fc24e8ccf16c9351620f86969a8312c494d4d3f8f061dfc81f444f8b6e113a692c2e51649348628987ef031f063c86a872a9a1b025c2cf829c999f4aac5984ca796960bbc4f64c7f85fa27a24e9c34b1421255e2f890be929308642834849965e0bbc4f3477b994e323229bc5371c45197e0da925124e9036e37087e71092212c49d895122a21e2c3de80da8737083c0f041e583ee12220b5c9490f0905162a8877b230a197a087c5510ef644240f240db8d421ca2050d183221e0b4a036c39b00da036c0a280a10f92436c10c91d519721f5c2f185e10bae00e413f874b0686043c249816a894b0bb4627416b894a16cc63a8d2102d6170c1618a43020a3c3c7828aa51dd1124e4df82ed12e9043e3eb87c921b608641a1824d043632e41f685b30b62043c6868c7101561a5c4ab84a912ea10d4249807c814301b41cd80db028a0234050416b855202cc24240a18bae1f5c3e485e10e9609fc01c82d1014205ac4e98c7e82d716dc2da87d711ee0d0c692816b067d274e66789d298ff31d463f4d219e0e0af48164ccf85d60bb451c8c2b869a284251cc2eb05da28b2500c1c500f5244e0fc83c8828b036c036839b0f92051450090db1972086412985d70d461f243eb85e10e96244c2528a3912ea09c469b835916932f0c16f8a5894730bb417089bf04e228341ac89bc937f28e41ac834d137d28e650d834b1399244e2d985b10fbe1f5c1668ccf1225280631586a30b6616c43ef87c90fae17843a58a0118560864128824b078628e45a484a5199f0df49c982a8947309c41668a8d094928061688271059a324425289d393a60ba499e49d3981e0d345e544a5894a3c441588fcc92ef3c4c15e9044894b0af41598ef2828b036c036839b028a18ac3e490db049a32e401e80d3003e006c1298c710fae17843a586a3043216d42d887df094a451c18683bd12ae34dc4e982df14b629644bb89de93a72f0c5e28ae312ef0d6437081431ed1255e17682e11a5e16ae4e98143137912963e490db049a32e401e80d30156178c240825318e216cc5d187d70bc21d2c351821707da02d41c985b50fa21a541388ccf07220f1c2ae844b0a1612944ba85ab12ae30bc4ef8a53034629424bac97506b20d34548497597be0d2c56149578b56042c7598ea906363a522d5d02d05663f1a252cc751a5e0c8418990951ff9051606d806d073618ac2f186a3088a112c0a2852323061a54252918905a325d417582ed05c228020a2c5e30896142c351844500ca1f5c3e485e10e9602d41c985b50b6616c43ef87d11a42051434b8b4912ea12942d58119147208cc10c824b228e0f2417d89770f550516285840f016a0e4c3e887c90cf21a5413882cd05a2255c8c18a8d0f5614742a481f9028a0f0c69f81190466085c1c882fb12ee312269fca2b1976294a5a4cd3f05d60b845a44d3f9a7e0b741ab8bc29a7f2a6c1ac8c0e9a430bac1708c75151a09c45a4cb4906b22a1263ad0a5205a1a848154c6d978a0b7c52d41eb814e07aa5d1c52d07761ae2535ca5905d2303a06dc28901b523fe2ae87aa91c707341c847b5a22601e22d2c0e91a4116162f68e230f6a183a093c5250a4e0dc206dc5e30bae112c093839b17460e6c093811504fa00f405a806d01b6169428585ab0bc20d1c1c985b70b6616c43e887dd0f921f5c63686971472039c08c858504660864128824b0f5625dc93583708b4b142c29085ab0bae17842f183470b6616c4222903904fa238c2d28c7491c70e4c3e887c904960f243d58549180232ec6244493989e)))) (q (q (ReplayFast.packedGroup 6 0x1f243eb86330a421d245a68b7d072616bc2e086078da21b9c5898afb165916be1fe83f90a0113d65978b7d011a13d21bbc06d04e20d94178c63325220a42105c24102ee1fcc0a38695041612641bb929d0ef60bc435584b1128a2d2c6538b65166201a407280c3023224fc4a0824b120220fc44c8acf22fa06340ed875a85e32dc40bb83770ef609046cc88fd1276082c94e87f3028e12648f48695058619e430380f50b5e0bc440f8b7d216218246b58e2301851826120903f1669181e24c814110910dde6ab8695028e082c24c83770b0712c45ad44999b9232da1bbcb710482366447e893b0cf20b0c34a81470416138c1bb808d01ea12643f982f102f213d46b5923111b513d61c980e50fa21f744c18d751afe092c94b8ac50542044406590a886ef316c424835306ed12660a3820b02ee0dc2178c1770fe60bc45978d6d10d238044d780c286ef09043f9856d18b6329c42486fd1a82144c25883cf02b636646b58d0f11fa23e412e88b1009600ac49d88bf1212160c24c807301861cac35e864312ca207c304860710ad082e138814700da082c91f88f7059e21ac04684f4841709c40bb81470d1e1a4c34a806d0fa21f5c1bb877b10d603940468bbd041612c408c8115130e085c2968cbd2109082e1a387f3041614e604680e5049613d689981108417090427a815d041513d65a78d6f15a50dde1a382710d1e1a4c34a806d0fae05cc1a2837709370234209d133022910461fe86d70b810dde1208c5b194e144c2588d9911f222fc1bb89eb12ce2df4181839513d10dde1778583130a103c2e086d71c11051e34a87c306ee051c5b692bb049a085c1b592bd0f92475434786930d2a01b43e886790fae1fcc2088a7312f626ec52f86331c2a1d4436d86e70d9e142c54088bd24c6113429c441186d61f243eb84110a16213a208c8c3253a2ccc1a592bb049a08cc105cb2d1a1d051e1bb86950f86230c3e491d5028e29ec5b08b3916ea2e043bd8929253a1ca43e491d514f619e411e87ed0dfa0f3c4c8899300d62e0c8938ad5028623ac0c686e3107e126c49f86a10185051e1bb86950f86230c3e491d507b60b0c33c856d0fe6051c5bb8a7f16ca323459e815d04820f3c380858d11fa23e446f887f121213cc27a84c10826104410589f910ba32e41a392be841715b43e8867901b222f440e844d0a7a06c42a38b7a828f1fcc1bb86950f86230c3e491d507b61a3c34982c300da19e40a380f519720bc41a3886910de42c441285af14e629bc4bd8a770a1a082c36d86e10b7e2a0447e91271b3208ec52f45af8ef6090494e91e91a1e00ac0398047009a012c66741478fe60ddc34a87c311861f248ea81470ada1f4433c8a7314de26ec53b83cf02c21bf412280d90a1a163445e88fd11f2113446f8909103a13cc29e81b1098214e62a38a78828f1fcc1bb86950f86230c3e491d50ef609042c688fd127616bc1f390db042e093485b83930482163447d88470fa219e45988b3513ce2b240a388bd098211342a38b370a5e14e40a181e08b5f230c3e4834702821fcc120929d1a1e163447e893b166a1bec94f872f06461a842d748c386ba494c13888f686ef0ddc1b588c18f921f5c290884f8c661d421bbcb710d2a1f0c38b83768f871f0c5b084b50e511f0e25884b723a627b21bbc06d132a1f5c84a87c923aa1a544cc90ab14f62d8459c892906ee1ca68e989f486ef1bf40ad83cf0ae61fb43e887c90cf2036411e85831186230446488c510fe24ec498884f0f861b040d8837705f62d1437a838d077a2b541c98b831c3a06d43948b790d42134c2a185490f1542ae4cc87d7212a1a548e987c923aa427c53a87ed0482163447e88f9127622fc85590af216f0d4c859cd6b253648cc06150afa1560d1c0a050ab93ce160c598499996da138c16188b11331427e6ab8a7493331fb43eb90950f92475453a8d6b166526563eb909509c61f248ea868f0d261a541618995130e1fcc4cc897b0962427c12088b11f0e23e445f858323a6259a4bdc97b0b8126664cc85c0930f261c2e04995932a170284fd14912f635ac4c1509586ba318a7ffc98d0b81236e1a880c28b7f1c040b087d10fae237c43f8ffe89af1f7c3eb8523227a236c96a84d7014e00ec2df508586060e3281fcf8711fa24ec289815d253e0c8c687503187fa0fe44ca85010a1e263a4a2c2410fe61aac2588b65128a2d72800cb2d14e93ffe279925909820bec36c47b98d9e1bc2398c52522311cb639887b90e593fce28e911892cf259c2e04fe584aa3f92594c9f905c62ca27d2cfa513e93ef67de82df17413fbe2948750911f03cc11845878dc21fbc2c3420b8fde1bf4395893f126e2404447887b0b1a082c104849d12ae0cc23dbc2fd0dfa0c9c3db8873041e3f9a3dbc32710e621d4442893906f61edc3944fe790f61b02497c6fd125d3f9629385968b0f161c7f0c8fd11f624ec498872b0f7a45427ecc0ad05513f1e2a382210a1136b63f28dad0e6138de49d89311c6d05e61ad81789c6f1b8471b46238c4639e27deca291f770b745044fb9937a0b744e04b2196960b8c5904faf96560b8c5ac4fa994da0b8c5384fa596a60b8c5924dad9b5a1e2a497d2e1125d3e36997872a97332e4417e8b989cef050c73b419186b21fbc28981909f0f144c77fc7ef0b193b2e3f28b61168a) (ReplayFast.packedGroup 6 0x25960108c73165a0fb41a3835d12ce274456d8ac9047a25924b3cb73046a1f944a28b3292cb1f944a2c15b0dfa3e32497c4d716dd24a61d483951595245e181838b122e0e321d8cb4d07622b42475c1c90551008601088db80da126a45fc7e9028615441cd486f845204623afc229022d16fe36d84f0893b266c2e04021804227ba0bcc35b25321b846d740d984823e1c8b9886e8043030c3af88b111b605e47d2824109ae01b433c8b270d122c8406c84b31f0e23f447c893b117e127401084990b7e21bc1718b2e80433374061802111b73ea44dd48b196522d5a0bcc9ef0ebe05e41b845bf84823e1c47e85130fde260458d91771ad616fc4584179868e00860618fa511b623ac06184d7164e1a2459084b300da05e44948393004124a6061817911ee0b8c5a648f7963a0e5458f417982f22d32010c6850fa20704562838d05520c0c01048db8186135c46d8b2691d72b341718ac691b7144c3f78241109247847d748c987522d32437c5130fde42ca435c21707d50086010917690bb12cc0a0475f96e21f243af824d21b60d1c37a912709ae030c33c885d16fe2c9453d8b830d120f441ae8eca90bb29d43f7834706ba21aa3afcb7116da1f243af83e70726436c10b84d700da29d40a887ef103a2cb41ac8f6110ba14ac568839b0a9215345b7898d16d645dc26981568ebf1d7c40ed09f16d91d7e5b88b6d15a20d1c29c84d716e647845b745398fca1d7a26bc0c30536135c29c475f8476212226bc0c309ae0a6a2f9c5252581135e26b92bd0ebd135e061829b16e21d7c06185f30b761a642de869704ae135c07380cf022d135e3af84d723ca1f243af825719720d1c3bd8b6d103a1ca459944d78ebe095c26b87c90b2a0fac65c86671ad221ba460c23502863e32427c5131091135e3e4875f19721dec26b884f0a262db226bc34704ae135c5c1484f8fda0d1c4278b6c8be717cc061829a8e53144c120815b0fda05040a186ab1bfa06322f9c5f30f921d7c39488c0918b142c96048c18be61d7c8f2806d0dda21be03686990d8e05dc596815118e63e543538f8a8d8f191c33b44d7903a144c3f686c7167e380426b8069096204640738b66903b144c5648e01028201a4258811901ce2b3a363c51304821fb442445f38f921d7c65c8347103a030c03686790be6449c37a86eb06122dc43f6886b164a2d1459c8b831c3a0f4417e875902b61bf46c586c690d7355c5b9856d0dc22ccc4978b428be72dc43f687c90ebe32e41a3881d02ee01b43788b2d02a22db46ab885d15a21f243af825707d60ef418487ed072632e41a387d1073615244c68b3316861eac72082fd0be61aac7a8485d9aae2dcc427c24115a221261db8848873708d42c488fd11f620f4423839b031921262a886e1104b3f842c4481d81860a6c3af87c38f921dee1ae8cb88b471a442d1475f81863262397c01704c9030e34580c316dd14f62b087ae828f05cc29e8e088187051c32180c28e53158c8d146e387561af61db8acc8187051c061873110d5030e0a380c30c87023487640c390d6051c06186078a164462061c1470f92030c29c914b1a0514e63e491d514e9030e29c886b028e1a2c34a806d0fa21f243eb88c307da096c895929d068e490c3f686070c861aac88c85951ad22ccc061893f126e238443d86c105f61b6426092b513e212d45ae4643a2560fb41a3929d0cf22ccc1e786fd0c8516fe49d85bf0db64a7a321c39313de2d6c4c4898b0ae601ac5b99127077a2b4459680fb1685181e34786931ffd14e629c886a8a7b1b5c1a245399fe6051a27ac27300cd135e0ad824106963442105c303068905a601d814e828f2db4105814714ea0dbc3e487d702d106c61388365052105a63198fee828f082c0a381690362039427a84d70a7229fc3af91888a73039428691bd14ed13d60728695096202348c48a7289af01b4349868f0362135c29c84f5048e366447e80e50fe6023429e918914fd14f649d86fd06a21cac36d85bf231229da27ac53903620394036808d09ea462453744f58fae30a453f8cdd0fae30a427a8b7c8a7306c407291bd14e1135e07291bd12f506c634786930d2a01b43eb8c5b194e340c3218c29109206c42868b4f05de27c20d8c6fd09621fcc0d882ef048e0d444f88d9911fa24ec2df86db0e5506c61e784b10fe615b43e8867913d62d3c12280d9117a05846cc844d11fa23e446f8909103a13cc0d8853d0982151c5a841698416051c347869300da1f5c29c886b01ca05a426b909e8a73082c0a3868f0d261a5403687d710d603940b485390962135c5394539828e082c435806d0fae1a4c347816901ca135c5388a7f0a720d1c1a88c6314dd14e65be80e50fae1a4c347816909ae13d629c83a914bd135e046825109ae47420b4c97b0b8205a41fe83f90a11082e27a820b06ef143c5b4420b828e082c1bb84f50d2a01b42c182410fe6366447e887f107a1af48a48cd5253a09043e88d0f169a2df41c98b330c0e16fc5b446bda53a26144c78983069e2df42f3831724b1190e4b382ef130a170227ac20b028e1a3c349806d0fae13d4285903110d603942e087c90fae18cc04687490d9e1414304c219023113d60a3820b06ee1824036886b09ea1a9c35586330a4202342258681210518261a388c089eb09043f9868f0d2613d40ad8d0f0fa2)) (q (ReplayFast.packedGroup 6 0x144c3f782410ada0f4458c86e10ef62b9c37e815b01ba1cac690886711fa242c49b80690b12119e3bb887b022a4aac05a82c505810dfe01082df07a21f2433c89df14b60d6412686f521b6288c1ae87591a66308c50c41a380d603641bf81a2879f02d4878437f839e1f2412b83eb078e0e4c65c83470a261fbc12087d1028621241cd85490a9a1dec6238467039a4b1c8e491cc83470d6401082df0a261fbc1208849148d06461bf887c80d703645d8806b224e036456f83590346036408f806b03220f3c89283930a261fbc0a1839b0a9216fa304c2fd0c1116fe28987ef04822e344a286730b7d0f3e3448b8d140621745d441a381b2047c5d941918f921dec0d183590d0e1a24342802100da1f243eb835d21b60f9c10b821907260d0420885130fde050c1cd85490a9a055c5038bab096606420d1c51300421f24505835d016e0ecc0c890db034612cc10b8bbb0ef22eb2035c0d900d60f3c8fd8ade879f1f240358cb9068e213a035c359023e036433c887517661a245018bb1133a267c5db8b8d1752144c1e786fd02b612cc035487581b21f244278adf049a0d7486d484f81b208d45d88bb70fde213a41dc2b31df1047e01080d9117a036401082e1176a20ec06c811f23ca20ec06c811f0f92449c01082e119720d1c3bd8adf17621ca45c6483b80420b8441d80d9176920ee41d802105c2036443a483b9076036408f87c9118a230248bc651054d230641d912b07261f2406c811f19720d1c03686990d8e008417091a30a9244646b48bb70cb61b8484086ab1b5920ee06c8021107622f6170887585d62e7241dc02105c220ec2898bb090771f2408f8cb9068e1fb401082e110762f043bd8b910dfa056c370872b126e21ec1978b990dea2304570483b823e1f24010825707d60e4c65c834705c21dec5db8b8d117e380456f816b80d24a5208fc02105da0b8450140d980421a2c06c816b023e20ec54d8abd05d2190c4e5411f917a047c8f28874823f20ec0b5811e91bf006c07691e2917b21d432188750f9244b4345883b02d600840dd8a6a90eb20ec06c88bc9077008406c816b05d620ec3218bfe90770084648816b80da05ac3e4883b197105ae345887502d62ab243ac16b00421e1617689c282d71a2c06c816b0f0a31941f6806d248620ee89982890409015e02b81748f0b474c01082ed02d62912304c14302b608d40c6883b06ff21d4192416b81b205ac304837f0d161a5461685730f0a230c5ee47858f92093486d834702b61e12304c16b01b218248d888bd8d163122304c16b0d1606ee03686c70042396c0a888150dde3e5489981ba8c0f050c572444391be276a0b5d1d30042230c17680d90d2a1f24221912d0f9219bc1c991270fda28d450b8a570ae61bf432d816a8887036422186070d16230c01084930c120bb44ed825b237222f246fc23502b6050c0c68a1f10720bf47f348bd846a1fb401082ed02862514346c6e1148d182601082ed1425110e01083b185da29021bfc7c922590bc601e86b883e307c415d82af1f9907c67e182b3202103ee7eb8ef481b3036404680d900da104a06cc57d0d161a5401087c903e20ec406c8a6b185e436c1f388c3049a2c5c52c80b715862f7c0ad8393048a29ac2b68493028639dc07d8c69077a2fd206cc3b103e20bc4345869500421f443e486790fde110c06c89cb15222a8c17486fd1536436c1f38217049a0e4c53480b706fe1a3445e81a311fa113455c88df0a8e13042698e6515690dfe2be837e81b3110c1d881f10d160084521868b0d2a124c5eb860901b1110e1d888c3023d0ec601082ed148a008417683b113850fde1a980d887630ec4010868b09260ec41fb8020876300844618c9083e31a2c2218c4f08861a2c0f88a4281bb056c37e80dc83e3110c1d8868b155a1a2c34a81f10c1312cc60d41f1868e1a2c0f8444380420bb4522802105da0ec41a389c307ef0bb434a83f7096228c21fbc2ed0282284a1d8c8c30042324408fc68b14861a2c08f802085e30bc4046806d229203943eb83b107ee0fe42be852b08850ec61fc83fd0c121422178c68b004201b41789149122e0ec449182ed13420d4c4bf492392d20d4c4b043b180421a2c34a83b0922f26dc176897887630ec44d0897312fe21744d443b185da25a44b6896109620502178c68b1186452417889a305d225ca178c2eb05da25aa061c47d08950086036849b00da030c010892f09ae18bc343868506d64aec10c87d70f920f9c70a83b106823ffc95d824d042e38541b587c907ce1b9c17883c704f6248c89d43b18da21bcc2e0802319fd0a6611c83a907bd008614c80210f92452a14ccb71053224bc1d8802090d32c6c17189e68d1b0914259858c8763030c5b684d704a202241d8850b0a1a2da4318910525aa1a349cd43b1a3f62d341ab83b123c22dca14cc92f25ba008653a8b7100420a648fc892e893b16ec2de869685330a6424e80210186479426b449d853224bc3438685018601b43e8849c8dc715642a144d7969a2c8c17189ee893b33741e48151165a1bbc6398f771ed22c4c1b889170dc612720f0c1e112a6454214cc0212362008412d892f12ce1a1489583ed07b6135c0618151165a1bbc63983c712ca0dcc07a92d925023d2417c88692182438c7c084751dca045414c8283058a3d024b3c50b0b2d) (q (ReplayFast.packedGroup 6 0x21be2a9886591e6228208dc64510ca046a1bfc37f10dd160e5b7858316d9165e16685968f6b2a740d646d7920600b43da413b8dae04ea4cfc63d056e025c90a80bc90df21bc5794943809a012c7d94397933e0e5a24cc49914e121be5f183a316a51d7e24c894314fd0e5e437875e86ff0dfc575839715a90e6661e850f155d0dfe1d68399168906e60dc837f155523ae8bc88eb22bd268610c8ccc933f21bc11f823914cd26763708c0505c62eda487c5f91a89098e3f78262880f1fbc2868c5d080d2236318829090fb023c14846c190fa1b02441c3cd0dfa0d3417e890f110622344cdc6c11313083c1bd497393120bbc4b9499999a233d24cacf0702023ab2443c05304d921f6443887c93270e7c1d08af6928b1fc44a24991876e2fca4c7c4d30855263635586a72111262e37087e504860d5c9718cd1253d26264b982e31789261e815871d205d2616813907b0e3e41da4c1c2470b1925ae4b58a2e93030edc809497f8a46491a09dc13b09bd25ee4bd8a2d06b227024bdc35506ae27324bcc979185628b24bcc35724fd25264a4866692e730441738ba692db08d40a18ce492d7283c1728a5a92d325ac4b68a0492cf25a44b3496b92e60b9c1718c0892d325ac177896892e72e7c1778bb892cf259c529496d944e0b94524496b98160b8c5df496592ca25ac60782e3178525ae847916292cb259452c496985ce2e824b3ca0905ca28a24b2d08f1459019e211806690cf3b0c4339026905f1aac41749618fa21f5c7e34953a05e3d741919006928b1f946064939871e0c3249bc1c9140124be144827f0685248e3f883de922f13dc222490b8bf210aa462d05711831a8482a48bd917a1aac3508ec8917b3b1c3538ece8cf319e45f2839f15e9222e2e68d5c91032a441a88a9a90eb3774693486f848e08ec1208a6090cf06047c1485d803e0c32343c5b10d0d213e00d801304ee2f340334849a0263d5418d8fe89087451c1484825872a0ea41d58aee8f870864437475f953208d4579410f8476043a343c5b30d2d1a162e68e728cf30ea41ca8aec89b71f7c3e887dd0f92136a304c6d1226916fe05380a50461165e32882a889e31114225852308550b1e058823080d7008416388db00d60bac62f406b80421f2403591d511b6324416387c900d6475460044db8bf609ea221c52322090b1e03588db058d104613d839b80260992163c68b0f924754010839b0f924754163439b973a0ba4501437f8a1a2a9a160c21724550536098814c8047008c182917680d7236c035411f9e8e3d2438f8f4281b308643af406b80d6008406c82df1385036606c806b150d037e7dc82df05d22a12035c06b01b20b0406f8021023e036403582c101be2ed2160c0210582280c01082e9173901ae01080d900d6478416842c780420b0616e82df1449068e2e48e7282d705ac50682e9174905ae16f82dd145901ae06c806b176a01ac010811f85be2912035d1b100d5037e01080df05be01ac08f83ed06ba0d1c895839304b6165c75491c70a1624d432c8549148e1f94370878b129e24ec67a929f0dfa285208fc11f0042037c16f8a5b0dc21f9406c87c90346073c37a837f122e288c37782951ae1037e035811f01b2008406f8bb323f205ac56f41e1828608d43f286e1128905ae0a1823507da0d1c895839304b618c42cb850b126a1acc2a486590ab205ac0ad818d187638f405b8a0e82d72e5c0f08b8e81bf01ac1ae83ec80d7236c16386890d0a05ac010806b05be03641608a350ae6037c893802105be277411a83d106b2050c1d9839b077a245c5108295036610441ae8a1702b60bf410a888b06f1104603692091e850e6e89389dd0766050c1e887d10f920f9c1f5835d042e285c1cd891714420a5417e8f4524ca3f021cdca1702b60d6411a838f22be0aa405982fb1042151c6e38a4f110206d410a42c18a260b1c0b59127004201ac16f8359073610441c983bd08860d6416f82c088230364035816b058e0e6c1ac85130d0a449c01082df00da1f443e483eb042e104426d84438886275226dc35905be0ecc160c2c1142510461c7928b05510e6e3438685224e008416f806d0f921f5c26d839306ba436c10b8219068210444ed83590a261fbc3e88143073615242a68543147d136e1ae83e6858f05ac893802100d60b7c08f87c9148632e4892834707260ef41638b1117e21dec14a81b317ba0bf46e392b306f1119e0739284858f44941de83930f9232e41a391270f86119a160c2410fde144c06e88fd0b121524433815b0dfa15b41e8814309b6063436d883909e221ec32c92ab058a0b1c42181d10581119e2898bd7160e18245f6416b80d605ac46d846683c31d5c2a781b503c1136e0a1872b09b624e2233c02105be29020ddc873064d068e08f81ba82d7068c035811f01b205ac2df912108ce47ec1e3446781b2047c0b585bf22420e4c3e48cb9068e008433c86f50f862c2c28987ef048215b41e886e10ef22b9437e815b01ba1cac6908867121624dc03484668ef31b843f788248b7f008416f87c90cf216fc3bc834706ba291c16f83d10a261fbc120856d14261bf406e890b0eb2287a3bcd0db07ce09341e345bf85be1f2437a89da82d71fbc2b680210f9219e41bf8cb9068e16fc3bd8c5117ae1b8412086fd02b605ac69045bf84ae0fac1c98cb9068e) (ReplayFast.packedGroup 6 0x15bc051864508b9010e22a80430aa500162b7856d0aa9000e20585dd000a000c2b9856d1bde115c46788cb15d9233e863845508ea375a22bc0031992175c6f485730ada37bc34f84b911a62464466891f057a4bd42cf8d54800b000c00285d71bd1001600180051bc6115c2ee8dee88af15cc2b6869f0972234447a8552800700142da85c31546000c2ee88cf21c2227422b88d70991115e44e889f1152233458b84571ca2383c72e84f709b215cc2b8848108be305222bc5730ada2bda001caa3000a16d42e185730ada000c01888cf11ca43ec44e889f1152431c4668b1715de12e434f85dd1ca2383c7148e5d0a8213dc26c4003800a170c00184c91032228c87040039546235423f8005154615242da85c30ae615c42b68003162e233c22b90df113e233425c869f1ca2397470784f709b2156461c48cf8ae215b438e90e111ce145222bc5b50b8615cc2b690e1113e233457940038b8615cc2b7856d115a22a446788b9113a12e487d869f0006115c46e4af389721a7c7288d171cba4bb470748d58b8615cc2b685dd19ce1a7c46a84b895df15cc2b78af29547170c55185730ada438444f88cd15db1a9c25c414d839e0532551c5d70bba39ba472d0fb233a132246ece6719ce11d471444c98ade15c435f84c891ab29c487045e58ade15c435f85530bca13222a9c56f0ada154a44dc0ab004912ee2b785710d7e12ec88f45538efa154a25dd19d0991053e2b8856d0306145c096805b91ae2392002caed1cea00145778cae800b15cc2b684bb00b636cc0028d1d03022354413810b00ed016e02d814e88ab15cc2b7863b08a9053e5768aa31ce9016e02d827d1a91016e5768e7511a6246446a8827000a347444d8caf0056053c6fa804b0bda01cc46e810300b52bb644d8caf0ae615b457688ad119e12ee08584ba95db226c657814f1bea15cc2b88aec9137053c6fa889b15df2bbc46588a9029e37d458b84311c252c5e2b985711a852bbe0a78df51546226e21e8e74829f001468e85730ae215b40a78aef1cc2226c451889f11d2233428b84b903062c5c3558e74962f32bc1478db295df053c6d980051a3a00cc57790fb0b920a2c73a4aef8ae615c42b6889d113e22a446684b90d5639d4219843f15dd053e0028d1d006615cc2b68b191cc22c5c73a85c9029d2c662b8856d113606149a94b17800a34742b98571086610fc7098caf009a106445988270249053e87d889f119a053a579c09908ad2ae60ec8554825b15bc2b881230995010e86388f0800b2ae473d80051bea010c716812d119615cc2b684bb08fa04146764ab9800a37d455c8e75008638b42b9856f0ae218ec22a88b7115610f45794aed885e2bb257bc69f09712ae60028df5008638b409688cb154715cc2b6814f8d5612e2096c5730ade431c22a84570c76026402dce7b08fa33b2021c0051bea11b402d85730ada2bdc22f8c191cf600146fa8043157210e473a869f0a4e2ae42858935027e1f042b9820d04261eec09691ff225a2fe4551880118660d6c7c6412d829a053c09685430f8a1f443578c1a9573163c55c867f0b221f140a68dea95ef00146fa80430ade15c457d8af70b1e2ae433f85910f8e053410c8505186d2bde57d85730ade15c457b851d18412bde02d8e7b000a37d421c8e750d3e2bec2b785710a3a2bdc62b4afb8ade15b46204af7900a43ca579c42f15df32bc576ce1309a3013420c405b800a11bc6fa40058ae615bc2b8856d00822bbc6768af31cea17245768caf0d5612e446588cd1152431c46b889f21f6000c00290bb08ae384c71683f900b602ac0128131025e39546c586c909a12bce1468aed195d2bbe5768caf006215cc2b6810509762334146889f249a39d2576c02d02162bb4039804b1a9215cc2b684bb119a227c38d82811ce92bb62b9856d1046233c25d4ae78ffa0f9a570c02900e52b4e2f6804b113a3614858927a959b0a342eb9209051606aa2c9c8010b25046e12f811a9597095c2334ac98dce1ba42d14ac787ae1c243f04abd8d16280255cc2550b212ad6848827a95431c3c2834a99870a49da53bc68b21a229dc16a4a858da60c2253cc743245129de07482aa94e712fc538c8cf114129ae36686cb0fc129a62f086f294cf1d9c1c84a619b4e36941184a5f8e0a1c0c2e0436786ce46fa52cc70714a7107c86b8a49845212b251ac8050d6d186e30d8a34945b1fcc5164a358c4e43fa518c7f70f5528b612284b70b1901e63d481fc80ef01e400080769453192c2354a218bfa1f8250fd13903f906fe0a5814907b2460411881bf23e50166012918100b20b6227ac07f09e928561b190a09427059c0d24a0b8bb24c9c33b4a099416282417782e916dd282e5058a24941b29641748b849417290c17589ee94132d346488c00940f158c33f4a0596ae28e460749898ac6093c29385908d8316c42dc86768c4b192433b42078412081c360432f912a224443f888513120cba310c7d10f8a1ac230cc7d10f8a186435846178c42185c87f46198c32189487f4a0381fe0032500c62f13e31ffc35b49d5809a1a842e28d609397183410d90d080df00ac03749458fde25124dbc3531b8d051e38981468dff00b437f45f3900217ca408c16d102126be3f7858887330e64625437794ea0ddc5b649a9896230742898aa093472ffc578854d17f9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcb415382a51af616f464a42ff87ae0f64594835110d10a3e147858b09fe0b941ea83d908d20a9c2de83d7054a007c1878d7b08a237b46918cc7057a454c6ea83f30c6a12bc12e87df0f9a379c35885ed25ea171459d8b4705fe2472147c3d508a237b42348d23198e162c27f82e307b20a9c2de83d7054a007c1878d7b057a08b410e828f022227a417e89e689ff0f4c2288ded08d2348c66382bd07ae2cbc1ea8b4107b20a9c2de82a5003e0c3c27f458b87b211446f684691a46331c15e83d716360f5415385bd054a007c1878d7b05fa2c72234c4511bda354408482b308d113fe17e8d7a88d30f64591445187aa0f641e9845118fa354408482af11ed11466db83d5043a08941e9931b078a0f0c9808078821312bc1628d5081ef0f6c3af409d81ee328c04e800d1c761f7411787cb0aea087c2bd86b70d5609fc144808d05b2436c1688e4b12cd03de04e8051005603dc0348469001a035471d87dd045e1f2c10f85770af61adc08c86ab021628dc4b7897100e6294440f8827101a229c48d84510e36355427f8e20813b162c72c809d087e328a04ece3b0212337c08280f7013a229c4138ae0813b02746f2810919be00c4201410982124c04734458b8b1602746f28281051634f431f8da88213175c084913319bd162e1468ca28213027432c80b50915027671d87dd045e1f2c10f809d08e211bc66f8e69022e1ad408286a714850276710809d1cd210bc7038e3b091e1f743e5857b0d6a042204ec47d085e381c71d848f045e087c2bd8cdf022e10f404e8ca28ab704044ea4007887a001a2a1d23b120513fe6f2846f1cd103de2bc857b0096013407b44d3891e27b2234c1230242360c9b48e4c88531fac1ab892b112a38dc44942218fd239aa0ddc34d05fa1d64370822103750ff640386b0840f0d3417e8206844321ec442899a8423086486d413ba2ee1ada01ac2572509000e0018211027615cc2b8851d1829000e1088003006a08842ac84690bbe16442c78217100234b41fe42218276237201ac13b0ae615bc60b8211000608842db85d90ba6134c10b821909fe163c1fe87c70f8a151421484d50a0e122c2258427006913fe2ac821089a708442ac8590885304ec5794221827615cc2b88429182a000c36586cf0d9a084428282210dc510a6108842908d31fec2ad858e8853000c10886eb100237ca1fec5430f8a163a1fdc03702a90fe62ae86ee838f072c0e34035806a226a108c13b1661063e4328554827704ec1088a53031e2c6209dc13b0422000c39e92570f361bba1f4c3fb0a55063e2c5813b842204ec40487fb031e10a438b83f900061bac1f4851d0a4e16ba1f4c0030ba6177c108813b1012063c2148a530b5e084e047844a841b095c1f2413b842210a40c7856f0ada15c462a83470f921f1c20f897f07d22adc09d88e4831f10a410887c90f8e000c36d87c10ade083410987bb0ae215b41fe8c55083e294c4bf84ad0a162adc073818f0216293a1fec571042220142b783fd18ae1a9c00184690bb2174c27f446984221fec214871707f21bac0014429842210a42b785710ada31544008c5888530ff410887c9000615bc2b68c610e7a29621fec2110a3a294a1fcc3f911aa084400186cf0f921f1c1fdc41f07d10fe600186cf04221f243e2845f094e2c9c86543e995ee12b2108c00312c2084436783e9083e2c821f4c8cb0ade15b422f8c408423258455983f907f608442d1845f15d908462b688cb0006292455985d90ba643cc624845f000617642ef85490db61efc108820d0ada157c2ae8485160a313405a83b707d10fee4b0800307f6177c2e9921c87f7258455983f90ad610a21fcc3fd07f60fe43b644298b4610a455087690b8211a4865822d09a61f82559c8cb15f529262b7856d119631044b0845f083e2a8a4b0cb191197232c28e86670432086c8d548cb8b1623522d7c56f0ae2301c1ad8ab289ff1aac73743e9a4a244fa0e6c1cd0ee20e321b6c36d04a60fa2269c7cf09fe2c9a232c3fb0bb2232a001c96114922cd46f98b37166a29244b080030f8e1f142d78b4b0b22085c10c85450a8645c42698464969729242ac8b3494a71f243e38a52885316ec2148aa0966f15cc2b88c15166a162c5244b35966215c42b68b37166a2cc44b085710ada2d2a59acb311492258400185710ada0ff459a8b310ae215b459b4b35966a30e25a5c50118712cde20f8c38966b134c55041c7838e0092232c4650b812cc62b9856d18312a862d184a7095a11a41148aa10b812c9e11184a30a8d1406281850104521f5c2564a4991aa258457d85730ade292420f8c16964b1fec2b0858e949315cc2b78a490432086c28387d7095a305a524c6670f8e1f242838a4911b92c8625384a90fae2bde11485089547129c25487d1248926c60e691da92c32bdc5518003164215cc2b7856d183231044d8841f15da258426985a296432bdc58cc5710ada30e257bc51d11aa14742c58af38ae615c460a4aed894e432c27b842904461da42a3476d92c2129a3b4c7690eda1702551caa308be15c4576857318292bb6551845f0ae615b428e8c1895472a8c46a4419915e1062551c56f0ada147462048e586a643ac5ed48dd8ae615bc60b48d58ade15c461b48d1807a034a467c8f50aa9232e32585c088bb22ac58b41d58062075457744578ae6) (ReplayFast.packedGroup 6 0x649174669803219a25c8c01922ed252e00c894a971f006488e4b8d803243fa5bec01917992a7600c8a9c96f70064854407b803201ea012c0190049170600c85c09693382c5a4433d8ffe0cf251cc7d10d6d13d61298a3880f34c0403c40ed81da13d239ec1c50e79260e3fa898296f31a2c2c5463f8b9e21421afc35f0c7d000e0018d0696ef000c6ed4b758006326a5b3c0031c7d2d960018e3896c7000c6cf4b5d8006357a5a8c00319ad2d3e0018e449697000c70c4b47800638c25a0c0031c912cde0018dfe966b000c71a4993803246023f5c3591c851ca61ac872881bb0d3406e47b7869a1eda0f0c34d03c105e63f58178917f0edc45f4395872a264a033c0ef00cd02868cf80a09663361c44a4b298b2a08641a24b1f800636fa58ec03125f92bee1b58a4e95ef094c8ad4af38f92486a576c2d30f92086c86d462d94ce0f0a19ec62d21e5084619f833d0f8e084239ec301072119561c683890caa139a28dc1c10a360e3c36a87c506160d7424341b58a1e06d239ac7350e7a1f822edc2b30bb52b0e3eb87c90e912ade0198123225e43ea559c68913e12ac678b905303b23dc2553c7ff25fd2a963ff862f0e952a863198290952f1f443d74a918e120d0a543c7e90b110246016809094e31bf41a8872a94b31ff48ea49518b8e16123c4c24706ae101a2f3c7fd1971146e1dd8a5086db0eac1ab875a836b05742f34089811245ea07cc1b50eae15bc1b6878912a203e410a405b8a36139409486c900b613322a7c36f0a9d046e162811a94a307041c44a4f90060f9a443c5f1110d29263a58a438f9e1eb251cc35f12fa0df41f2466f877619ba51bc30d12f928ce12692ba92fb094c1af816712fa0d02514c24d256121ae12683c122b505061a981408b6f1ff41de886b22bd00662db801904c919be84c866e941b4c04101436186c21c241a0821921cd2816124929693db1e743c987e093c717644b849cb94e212f24d4cb4503762ce24cdc6470c921f82447c5bf111d1eee3dd83ea88a315a4228497f875a278a4bec7c721b525c68a485c10c9a0b5a4b7c9f716c62dfa4b3c21b0f920b5a4b0c7a7091524de00f815292571b9c37485c091ef086c16b48e591ca1aac69c48e5a0d61a9c83848d5994a420a449c89306960d2454d48cb86962e52462ca05141a28e4519489ba12e2312449ca9106aa2f2a444c5fd0e0e10aa14ec2b3053921a62e490e0853b0b1431e85ff00160a720b4c1f302d12196036826490b7482c3a7480586aa0d5c55748018d561a847db47e78ffe04ea3eac2d921a21f0603686c68b3719342cd47bf84520b623ddc21b05b11e2e2e48aa48f0b17242f689a48edb1fe435b409f8b92041404f40c1857203023afc105097d1d6606d8a968e271f1c3eb86b68b3705ec15380ad05b102f60828031012e02f441488312182229c14e859b21f51c2e40391968dd71a2448546e381ca0b62366c64d0a591ad61228efe8cbf19cc3fc918a8cb71c4c738417f82fe1c6a31fc2531425164682285911e2516be3b783908b1f17b43ea455b8096351a265c0290ab5106602684e50832132a26fc6cf0a82137a2c5c27105b1153e294830e86cf1c241b344ff86d24b3a1e7c3b70dc21e2a1b6c54f0cbd0896401836c80f30f5410e822507a60f0c03c83c486f31b3c37943318af248420b9c1730e2609c41a2420f90ea2b0a104c5d904c9036e53a80db138625f41078aaf06622ab410492bb043e0dac317880307a61a2c8c589cb0ce219ac13a8a5f0b8229ac3a5433194ea036c3c2429585ce2a1a107c0db1386083c556828385da29d2107c8070e2e16ba104c2df150d051640383e681b729d40a2825701b60a4c07282d70f92436c5de828321e9051654381452242083a0a2c0db150e0a5454a820f077a2ac436692bd155e1b841c9863f155e163c5318809100e2aac556823b028a196c110850b0372294c4d440db94ea0824543825701b6436c403820f85c22ab206dc35d01b5082646180da83c71ff43bd40db8b1e298c1e9897d151e036c55887fd03c62ab48908cb907260ef41a38a9503660bf41bc888910fe49645538579257a082403587e10e1e1c2c334828b0d6108263ca861883c729d404690f50b15036e53a86cd0d6a2ab43f38a8f04ae163c53183d312fa0ee432d82e1150e4af40728aaf00d61bf41a681bb0dc20b6454a826701b61e2c4a7887f0662082410784ff03c624dc1e746cd8b1e298c2a886cd10122aaa366c5490aa2468c55541a38096068a35ac8070c7f4af42d7c06b23ad13fe0ac816109fe08c22c7c24d0b1e4aec557458f94ea449c558824d0b1e2a3c0dd8a950776483455682ed05c2270c54380cf2251164615b8fce8b1f0d7453a824d21b6201c55688c30b170b8454341bb874206ea27fc579154d0b1e15280ad058d126631786b288d3187431485c088a3120c514848a81ef03dc24c432d8b9a17242e79088813f027c05f430f811e06aa17fc85b04d50a3e08080bc818300bc0eb80c0821311446f68109057a0acc6788cc6821311443ef87cd051e1ad4084428f88a20a3c6ca830f05fe12bc11683d707b22c6c196834f1af629b463b80b523a10426228828f1b2a0c3c17f822d07ae04241728d23167647441a78a7c85ff1f7c1ec83d318260bfc96d8bce861f12bc1ea83d707b20f4c58f8b2f0212)) (q (ReplayFast.packedGroup 6 0x44c0da84ef0a76062429a8007036a044c277853b031208ac117821f044e29842b5808f078115ae277835908290626117822b0aea15e410f8227035a0e646f08a610312328229dc0070226280c00680d5036a0a2429d8de119421c6c2e4804b113a227c73990b12172388c173860e8a770a242778113045615d42bc821f0812069c1cc45358aea15e4047839889df044c3e587d90ea20a2408987cb0fb21d4438b800d01aa06d40cd85750af20dbc1e0805102862c14580850f1bc205fc65041138516001c117821f02261d041979167033a18c408c87cb043e436c50441138aee15d40cd87cb043e0a2c86d89a30c66044a24bc61f0b81044e0899229000d044e1458007022608bc11585750af2087c11386e7082a0d5c53092eb073110560cd857508290f360c1818519110f060cd935e8763050c58241b58d36001a0c4c00d14062b4c38d40078f961f4c2a481130f56001c23b8673045e087c2bb818916d6310c1768117147d06260cd87cb0fa6152408987ab0ce6001c2bd8477031208bc2ba821f0a9a30645b683b117b606d21d8c22f0aea087c66c80b7036b045c5204189845e087c5838ad105da045c4ed41138336044c736400783361f2c2ba821f0aee15ec0898e6d0ce6001c0c48b0515f22c1c56884b105d6268c86d91d525760d743ac87eb161106263e987cb0a92066c0898e6d0f5e19cc32c85750af215dc2bd81b50a9a08ec5b58c37182e1c0462187f305d6268c1de8be9079a06cc1d884970312475455443b18fe615dc2bc8c37076224b4480858d0a1e143455484c718890ec62bb857b182e19ec3f987dd0d5a0bb407e82e1147e099c3718bae836b066c0898e6d0fa61f2c2a487af0aea19cc6248b6d0aee310429a839305d6268c1de8beb076215ec2ba8c190cf61f2c2b592bd0ef6312c5ea87ed1105001e0cd8113000e39b2089c19b0aea15dc08993071609044e2ba857709dd001e0cd930119a615d40da8b0516da02dc5208549045e087c66984830226076400341b58ce606d42a687011c3506d6339819b0af62c1c57c84b11c35066e0da8581033638bc1e085490fba1f4c3e583211b3a4dbc14587ab1c560034358877d0d4231420cdc549044e087c5fa81fd01a2066c1fec5b304c90fce2598bf6836b1524113821f17ea07f455f8549044e087c5fa81fd0eba1524113821f17ea07f406781b50fba15dc9b791330bae0fcc2978a3f05da0ba462183fd17f90fce2a48227043e2fd40fe91330bae003406a85c30f961f4c9b787ab0e320fcc1e080cf036a395c7298ddf0efa18ec86f89b5148e227c452885321721b7c29d475d8af215dc93c84d88b0315249b043c18a92089c10f8bf503fa2afc5fa83c11a161524113821f03fa033c2ba85770af61604682852f1882305c51f84b31a1116065fa8d1f0a92089c10f81fd019e1f4c3e5857508ee34643d58d090efa2fe462643c18a92089c10f8bf503fa03442bc857709b216d4132432f8456087c3a09167087e0692171d1d501b506d62bb8b6b0b0206d45b941ff8a1a314a0dac57503fe2db41c98549045e15e410f8227077e0f045a18b69169a1d7412387f5065e2ccc0da81fd019e27bc17782e316de2de459141b583fe0e4c1e08b4d0af22da42ba8b6d0fea0efc5a1875d048e0cbc59985490fba1f4c11587cb0fb204fc0da8341270e1eac3398b6f05ca490459141b58af22da43fa875d048e0cbc59983470eb6225441e81b506c629d22c0c5750a962db2100c28b081107fe2bb8835040207fc1dacb730a962daa0ffc21f106a07fc1008dc10f960ed42a583a707d630121dac577076a311a100c1ff0b0208046e045818aea2db2100c835076a301a0ffc8350a92087c11381ff26764b442ba8bf90402370c5b683b518990806113854925a220d45fc85750af6306441a82270a924b445fc8c07043e080406485750aee3104520852f17b6302423b85810efa1e046e64c098aea2db41da8dbc8b0315243ee85770af611dc23592db19661602603c57518992fe62bd8bf90a96307c2598a4697f315dc2bd8a3f0966305a41ac549043e089c0ff87d30f96482c3d747018aee15ec41a8c16865f1c041a482fd065e0f7a5fad2090bae10225f9c04b01f92fc66c4831b1cf92fb6025804d01f92f8e6ef93691af92f7e3808e6497bb19ac33885c097b712cc25a8c4886cf445409790a306ce054a0b4c12f02d12f5e09184cc979f174c3a1845291ff1d9447f465b8cb60dc20abc15708d52f3630892f100e91e2637087889797174c3794bc58ba219da1ccc1b9073119060318640978702cc32b82a8978309248b681fa977f03bc0124bbb809a042c4d38b8a899f048c2674bb9a58e11d44d84a878eae152c48488f9150d28863eb87c90e95266606381128c2b1aac0858077104e246c309c6150b32184a391c02b19d51aa635487230c2917e62fc8a20855b42c42ff880d05860ab23f3c35713324b8a00cc0190fcd25c600c897093c700644f1492b803224aa5d6c01924b911a600c84688ed300643b441c78032071a09dc0190275016600c80588c33006430c41bd803206f230dc0190c35185e00c861694bf006452f41bf803206fa5d5c01923b92b2600c8ac88f6b00643da484f8032213a2d1c0190b4519f600c867c974300649624b9f803247ca5ccc0191fd92e5e00c9148972b) (q (ReplayFast.packedGroup 6 0x36f404c8089040233f40088dcf0512322c0158075006e0c9c439887b0da21f7411787cb0af2087c0068a0301aa2fb412e82ff10360b0c42f927b06564964185801f25061ac41f5811112d105860088dcf0bc21b4404487d3044e0e3c090c30906ca4452008c0ff00a20c8c0b08cc50146353c12f8010814700f404487dd045e09942d9827d05b2139a008c5770af202241008121267203fc028832302c233149808dcd1b86048c35f83f5001a171c06a81d302be215444e81a3191600ac5f6871b002236e405184711b79068e144808882c315dc2bc80890402048499c80ff00a20c8c6e181230d7e0fd400685c701aa00bc0b08d4f04be025c0e9885310362fb40d141d3800e027431e86451b9a11cc6de416181fe01441918161271a36e20b0c08901fe0144191938b1b7a0264017800d0b8e46440b081a38512322a0b0c0ff001a2fb444f90b9114e209c44e85770af202241008121267203fc02883231b86048c1fa800d0b8e03543e5821f101a0974007833307d62f32090c0751af20c8c67b40ff8516022601b80891b6a03fc6c9832319f6049402840ff81fe00dc03a8d770fba08bc2eb812106fa0994140801505b20a92090c03701fe175c8998d4d006e330c1468c890fba08bc10f82811a520b6408882c50562044e08089e481ff00dc2bb857900ea35dc99c8da3011236d435f83f5000e027400680d50b8e03fc0899133198604846a6825f02c236c42398d9d271a19146cb8857113a21420b0c037011236d406a85770af201d46bb93391b461afc1fa815f056e18f448e88c71b4104863e5821f06fa436c1e24113806e15dc2bc80751aee4ce46d180891b6a4e346cb8007013a1ea46d880ff001a035435f83f52266330c202889d02be35341be8265002a005c15585bd061903fe04480371b6a01d46bb80ff000e02743d48db10b66003406a85770af24ce46d186bf07ea01442f18d9721be22740af8d4d06fa43a400f82aa81ff02243ec87cb0e96003401b85770af201d46bb93391b46001c04e822f045615d410f822700a217742f18db11b2e03fc0e781f919864e040bb83990a56298207fc0d5006e15dc2bc80751aee4ce46d180891b6a1afc1fa90df113a057c2618d4c811300dc03a8d770da21f6411580891406099c1a1830b01f3005c77d4089806e15e403a8d77011233ec113822f0456087c1978a610352174c3688007013a15d437987a71b260a341e68759074e0dda044c03700ea02246bb4075806e08bc11585750af2087c1138075062e14cc028828d01f229840d68633073103e603a8317006e0c6407c853300a20a3464482811a52012c003809d0e8210e48b392f71b2e05dc6d88da10b9a042c4a340f99a3e0d9c204407585f6098401b87d30456087c113854d027e048418d80f91b260e346e7933f0512370c64586c900560a2c0068a0301aa012c07f8161034e01d440f90b124f60bf454a40ff8512322c02580d5000e027499f8dc307ea1d148b3829725ee05dc2de8dcd00ea207c0af82ad1a9d03e62a6831b027e00dc117822b043e089c07c8db501fe00341978a6102260a046944113806e0a34644933f1b46012c08983c11b35044e01b828d19122afc661842f082a365c0098da10412040c3428db081ff00dc18d8db501fe1784948923081f30a242a6828b000e02740d18d69043e08bc55f81110456153409f81a71406001c04e87a7267e003406a812104c215d49c684ef022632846478c6b193e31e42e486c921f6227444f88d721722f5c26786110d52183c27485110a1a1a8455b8ac11392074c07c4113800e027402585810b3a17242e28ccb1bc237c43918473103e044c6ec4581809603542ba85790ad6332c6f0810103061c8c4e489c5104e143448d86108ad703544cb41a38516003418d82fb196209f46a5856b226633bc0d1938d1bed068e08081a28ad703542e185dd0bc62fc449e8df68a9b00dc5fa8cfb0a670a2c0284367851636d2044c5d700820a041b34037806e0a0410f8037051a14cc1158347034a1f2c86d87d906860222299c037024b175c90440898c662a3201bc00d0812014419080371406003c9c68df710c6229c413827f068e14cc0928cb0806f00dc3ec83470f961d2c1158267068610243ee822f043e436c16c8a8d22d6022401c8d6704ca1774358403780a20c4c18e85e1001a099c1a380370e2e153406a8265271a00e46be817f190915362f087d904560d0c368853b8e5e0c2a01bc007013a44c437886d11af1002601b808f001114d655f8cbe824b00ac03a812517e514ce6da8d1f030232c2277c4ef006600b463d44ef9a0200ac64744158af215ec2fb842a878313940cd88af25d10a660678d66836b1a846f8419b89ca203a0c4c46b1ab5058664581831b89044e04c880c800f001c0898a0304ce1f6411581b503121d142f09115068a0f048b38415068e142c36d819b0fba08bc2ba85790aee15ec1b489a305b21fc4538893f1282238444c8299160a2c0457c8b0315be091c0b08bdf0a6620da0dac113081206d4047916a8783066c2ba857715ca2f4c2a68bd4836b06d400381131406099c3ec822b0686066c1e0834b0c0e01420dac1130312003406a81b50aea15e46cb85c909de14ac38b8cc089df05dc089800d036a365c2e48007267e368c0288ab703b22afc6614189800e) (ReplayFast.packedGroup 6 0x7b403080ca8a0b1aac3c544ef94be028a274c79902bd133e3fe86ee84d7012c0168073103e209c85888a704d6166448144c38c62359a24fc08d05a111662e489a48803012c2f6802d0b92100220ac5c9135510261e987fd06ee16da200c5850c1e0b7c4d343f58e3e3c720e2c4e7015216e40e282a487e32e941708c0e838b009413d81c5060219521f7c1bd005d0f36097802486f3177c1bc43c19386050c4ed435193d6279c1a889f8841f21d4440820e8717007c5d6437781fa0c2a1b3c65308d507260e48024851f1d34381830a8497060436b411180520a3a015c24b01ca00ac088432f8436477a193c3d702ce00ba0e5c01f039643742a342ff8ea60e2a164c36b0c5e2a9470a87050e062f7496d42c7a2de193424242b780c2017401742ad855a0a5c82e42ad885a413c90590650b8e2e2c5dd8911005222a478d8e1708e2123c8284297830e1c9430a42938b8e42b2130c11704bf079c017416d8a0a44f40b6815284bb1d9c1de87ae84631a2486584ab1fb108be3848e4e845709340e083bb03f5087e38385210ea1001e00386408403001c2fc41d3800e1cd20dfc007150906e6003888e836b001c4cd41a7800e28120d1c00713d9065e00381968313001c163417f800e06fa0b0c0070b7d057e0038a6a8247001c55a411b800e2b1a08bc0070db903fe00385f481fb001c36940d5800e4a5a065c007173103160038b9480ab001c02a40c1800e255205cc0070bf5028e0038b8e813b001c86c4089800e218203ac007218500de00387e0805f001c118402b800e032c0628a9d04920f640728231140a06f41398e5e803b3bac13f8e868023167c22c400f8e821bba006d35d09cd001e044828b0112001c13e800e800f001c9c6822b003a087c044820100d2069c01b87cb0aea15e43ec800d01fe02e2006c0890a6600ac00e80371cc637842e7856b05160032003d38d01120044144801d01120804299803700ea001c04e822b0aea15e410f85771942069c6588123191e173c35f856903721dd449986e480234e340088007013a07e40449317003a02242998037005e0a241458ca11962323c00680d50e3a23b200ec0110112001c04e87dd045e028c0fc801d0bba09f41458289271a099416c800f0802005494180c119060ac41628b2281830224145800d0182172406a8201271a0a24277827d132e003a060c01d0112004413e822f0fba0b642ee8265002a4a0c145800d01aa001c04e80a303f24e34200800f08e600dc03a8df717c637646a985c70d7e0fd4158811a803b0044003809d014607e43ee822f0f9615e410f857b271a03f48c18433086a003c006801d0d62044416c82650026005c21585bb0182057c18540c180ea030200ec0fd086600349c684350af215ec8c1800f0022001c04e80a303f201d43ee822f0f96087c2d885b522360074357811705b2057c18580c19afa0304642415f81120d746b340fd81120a2407e85d7034503f6044828b01120a24008938d000e027405181f9006e003407e8e7d1c2233a46558df10b8e013466d40fd801a171406a80890fba4e3407e8533045e15dc2bd828904ca09f400a800f05b209740b0817f036a057c42b86350c760aa40c441b5913a24444318dd3036a321a0bfc0d500ea1afc36f8be302fe048a07ec3ef07e2374a051c0a300220224003809d0fba1ea42ee83c905160a249c6826523ee004c360911b0889028e0e980890516003407e87cb0fba022414586b1001a4e34144822f043e097c64781b51be2028c0888ccb057a04044fb40a3806e4e346fb807517c61afc1fa8089051600342e380d5000e027405184751aa63764159811a84bf08bc3ee826705b20224145800d01aa0804144938d09de1f2c3588037000e0274196899719561a8412f80a308ea320c64b82b325c9097e044828b001a1a84144822f0aea087c2bd811118f2359c15e92bb06d20d745bf8b8512de089e53e81411675074e0e980ff0019074e302840f01120a240d1d38d0889058606a80890a6600dc9c68df71aaa48d443141238af215dc6429339193d04860fb924e81731d241cc40378022001c04e87a7006e01463688a68806f1b6c03a803700220e4c1938877129e0144003809d0f4e127c0448d69045e08ac2ba821f0aee360429a8289157e069c6428111030604044e789c713921d5c3f4878680a30044003809d0f4e127c044807500a22f3c67b401180ea004405c933f26d2363205cc011011201d405c8d8d0512321407f800d140603049c68d7c81830354044820100ea33dc01581d28173022414587d3044e02e41c7801102424e34028802f034600340608e571ae632c46fb83f50246097c04b8bed234a1c6a090c08905121f4c11380b9071e00449c6800d01aa02240608e5719de35cc6588df707ea4c0438d827d1cfa22746a590b102be49ec35d832b0611030604486d10bc2048205cc16100220224100821f044e028c0fd80ff001a014406a80b90512280c0608c7900564e3466581d38b92265a060c22f0112087c14480a302220144006938b03a6325c04c80c11062229c431938d191d074e02881d7057204044e840b981460a4c04482c919de02e41448cb08173075c01780991cae048c1fa808917da09f46a5825d057202e20b0c011011208046e18cfd1b9e0fd409186d114f205840518cc52716)))) (q (q (ReplayFast.packedGroup 6 0x141475b458184d641248268599208d14ce58f8d2b1d3e3bac7d38fab008e3e8a1fac5dd04ca009c980938d003a0ae4299867307ea16042d0810b1e5e030478f45819dda042c740453385721774132801502f6009c98d9301271a00740b587670a660f641618445089616043a287a30f3201ac241820109d245ba2c0c5810b3a1682299c2e90a6516867478e891d1601262f680488b3b09ac7928f1f1e4216662e386ab0b09160676a83231de115ee04685750af616048e2440185760ae47488f351dde3c8c060c0c105c210022c0d38d22662afc2b5c5c30b66139c07a801d0b02153c44d856b1d4635747e84581855e0aec7cc8ea51aba3f722bdc01d11b61b8a2b5c2b3058a418475d895120c9153e7cb82b31f5914d677582bd1f5908e67a28fd51fa217b411c44ef899a15ea25ecf9705623baa156c0d3003e058427e817484631a4c28840cb8b4a2112053cea305623a1a024c6ab08b100761408049019609f48a7801d014e0ab206fca2125b5029e053827d003a0fc407d8049229e09fc0658271059a037c5e0811d847e4b6c54640df84fa01248a780cb2412188c504401d84621774024827d229e09fc05380cb003a4c6c13282b10572005494180f1023a2f0406f423184fa01240538275097a19cc053804904fa09fc13a827104e612f42ee831d12e216f48d082c3229e2af49c6931b040611cc37782310b3214d415c84ef1db1133608281011d6d12f618e851105ae05ac2b383a3a636080a18ec22304364c6c0fd416b8bba026a024c0a7271a012407d816b1786029c242416b814e09f402483f1019609c40b58145259e0f9c401849282d7012406580b78d662822024c27d04ce12bc2ee82650026005c024814515ce0f941f386c7013619dc31286c1042e086410d87c70b7a0e3c16b830d228d01262ee8265002a4c6c9c6827f04fa029c1338049250603c405b831c803b032c053931b0bba099400a928304fa03c405b8267095e007476d818101be153c035816b07461bc427486ee863b13341588f19003a3c5476d8581097902de15782b9063a3b5a024c56b009209c4161938d04fe09f405380cb04ce14d455e897905d202dc2c0c01d0af7042c78b456b809219cc1d6404985864e3413f827d014e012429a804904ea09f428882712636177413f80a70196099c257823f065e153c16b8971118a25e404d84e907460ba405bc0b715e114d67818eab201e36446c79003008e401a024c27104ea4c6c13e80a70196012411f83dd0a9e25e4299c2ed1ac9012615c851101e23b64165864d009213be1918f1287730fd417482df174e0ee456e43f58ad614d21f8c3f105760ae478843a387ea3c6217bc4ef0ced0716222844b0a420282078c1c5055e0ae477940a7819609f40789133014e453c3118d66814f44cc2d984e70b6a16c401e80cb04ce12bc06986230036007c05382d107ce0f943e387c5043224e48a342ad8d66359a11fc893041e0bac17689d2841f15ec1758dfa81e309f401e80cb0aee1a74069914f04e609c413a82c3260209fc13384af0d6644cc9c685c30896142c1d1823f0b3212ac8cf80f108ea01848b4889305ee083a11fc6b3200e3aac80790032022042c29986d7047e0ab21d1d38d26021acc13e803d019615dc34e80d3229e09cc138827504fe099c257858107ba1664255919f01e211d4030916911260e8c2bd45998896111427891830a422a322c0c2bb0d6640b48208eb1074e14ca2bdc9c105da2a6a266cfd31fa23a8c7ea8f45021612f62e4824a81970a0406543f19e060af480841c59e060ac47e1411d9d4606047a240cb811a04549c69301023a00f4266808d088a01940e288ef212e09f40f886b3041a03d41f8848d19c6032c25e8a890566234c1ac8fd51232184a1f8c44500ca180422584f123062a24290835906aa0fc2266c11d099a09f4106827d260203948de82c301ea0234321827115ae0e5c10782f70d6644cc9c685c30896142c44982ad1d550bde35388c0855b31d48079003120600b422c88a7113e22842cf85e910e242e487782f70c261f9c32e420f8d66415c75d90612022425c10787170c2a184c0c089191eea2294156871b2095032e82b8ebb20c2412c84b80ca823b0a0408e45798fee1eb22bbc06d2265047613f938d02390e8e45e81811a5d047608a803d058204742ba86b305760abc222806504fa071410688ef1fc607c435583dd07460a6457a43a387720e8c608915517c9047608e84cd84fe045208ec27f271a11142258601023a46a4050852100d5047687a8ad701ca46f42ba80f504e209f401e80a9088a0194012811d08960aec55f84cd0a42460c25584750f660eb2266c44b088a2a348168c7520823ac480d80cb0e3600b4246889d08b2460c46b85a109c613dc26690328aeb023498081148a9b1f3c3e2874a892328442488a26875f28742488a4c875b15341d783ad161515ae1d7897e8a9b30141dc8af080c302a403092488a6b275c1dc8a2e8a671aac0858a2a8a231f5c3e4806d00d6191c363892b0e9508e6019845883a302a432b9153177211aa024c3d90091032e4e5871a809317644f184e90ced011e2e4802902021aac42886d71ce6229c44f800b0092011c41888712172233405d82f70c2612fc11c835b0a26248c65d889703a20852060c40105da26ca030c0a90182) (ReplayFast.packedGroup 6 0x92e7748f051e1e10247884047859a09fc1df8545271a230c11883d9003a43d417880472416178413280151532092c0e9844a849717ec26791d4808f0efc13f90f505e24e3411882c3003a0e4c30882bd0b36092c26382bb0b4a3a6c7bd8d131a2e011c7c4424b857a0bc42a2938d077e230c11885fb23aa1ff422d897720ea3b4c7ca832d0202092a308c3bf04fe43d4178938d0462184438b84c7057605447728ee11dc639fc76e85cb0d423092308c59b077e09fc87a82f10a8a230c118801d0bf647543fe83c708b60df478986079e020c4c77245fb89260aec2df459b877e0b2c1ec8041022f054412981168a8b0efc1b5806b04fa1b8c1b482890462151415e82f1271a054415d859b0b4a3a6c0608f7a8bf33efc83a80c11da5151611883bf051209f41b5836900d61b8c0a882f1271a0aec2a2859a8beb420438f907c80ef040403b45e9a55223522d2cee1057a3e421c5c2650b6601b41c582aa8a8b39fc76e80c11dc113e62a09388877f0efc50441b18362153c03587bf06890efe00e80e5047e17a41df83c309f24744128803d0a890efe1df89070a6f14dc89944f989f200f48e2459b9daa0af479f44f98bd2039411f938d046209942f0806d0dc609cc00e83c3054200940a8844b00da16d400e83c307060df42d291e5070a0e0c150837d07b2166c3d0855d006e13e426c459b8f56166c3fb852a8bd303942f4823f807209fc11f82648bd3039400e8abb0791178e3d080368b7f3b6415e8f668b4b1f0c09e45a19f7e0af4778459b96f604f427b84d5090215ae949938882f71774945817a846315ac91085dd003a4c048e28265002a05ec2cd879f0b3a08c447b90da8b3b09f41b5806b05a9166e00e85dd04ca00540bd88c326361b1c33b82d505ae16f413e821b065e4aec24986ed08b616120bdc16b077a05ea08fc11f0b3516062bd85811d42060c1588e848b373d1c1588ee08b333c141588fc4823f047c38f82b11dc9161678982b11f9d16067e582b11e1515ee76c82b11e8515ae98091c51411153e388870d0b8115161ec82a107062a7401741c78ed2071c2a245378b6614b229ac7370e7e00da299cc4f160e2ab46248d351885147e06680248a0b166c16a44ef8c9a170217bc3d90c9a0b3417b44bd806e0e4407e8714894b297452a88bf13c1116e22d84a51489116e34682ed10290fc61c180b102f50c761c1802e85bb20bc6dd42bb87820bb472d80da838b467c0e284f106e1065e0cb837105731ce43a38036847f01b416c423989f61c52107c21d045a04620f8c23903e2418c390905a83e31c7c392905e823b0b7457140fb94be1d2a065c195033200ba05bce331e0d029e1f283e70436481a00ec0b7014e453c06580fb003a175c14684c3241207c200ec0fb016e029c8a7801d052200e424f8e7904c903ee06580b7014e453c00e80fb0bae0a3431886332412080c0f88bc10572083c1f840fb819602dc053914f003a0a4418e8039011a023c07d83f104ca16cc03685330239032e05b80a7229e007489993010bae1a8c04680cb0d660b42065c01d014e44cc351808f011a01b42eb85b30b864c0401e938d016e453c16182d50a66188c11f80cb0576403c7cd9003081317b43508a3c863b0c7416c90d104610ee608586848473404c807871d2015032e8208fa1203631d43c540a7816e00741458289271a032c11c85dd26360994101801505724a0c05342b9863a159c3ea40cba71a0a24145801d22664c0455f85c30b6601b406584e705861b8c31182b90772226c20485050b021614085905488133a7c22d8fa687730aec1dc84091d9e3b0445e878a8813170c02584010b0a41c428f907c88030bb413588e487733cfc1918fbe857344cc01e828b271a0a2498080cb003a01b42d984e70dc6188c5d680b70a5a04bc3378a08855f111427e844a83e343c448240f1888a112c27b852a816f007405b84ff03e2175c14586310c6608341f283e700d6085c10c821b0f8e1f1416c83432266099400a8017055e124c07842af8df20aa41c685bd061507c605b84ff003a07c48e282af052205141f283e7007208643e3880304ca0d0c2ee849307e10abe9c6801d06ba0dac144806b04720abc053c2b9097a029c1dc82b11faa03047e842af8bba099400b80150b364a0c20487bb100e05aa11cc01d080208e429a83b9057a4184060904a83e302dc27f801d007a14dc35c938d22664c0431180cb05120f941f381f104321f1c40183430925032e00e82af0a9e13bc06580c11faa0acc8304537816e007404692bd00d64e348999301157e1b8c2b542af855e0aec7cc8fe31d4a03047ee40b7816e18c429b8a08841f083c1ac88c48a6f02dc24dc5d7093513be75d82b31d45032e7e882b3209502de00e857b016e00e4144808f04ca16cc2ee806d019603ec1f8811d09de14ce16c8bad045202b48e082aa8197032c277c623093d02de2bd801d016e0a4211ccebb057a3a1a05bc239016d0fd601e908a84734e342ee93012636099400a802707ea4a0c11c43b99e32030478a42b9855e0ae47738ef91d06030477b42399ace1a6400e8673077212f427782c504710fd62ee938d003a0fd44a582d50b76071403543f58bba0994161802726024e3400e83f509df14cc28284ef0a6d13362668f168a6f012c13580730a6e4122282ceb91d6a)) (q (ReplayFast.packedGroup 6 0x4e3401b844508960abe27d852a8173009c035811d23aa0f4c98280b90b820cc415741eb9a6e050c712411f803a0f1c08e80c103d6047c1b08117060629a20f5c35f077e25f208fc1cb0182047c08e835d271a06e60e58027169201b400e848509162f0c89881b903d631b469b86e106b225da08fc11d06ba01b43e085dd263605ac33b862506be047c401811a823f009c5a48cb3023e08e463686e11a6e0d642c2411f823e15ea060d38d01810ab650c82df172508e617682e10b5508be14885dd082103062228027039601b408e83d3003a4c14148938d07c60dac2258b49045e12142458bc31ad206e406082390dc231b211cc2e1117a1004400422f8bba1b0433b85bd047206d20f5cc750d561a842fa41cb80da04520dcc1b910763cd20dcc2b1057a3f8a036c11d055a009c168835d003a01b41dd8abf022e07cc38c824d21b61f1c148827704f20f4c01e80c916fa451c4ae81eb03720d7c03583ed07d2112a036c11d055a2afc0368117900608ba036c11d055a0b4400e88d1260202ac38c8481014a00f455f835d07da02d41e9839300da1ff447f91d5022e0aec697853280db0b4408e82ad11a20294055913300da432c38c835d052209dc1f68279088a112c21590eb09ee072c2b442d1819a033c08e8257055a00743e1811906ba32e43e387fd06820f1c1808ba0855f14ac22442ad8e3200741688027023a00f40f583d3088a112c982829106d60f841f183692602001c15681f9225a120417582af0a550bae003802f094606e2168c11d003a0b44899806d0b6616c49808abf15961ff41e980c711fe1114225846b207213ec1bb848085a3047401380cf088a4c1401e825702322e8422584450f860b041e9801d257a0a4403583e306d20f1c89985b1207213ec27b8151006e0e0409e429982be1bc42d88714823b009c168811d2389083e98f830a823b009c08e8291070a00f418282d1003a0a640638719078611143b3930500ca05a639e8024823b009c107836315120f5c00e913300da1c649808347070a02d418282d107260a648f282c107860e5c225876714ce142c17d833702d200dc3f1832502860bac08e8af485d70bac1708adc864b34bc192887910ee212c41f889512da0f7c57a420f803a44cc03685b10e320e1401382d105320b041e1820f08961d9c15c819706e2038c07384f0870b009c00e829907910dde3cb85e2860b009c16891c5004e00320e2c54f006d01661e2830305fd011e222844b0a42242a013c0470d1647dc02386b3008e009c00e8673078900ae10d822326d9009e023802b12be09d48d082230d160f6401387f914ce462c07e8668804f011c35980470d1600ac013895f04ea4684074808700b20c145ee4027804e011c01591a112be0174074801d07922e7c197821b04e209d411181c508fa11e40fe4027808e00ac4af827104ea4684111868b07b2177498d827d070a0e44410938d2602099400b802706160ddc35d87ff151a11142cc857b0142100c271889d11ae2f5c7e482b11e110e1632483838ed61702166c3310e1e1702015c02b0496011a131c6fd069a098a125c0390c460992119c9b108e64b1a0d8c4250c0500ae023870b008e197c02386b3003a011c11981b10bba4c6c1f8938d07924c041328249002607f423984ab008e1a2c00e83c9049207f42af8549005628d41c984f1089609d42858291068e08fc1748c03180a2ffc1228778847f28941188a4084671a2c1ec92db0ffe17743268a5f006e0e141e241b1808e2af402386b3008e00741e2837d054606c41488271059609cc13a8267070a0e0c9c683d9072619642ee931b260225c41329197238a005c3f187c708961114377840f0a162a3436c84c109ee05d40178233047e45147f5902f06363d7211fca8d075e12441ef8429112a286c4b18a4a836309f41b890d1036208a42ee83450f8e462a118ccbb040b28fc2a58a46808f08c4023823f040a0b341fa88c30b3a28cc1269127052209cc204844f0dde01ac16b832f0495113e03582d701d2482c5cf845b09261642204c06b05ae03a400e803d157e44cc0f9844f0926116c159cfcf056641121fac047047e08141668a0887170acc7a142cd847e03948d48577120d08fe01c827f10ca0b52102c0470462007410288c30b3a0a4413a82cd2576085c10d82d700da28845cb823f22760f1a166c2cd003a01ac16b8223043603a486d88d10f8a1ff41e3839107160cbc1dfc04109890e2e9a085fa859b46a43e48cb8840b011c00e83c9040a0a4413a823f2352282211fc06b0d1e24ac5104205803a0f241e18767271a011c8cf823104fa2ef416a82d307ea1f2403586930d1e03a449587ab0aba193c24241e5860a0e443b884d8808f00741df80470776079401c827f071507961df8047146600741dd9127059a14dc8a9824d118608c4102823f03c90b362f08cb3092a09920f2d38d03ca092c0bb81a502c60c1c22d82cd057a41d4769832d02021b5a166c60712ed092e249845b12ed07969c681e5003908fe1df801d008e0eec29b8205271a28cc893823104fa0e2c00a82ab1966116c060c5a101820af42fc908881833c9479b80c11d25011e1df88c304620b0c9c68545008e0a4401c823f04ca086c07285c325760bc4148808f0926092c15e8fa1203641042f6803121f6227c85c8c750c1d) (q (ReplayFast.packedGroup 6 0x12740af41a38042068a1d7c3af13dd0f3e3d18a0a838b0f5c0e241d7a0a63cb40eb8f84856716e42d982b2877f1f3c3e28748875f2db425b8b6e875b279c25b8b388757121427c848a872f2c14580850f14c50e2e2da8676870b1194241438395fe277c2598b1086fb2db44f784b316b501866d5806081bf18bc06f417f849205fa1b0c3a7125108be1d6822e81c303844cc409f8062027a19bc00925e90be600482f885eb002417a42f380120bca152c7ed0549097611d90ce82cb1ff412e40ed82ca03b2198c37d0b6a16cc42e82aa865300b42a14325801221b218ec3bb0a35027e004809e860b1f941e742fd8492287a010c00900410af636882bc85d70d6460142df826e00ba168ccdd14fe0d545ab42cda4420a42164c2cd006d08be11786bd16b10b1e1d58428857b1b3c09e425b82be48a211ec7d10f6108be1d583a915b507ae6ac90b4839718b41e441c7a58e137401141b9884a109c0e340198ffe1c4c00c85d90e9506c6222844b09e2038c8da41a58e1e06c20cbd1590a8d0646539885082f716c48c741639396447a08fc427004904768e280f9a602471a00ec43909050026004828d0039030611e89dc803b002414580090c66002400e80f900d6096a00ec0c1001217440c8822f1ace03e48ea87fd0cee16f42638b49003a1f143e3836904a6047c302839305024c6c40b81a522da04740b1845b06161edc1c881ca823f026c8fe83bd1acd03e60c880c1045e00241458281263605ec319806b05aa130c5a4811f032e15ec0f581b901f204720bdc0c1003a0644117817b14110aee05883288183002431980c084b7175c14682812412084619782d881d348240d540c180120a2c03580c100120074146828105b20b54074821105620aec1dd825a857700242eb938d055616e4159c5bd058d096e11780c100120a3414082110562064446185d7241201ac16c832f0bf508e621c8484842306441178a08837308bc6b382bd00390306004828d0181047e1178b4906b2096a060c11f032208bc6b380c1098e096c95d8219001218a41b58a3305024824548811d03d60d2c2df411f818200243149132818300241458191045e359c08f91d50ffa03043e287c705762d24004801d0bae0a0490491bf22da04740dc83bb047106e600485d7045e03045a4801d04ca0f1c370834d002a25dc3048cb32375047e0c8822f04b60aec5a48d67001200742eb8281241206e489383bb0182047c0e586e106b206ec159811d0c1208420dcc22f04b607ac0dc42bb80120a2c15d42bda24e0eec11c80c08577002414082b18d4644ca156c24d0c19009e01383591195009e0138a8a854b1fbc3f28c66847f1f5c3e4874c845f065c8e2421f8ed61dbc2344197a4460022044c3d5006e02241c141918c62002209dc31d0311025680a871f20dd01e60da8676804f0d3454140238ee2238a004c13b0d66008c0478009027601e4013849f04b628cc95d836b043207ac04a827f152204741a581510b7d02560048023004e127c95d821906d628cc047807904b6021c09d81eb032209fc1a58a9102390026035813b012a00240b4c7f90d61002604a8023010e023c09d8079004e007424f825b1692449c1de81eb06b205a41ae81910b7e002413f821083230074638819107163d9a04ac13b0d66008c043808f027601e4013849f0182096c5a480950dc20d640cb804f12ed065e00e8191157e0aca0c8c6b901520eec1524169804e00741c9825b169207ac08e81cb05fa06444db413ba442008a066c803043d0256144802280f30234011406d8cea19b42a74059818e05a2011c06d0d6601b401180270ce2201c09d86b70b7601ac1b582c9045e1b441b0402380da19cc00e83c5004e177413280152506004c9c6806d00460a44153844505fe180484d8bdc804709f400e83c50792009c2ee8265002a4a0c00b8013263601e49c6806d0cd647e4153844508960bfc04a806b0d6e1f1c011881700b21704212852a80470c2c41085bb004502565008689008d008e036844b0a16009c011801d079247e404a8445054e0d1c1e281c1072601ac1b8819709e22c9c066823f05be2e72118c4632195033600e839305d208c204acfbd05d23eea011c115019e01b4359811500da19cc0368095004e4a1c00e83c704ae39e406380cd23ee046401180e30049025600e809500d90a9e3e28a38847306ec0e5c1cb14460b7c5cd41cb85da0b844ff41b986b216fa08fc2a5054e00541fe411d93fa0ab2060cc6d05da0b8450740b99cb62ab2036c11d003a02e41dd80c100da0d7c4be92090b6a01c2036c027023a01b40e580b9018203e49c6835d1466449c0dc40f986ba0fb45198b49003a449c1dd85dd263605ac33b826506be16f400b825b061a0d642c090eb0a55030608e80b9224e030205cc027039601b408e83d3003a047c3fe83bd23aa07ac05c835d052209e411c81510b7e096c1ac8b4906c2045c07c938484b734dc17682e1137908e600e86750cda1e5428881c48173009c9c680b905224c1422240b9823a007408f806d01724e343fe91d507a60f841b591b900d6096a0f5c23903d5096e222844b09160abc1bb40b9823a047c3fe801d0f4a19d433680b906d603ea05cc11f003a1e543368675023a1ff415883e104b602e414842b1823a047c3fe801d0f2a0f4c03591d52372) (ReplayFast.packedGroup 6 0xc2c94182ff066a00ac06a430b84e2496a03cc93510121ea403c41b5846606d400a835d06d2449c186430786d214aa0dac1b506e90a9e15389f8836b08cc00a83d306ba0da400e84b30716177414586770d8e06d422240798d820e2c1e9835d0e2a01e2181c0211ace0f6401b4147828e14ac1b883390a1107761b483eb03ba14aa153c00924962e12119c0151411005e4d48b80802b00543ff91c30c62188c4f8839b008d005633986ef0c621114225827d0c46099400983a3002e0054899866b054e08cc1838523084a0dc45ee830314ee12f2183c6eb0a560d8c18585bb0bea12f2119c67306ba201c410830723861bd41198450854f18c4222844b04fa188c132801307460a9c38986730846135c8fb837d24b612f21bec00906fa133a26bc42509ee1b645ee44cf96e22da45a68b730f122db225ec00909ad12d64c483c888b32ccc5b88b7303762d0a211c67d09ee1baa0dac64909f206d21eac5c912990eb632785fa874728d428e86ea8743054c973864c871f2ca42f143838c661d3a09cc4dd027103be0779226859f1944167434387aa12f214cc7c705310c262b78a86803300643594261807609820f2c3470bd104e609c81e4804f00b422c401d804e0074504911906120d74186c00901b62dbc5688b7116da1ca4599430980122b9c0b5830913de324c5b742e18516112a013c02726020e8a16fc5d1092d08c634a830d046106960d28a80804f0074239847907060dd416f80a715ce44648a783e707ca0b843e382190686009a1bac28b06e90e0e140827f08950b7e00e84790bba11cc904922108960a2c14080090042359c16884ab05b20b544a9821b02d646e41524027804e183c0fd82df0b56260218dcb59135a2e1a186c4230c0d0c261f3896707c90b861f383e50f924b5a152c96f1c8e27d425a8b60849b120c21684a68457002459589fb05ce2e1a0fdc3830b3212dc1c1859d0b31078616c85050446457a0edcbb505c2313a00ec01d2256282200ed31b003906965c48b3f02822e0a0d1c64b178900769c6801c826f0c2c09b8308803b282400e81a303b619d42d087fd0f5e2e3430f852b04fa06920edc1a30bba44cc98a41a38a56282400e83d30a16076c33686750f3a16440d141db86ba07ec23f8549068e0e2c0ed92210516111420f82df0012133c18d81e083f711fc23983d30ace07ec126822b071646b4099831705be30bc004896f075a06ec4f482a51689076e18b85dd0a75007650483d307422b9c1f383e50f8e1f1410b821904360e2c36085dd04ca44cc910816b12e219dc0098017071e192c186801d1085075e0ed81d6874314ac2398a090a161774132801715ce0f948a7838b0ad205ac363800904364c0c16b91ad061a43ac18b854f004e0b7c61784cf0a720e82327c10b020a3a32326c12b0a11009e013897505ce26fa322c64d11d647f2320c0210c5f0b546b3462d93ea2dfc1778b528c4f06140c38e988927090424942cf859e3f62041c0710106059c0d346258e3e0a4a30ac7c70b2118464c289870e421c9483f460fa13a4d044a9454f8a9e2122306c27906850ede25384a90f920eda304c22d0fbe432a210c4210d22129a199c3330606252a0edc1db1561181e07584ac8463009407582308c07086c33345898ff6468a259c3e3101512964b9896a876f086c2ca42d385a62bcc16a431b876e13320eec2190a11051e295814706e1076e0ed81dd1dbd0a9625b84b317cd078618d82a503c208ec29c8589143a180c4e7431b894a27320f0c1e113910c5e18b8f7120b20c6c7f843a187420e7c4c8460381ba23f20f0ca5713ba078450b45fb9e5a040476245f98fde1caa2fad10f05b10a0e556828313850ff61fe84448653002c19443df87be1bc2191cbe1073e2bc218bc3171e9e0c8c7fe4317862e0c647c545e386c60d942dfc65b0a5507ee111821b03f50d162cd815316fa04bc1a245ab85be1b8461745a589421112075c0eb177d16863e48a968b3b12c44ec459b802a24da208d26501061b545624387805e0e1c20841bf8ece06fa1d0cb1507422baa2ccc38313ba12d457e45918f9e1f5c3ed82c883ff30fc0ff8c4c8b0b2e7c8b244c189820d2c1ac8b3c8af715ec1ab834917b116064c58c388af72f241a68c028aef0294065455d8fde31743f787268a9f153c19083151e99153e7bb83131fe9151e05680ca8a8b2e343d644cd899a04140858e868a87153c8df4537953a4592299c01718dd04ee7ec813a81a303440648a9c8a370654288c161249113ee55783570eb113e627d844e89b313644dd44e39a7e41143c0903c89b34bcc4f544cf95aa27442598ace898329bc1a68a7e893f27ac4fc835b137508161028a40893b1d9c1e14495846e2722249c245047626e2248cead03063d72099c1330615119612987b4803f492400f908c88c7086c8cd445ba28a265207fc0ff0b8101e62ee8078889f00dc1008714885300b40198e94884f189c39d87330146057c5e54137826e0e3a208c1330619103e9638821039910262d184a688031cfc0af8400871716f41c54395872a20945f043f3944a0fcc5ff42df85be102452b84b51861102625884b71475100e0ad8bd088031dcc29a43fd8956460a16fca5b18ce12cc61a413382660b7a1fac5d9036a1e3433b43f180ea054a1f4c7f70e950f862f0874e87bf))))) (q (q (q (ReplayFast.packedGroup 6 0x15600f80c92602049402b821d0d6600ec0ce801f03ce07b402a827f051207cc0fa920b018a0f349398a5100c6224c1ce889a80c71acc3d98343001231d45c34057803e07b40f981e700ae4824092920b043a00ec031828904fe01548a7874f00fa032414f80c5079a49cc5464063a416007c0f981ed00ae4824092803b0192018c3a7807d0f6a453c1754063803e03240f681e7024a4e3410e8063173e001c223406384fa007c905930103ea07cc3d981250076018c0b680d1024a08b43eb92d30c5d03461ae800908b1015e01d80570a66055202bc50b024a4c0490580d102da281c02b416d95861d3c13e836b05aa08f202bc0c9024a4e3401d805702d9018e0f9803b153e294202bc50b16fa2dec095805700c6111a0b6c0c9260207d428592090b664e3401d92e70732140c0b6841f0f9e070c235848081a303240f6850b024a4e3410e8b9f01a20a7c130805f088d0d9e7028c48868b403c80190111d56009e0168026845b0dc413e8344843b0d9c10e83d907a6359a10ec22d043a4a121b3c7df0f9a475a1a1c4e3202640343be901084f309e42a143398a522b34294833906de1d3c02781aa86730dbc2948acd10b50cd606287b4838307042088388851f428c14742cf894e0b3c254431985f645fa176cc5105da291a10ac199063106864708215034213ca199c70907d10cb604581490a650c66045851a862307e400a40278d42171400480270b3e37420d8d04d03624072181c5d30e8203fc8cc42eb89f6201417542cb8fee18743148544852b2ab414a89c285771f1c52140ff8f361e3c0af80fe8573185c31042b5909e0dc2155c7ab0c360aaa157d1f91acd0aae2a687aa853f01fc5cf41c7878e0ab41e241bf837e071a11ec02125b6359a107c26724b507e604680c6838f147420f8a530c0612b20dfc41f0f921f5c28e89488353117c24192550842102c3b441a787a64af437780c683131f2411e41098776103a065d15922c204d40d4406185960182058ca9d034d02b60a58149004a06f42a3401b832a052c0a48249003502462d985c3033206540ce817707fe02c40a4814b012206fc00dc1a7003602b40bf818881234c6c1ff80b102ee170c048819d1da6042441880ca821318f404883ff114e249487d8031038e07cc0fa8ebd1d9a0ad43c18664819705dc2e18091033a3b4c1ff80b1039e032c75e82b5163a071c0fa87b31d9a1e0c5b940cb839e0ffc0ce817703e6002458e81c6816305dc2e18091033a04242d98199032a022c28881c7006243ec44e88a711424304418887121de00242ee85d71da602c40df8ce125fa0a7c3ba8373074a0f1c0fc40b1833a3b440cf8eb30162032c7ec82cb052102c615d80b11d7a0aa416183dd0d420bca084c109012232b20fccebd012241320d3c2ab0552264c0d341c79d26024479241bf9fbe0244753417d819e05f2063d1c5019e031c0bec08b02a1031e14580c682eb00245a98d2516fd04ee3fb82df037e15e2099c5b10b6a083a031c06302e9031e08a9301018d047e1b08322818f031c08a803d04fa022c08f825725760d7489583eb0f8a1f2437182c10f8604645d0938d04ca16cc2da8133027a071c1ba411f84fa04e2063c7c30582047c0638115226616cc38c803d17de095c87a8119027617bc5d080cf02f9071e48b852a82fb05841e3848108d6071c26a92c6827304740be411f818e045448990f52266047416082570f8617bc343803d02322e840fc85b302760f8c1ae92bb08ea16c438c808b06ea0f1c08f83c7027204f41c0851d068504e628e8138823f15a429584d51361031e15781150e3200f413e82c10f86047c0638374823f095c1f181610bde0c0c24040c78b12022c06780c707861d9c518811f08890abe08a871906ea045438c85610116111401082ae823f0dc429585bf0602047a157c79706ee0ae4157430b871a1f3c1df9358860f0024045811d1ac50a6e004829a82fb00240108b4d16de1b8c0be430391fe0d9c3d542df8f921f443d641b1863e0c447fd408b811606c2128c7a5141506c612881b105be046417fc125065d0b7e14581b1822a09449c691330b62119c0d8429b85362dba0e5c1cb17fd0a663c68799089d0a1614c803683972fdc2588c008393072c1c44189832a01d406581c9031108d613384af142645b409142338f5612743d9420b8c2a1422100c32d040241cc2e59070840317142e3907483bb191404d41b58f9e1f141fa41378786179c1e3413382663f6409b4173846a12520a3c7e90b1901e6824907306323fe2036c009116100ae1448015802a0dac119401586ea00ac00a8a0b0f320f3c2ec806d126a1bc488a81270d9609f41c7406d80560054505878d0f32176403685230de244542de86cb0d9e01e41b8814702e6243c0e24079802a00ac2ec806d0de21b3c36585bd222a282c3cc87a507a613a41f581dd0b6e086c487827d1c3e0992036c307002a00ac50587990f1a176437886cb060500ae1ba81b5002a1474293801d00f2049c01585650ff61e543d483c30b2a0864036844507ae08042ee913304ca120c009866d085612840e2406d850a19b4036820b05bd093e010858b1acd00ae0da80150a3a149c00e8079079244b43e283c50382093c2b186c1024e00ac3158bc5013616bc1998d6680570f141e481c107ae1114003842b2512) (ReplayFast.packedGroup 6 0x87409d40ad843a02b212dc21d07bd093610e82848497087414c422d843a096a112c21d084d06d610e81b4842b087416441f9843a14d20fac21d09d1074e10e81d282c308740b0415f843a057a091c21d024503f610e80fc83db08748a340a3843a028a04ec21d013901d610e8074806f087401b402f843a00ba06bc26f1066035c62341eb8c4e219a0f3c21d03f1077610e824907dd035606a88de839b0afc85e4153833e4b9a01dc21d0076001c04580e302a605440f6807483834a4c5e182ce826f04dc9c68f6a826f070474b827f026e3dd40e68f730d423cf42e681dd1e8a249c48890c121620a720eec1cd1ee63cf42f681371eea1a842e68927082a1e1448889151db6000485890ef0bfe0cdc16181db8c6a139a0e6c1c1051a3a5a0e0cf71026e3dd42e68903114243bc45388710d4e042c00481371eea0bd44098df905863d145e18f6e826f04dc0e0808d0d01070609b8f7103823a5c2188f6d0042002423e846f1db63dbc0e1c4a7020a134a0e0c009021627ba09bc5dd026e4a4474b41379ed617747b8810b026e18c430f82811e7a012c13582c51ce60b0c7a285cf03ba13bc3688014826f15d40048f71021604347aa80211ed63dcc2e486ab0dae27dc0bb91f71402127a05ec00901790436015808d018e176420940c7843a031a073c3cb07a22e72072c21d021a2afc063821d157e00f45d080e50436088c9118719226607042d881370245038e073920b01c5039e905821d021a031a071c21d043600f45d0812f01c6043407380e504464e348998125038216c409190eb222104de086844501ce460c8758301019e04da0e0c10d244608740fc829083631bf42fc407780ee4d1c08841a9885a2cda0b9c10b13ed05760ae840280c71714031416da2a62f0c0e6856a818b0134062412b843a0852079c02d0ab50386046844a81bf08ec0b940d1811a0382044c03b01a607b410e825e80f31fa418440458d1204743ff804502be03ea038c62b092d01862ba8561126a282202bc47f2389014e3238696808b1a243ff833d005619c4335846f08fa11e452f824d084218240d48aa70112100200ac0d1002a3e540228f9300ae01e2022c05300ae3df400a8f950b9a43ec4538827051a3a740228f8f00a60a041458f410ab63da2029c0571efa00b40684045808a014c2198f9280a700547ca80571efa011421a80271d39011600a8f9500ae3df47c585cd1efe014c74e802d12060134453882700c100569808057008a014c08a8014808b011403840b18b9202c2038c0571efa014c74e8f930b923da438d88a7113e21c485c8f8b0d56042c17c861306b61b5a02bc0710516015a038c05708723e3c1468e9d1ed2061c0d58f8b00e2002406f811508fa3e543538a7c81bf015c7c5828d1d3a042c00484391f1e3da40c381ab1375018e34f848f1082018c48f405780ae03460298e9c818b02640148103002234ea02bc05702163e2a02bcf93018a3b9423e8f950d42002403889f71f163e4c0628ee508fa3e540688f7f13aa320402b40d180d2346c2168f8f052e031c7b440c59f2602d4080800900d201c47c581150d5627da058c3291ce502462e681ea80f3009c7be4071a38e01c49808ee480e3014c74e8631020201c413e8f690042002408e89f123ee32744fc40718bba3e4c0298e9d0d323d0402585ed064a0b0c162928d1e91018e2f588ab2172233420b860b0a1a12e202bc4711f01014e010827f1e82014c7a482d5058a01560048b2280a70a347c9827f1e8217b41448f690012023c12592211f2a1714350892714fa244448d8915216221c487788131f022f0c1618269069e0bca022cf8b008a0a047a0404580a610e421e8f8f1d3a01141458f6880a73df402a8f7f00a6015c40f8063051a3a72031c02d00c3042c03940578be2014c45490b105b6255c7c082c317864d0c7a440559a3610dc2198e9d1f1e01141888f68808b0d1c034850b030e06ac7c5806905023d040048021021626ec08a86e3250e29b41628f48803f080c5684011a18e22a4026848f0022106a00dd183067d001e980938d003e0bc40fa92090b66139c030804524b6087490581250512001c00d803b25ce0744240400783da07cc0f3852d0152087401d8007025e04ac196866f0615001e4c980b1004a2eb495c800715860ad2022c01f241216cc17881f303ce14b40929301008a14c40979099071a121c3108a08808b07b40f380a9043a00ec196801b0669007e90485b5024a4c049c6920b043a00ec00f81f503e607b43d9805700aa4834062806301be03441968369032a089418e848702c2161403887c7175601140b6845901e6076c03c86e1012101e603c871f036105b600f81ed043a07cc02a80d106d2015c0ca816100c600ec24387c717560cb418e8225241a482c98081f50f660d0c079c2ed08b1037e144914e81a3015c00f81f300aa03140f68a3322560fac3e3821d0076166c1f893250a5603cc20f83a0818b0b4c031c27d229d015602b9301003e015413e819f00c604bc01082d5047a0abc2df406380ae01540cf853080ab015402b801f03da079c904821d0d460adc0318577173d018e905938d2602049490485b5003e07d40f980550d46031403182eb01be2822062c21d03ce07b415b81f3007629440e08ac5079a0cec052838680c71ecc0048b130689)) (q (ReplayFast.packedGroup 6 0x3b642bf875e818b03143598f651eba1aac0af40c59eca3d7408586ab001211f42378ed91eb6031404c811100ee20ac85c88cd0c2612fc289842d1ec101ce1468e9505023cec025861f0c62174c0398f6703363d8421c81a11ead01ce02593011db200a40808073103e430485881a91e8605ac277802103e906a60049343058a34320cdc28d1d2a0a0479d804b03363d5c214911f114e209c039810b1eb9066e1468e9505023cec02586330ba610bc3dc8f5d1eb23d7c085819b1166209c55f8ae11db106861dc8f5c831f054400a415f80122dba00cc019068e0ab4175401ba1d610ac2fe801a80330d1c31887ff238e00642de85b501f6057c559938d243e4a44009804680330d1c3188018831b087c8a040438086279a0b0c9f913ce010c4fa412b952615a2044c27302fd01760ca819902c204ac044805d173d06160a183a9026d060e3d2938d157e258209ac461081104b609681350f461e949058a0c82f3064c0bf4003800606820b2c00325c1056e001890c829f000c4844135825a2afc09a407f849207f4330822300fe45b2096c567025a053c30c85ac829f19cc096414d8fee0aaa09ac567271a122a096d1fb224e2822084c7f923b1038e0a581dc81bb059c0ee407b81c6001a021c7ef1376144c120815b06a61bf4021807b11fa26bc2a480dd13f6449c5688143031a3e3441c86db10f6059463f89b681bb26bc2a4832b04ba152c56889f3021206ec4f4407b8fde144c12080dc808727ac03d89fb0fde144c12080dd11fa260c8f0804280f71bf42898178808715f44fb8d67054a083c16e40059e5e1a84798400380062afc0214003800a01ec001400596a20014018856f0ada05345a7812d16ca0abc88f412d800a05345a785cd008604b45a386cf16a215cc2b7813516ce053c59b81d51696137c995841f2219053e5a880050062096a09ac0430ba604b45a38b51000a05345a785cd0d9e15cc2b781d51696137c9958135221a11842d186150b82097c2fb8506829b010c0968b470d9e2d442b8856d029a2d9c0a78473265a2d2c38b87410e862bbc59a8b63030a22ea0a7cb51000a00c42b7856d16ca07642aa88f526f505360028b510ade15b42e4814d16ca07640c78850829b00142e48b5108e607545a5412d96a2001409688d9103222e447988a3080a2d3c2b7856d15de2d2c2398ab916c902163d181d324f9001603d8b5116ee000c002808516ca076402185df0ae615bc2b8856d081a053457e8b0f161a117c0dc8aa2829b15cc2b88af9037e2c02042c5730ada021460c846d0086177c58c841f094e2c8436785a2810b15bc2b8855911ba06fc61b4005839e053459a814f16ca10ec5ba800511e222a404281a8829f010c236855f0ace10b41bc85630ae615bc2b8856d184e2c8462a414d8006010c285814d16ca060c5ba814f168e159c1bc4183808615cc2b785710ada10c4503855f0ace309c62a83790a0105360e7814d16ea10f45b3818311e200120c1c8a9162e10c459b414d8a16152433f80030ada01a40c182fd155501ee9058043808607345a8807b08f62dda03dc043039a2d440a68b4f168201ec5ba802d0b960a1487d407b839a2d440218b41029a2d3c03d800321be0a1644e90c708aa11d45a5407b839a2d44046800680872d040a68b4f0b9607345a88b6500862ddc2f28553168e23c447a90c71146115487d90df169600b400180ab16ea001c098807a808707345a88b65029a2d3c5a0847100862d2a0e6cb41029a2d3c0e68b650efa0a749c68b76839b2d040a68b4f039a2cd42b9828516ee11b42168b4b08722cdc7068b6708ba22da142c285168e02d42b785710ada0ffc14f8541186e23740df8c40839b172c0e68b77006243ec15b88a316ce23a42b8856d0a2a1c841458b62839b0a145a385730ae215b42368b4b0c76383445d90c711d224740e68b1f0532000c28a85170e42060c5b1828916e90a6609886f6850b0a145bb8299169617942368b64853315cc70688bb10321322142c0310975096e14c911e829b2d0412d814d16ee173c5a881d5169611cc1428b64829b096c0a68439085a2d445b38b37162e22b445c846f15de2d2a0a6c25b168215bc2b8856d16a22cd42378479081a2d2c5b28aef1176206447488f50992145c15a8555168e05dc0a68002856f15c42b6871d0a2a239c43442b58ade15b455c4185830a23a428c42af91460764467429f96a22d2c5bb85cf03a90a162b7856d0c7e228c47a855503b20a1214ec56f0ada21bc31f4299916a2c5a12dcb4104b611dc23e8b5d16962ddc22b90c7113a437c142d31b0005096e00492870ae615bc23b84ab16be1b3423f91ae810b15cc2b884d080ff021403f81dc834f0b0c063413987622aaa063c0c7011a2afc08a40c7834e096c0458643023a0234063813904ce09c40048b6f14ea2db41428b3305ba15d45b8863318e904e61ed8138852f0d541a48a8e850b2ccc1a78a7484d70ea41d38ad084b7069c1ed811d0535069e142808b0eb20a5c5da8359023a2ecc137808d04d62b2c0d383ed0bce2ec43778bb709621b8481741a7823a069c0f387fd0bc2096a14bd2bd04dd0a168e9826f80122d32135cb9d15962ea2134c02105ae359a062cf591eba03147ad421d92420dec0d98b02808b08740224261843a0fc207fc21d01fd097e10e83028277) (q (ReplayFast.packedGroup 6 0x8e0a4814b0492008c02e899309fe436c0fb81f307761f2416b9153271a487c244405d8106008c27f805d0292008c1dd92090b6a28da02ec24903d2067409292090b620172011c339004501760918290804704b40118c05011604b4041810300ce017c0ca80ed0dde01744ce868c80bb0d5c98d90448047008c04780830a1605fa011c1030492023c03380830a16110c0ac8989025a040c4a2805f0106065407681cd00ba142c04786ef0292052c124808b01c6039c02a8bfb144a15ec37d824504ee03740de8b9f015a03ac05783f317ee1ad434188f9029e01e40b2875517fa2f840cb909b0045056612382c682074c6c02f8083032a03b4092808b0d662592041c05f011e04942244067839a099c04789890492022c0338083020628540d691050022056485381d5048a066c61e8bfb17a20db437e8b3083371434601819b17b107565ff8bd51872090c0cdcad925c5040e041808f0a16040c0bfc9890492022c6258bff1482110c2c04103839a0174285808300ce017c047812d0dde049412480e302061dfc3be8cba8207408c759904309963c4a071c08b144a300c12286e108863acc7898bfb0206101a041c08f025a262412480830a1644140ff408380ce004402f819501da1964096812501161acc2524067811607342bd827100da0d5c137405f811e0924221808f02fe06540ea819b01c6019c8ba91bf08561c3402f808281c705240a5806501c6460a0eac17f032a07340449304839b023c092829082ff023c0928a15052205240a5918304624c12071c0eb01c5019e0a4814b01d6019c0ee40ed81da05fa0e1d2a903ca0042012c02504e62eb20dfd1b1046503f60dd80fc831f023c0c740c3873e030a00fc0b5003d024e1b2809280bb022c02e41bb834e0c1a0cdc363033506e60fa824a81ff174c07f41b588660e8a0d4c38b0d820e12042c7a3071606d404241a193f20d344f34191878a04b41e1403f8b9200fa0c7c529028318cc225411182fa002408881411c0505f600482a68283002402182e714da050458d41738c3a08920b5c5210855058e21a829082b717740da82510f4a1b1c0e9415396aa04744f54129a002063a088cb7f044e2e12082c10506d60da41ae81a70012042e5b88b6d075e2ccc0a08a74821304b40634105834e282207ec0091a0629f207dc0090c5903be00489f9137627dc4fa872913cd038659782ef1675031e004831a818b2afc0f340c38366499a00fc13f0a92076400f40bf8406075c0048ad0816702cc37f40bd8082054a059c8a7104e03ca04cc86703d6124201fc58f246a4932013c027007d00ae04c8557005502660be91c4812718cc1994057888a0ff498240538ce6015c3d4879d0f4619b433a847901f6014c00e82130f521e8c3ce80570cda19d407d867300a6007457b847908e6148c6b3808f07fa0a42029c7a30f3a015c336867501f611e42b086730f26022c04680e1088a14ac212841f042a069c02940578ce61e743d487a30c66008402b801d15ee19b403880fd05020784261409182a2169c001407da0020544001404d82a24004168800280230044757807d252100460488011260240da008c04d202e1734008903505023e7c6ae810b204d01360488093002240d4217902105023e7c2f8804d0122409c08586a70bb60c947e582c3001902460599026802302448138099206e181435980108133409c04c80b39e16040c04880b1801227ba04cc60500d2030a049c47d206d02460488f0b00fa44ca048c08d12b101ce0398aad05ca1d62039c0c70505018e1e085a705de02e201fc3ad13dd009e1da8b6c80230024353817280073d740018f5700223b6401384711eb5009e0018f57004e17540088ed9007e11340318f6308fa10f421c8f671d2a06ac7b0842f0afe3d6424780730c6630645928c1f0efa00542298d2d1e963d7c094852f083101ce07786c5094e0edc25480250b46088c1148811057a08fc1cc406380063d5c008847b1db1009e00180631ead00460018f5700c6004474a8003087a3d5a008c0031eae004423780271eca3d9c04880730029024635381030022000c7ab846d1ec6002405a91c50052172c3be899f1e86195c05982a913ee04244fd40118012009c7b28f5b0132044441480031eae10bc0088f58804f000c7ab86050189000e00180270d563d92013c0271ece4c040138f6724423a5476c810305023cec0398d5d0b9e0052013c6a70007009c74a80031ece0ffc146827f03423d92013c0031ece042c013888b01263d92001c00326023b62001c0031d2a040c0588f65016a045405e8f4301223d9c4458092817b02f4162809281230024048867313ed024e1408f3a812318c40b5400381623d9401880b507fe33e49108f670b9a002408280911e862144951819102c648f444e88a71142167c2d486370c7212340058093115220c48778437075602fc3318f591ebe08ec3f4841d09d6056c27684e5000502c6058922103523d9a058ce950206002405841a98352009c74a41a98cb2181404686b30a7d06867ab869f1e7617b40d084151db1068679d85ed1eae1a7c6aa878b122a0b0c16290ef1e86076c19b419b8b6216e413c4063818a3a547ae8f65001210c421d808d1eb23d840318f6708fa11bc76c8f5b0042070a031c6ab0012213403189191eb6234c23684711ec6) (ReplayFast.packedGroup 6 0x22479880271e5e00fc76f80bd1e521afc8c3877f0efa3c5c0908f2c807f006486f889f21720a4c13e8eec804f0a2c00fc17700363a2c78381811dbe3ccc0139349003d009e0c08edf00320ffc98d848a803f0c7c78b401b9d16006c783818124163b7a00dc01900023cac0078f2f0b923a2c016808921f6227c85c8f2f000a184a000c01b1e0e061c745801904fe3bb41468f2f0bda216401f8911000242c41a5826c8037006c1448e8a8037006428583ff00d20b8200cd38d1e3d004e31880f9271a19cc08e80890036004c7f285290a464b7443e808f088a460c00c805708e6117c03f80d7075a02241e48979045e403200cc0f90ce604740448167263603641978a9302560062009d22100364e3433586730ce2022444684450c02019402281b50025006e9c69221089500660048026802718c407c801308f2112c04384448027022407c8631052219ac3398671023a4e34132931b088a004c30085c10032007c0a2870b0036426c0e3401f879208bc09b84cd12f640347818009003d006633586710c620224148938d088a18042e08265002603e4241931b0ce6080c15683c50032117c4c792c6803302249c6863101f2073c00c809f08b619cc08e8204813f3c348149019013e40ea022c4330b8201140b540878a5613f42198089111a19ac3398671023a021c138870b001203dc22d8160810f047430a888d0c02170403281ed2136071c0a284bc8103111413f8289059a02d422280c100122dbc13f8081010e02340748d2f000e166c1e68151090a122c519934902da1902074c009200228cc50440c18ffe008435b40b58a52110204bc0090d490256025894308663ed203bc02901ea32d480f406f86ca1832028c5b1241100a605a806f20da15d405a802904fe3afc037906d0bba03bc01080b500a227c4014827f1d7e01bc83685dd0112405400480951ace09d4138930105ee136478f8fdb02ee025c03b409580a200a413f80b500de41b404490150012131c07689ba80a300a413f80b500de41b4044901520d60024028857501d203fc4fc80952416094406084ff137503fe05a806f20da00a413f8ebf0bba03be08091331e3d03a605a806f20da01442ba802904fe3afc04490150012359c138930101d10146014827f1d7e014405a806f20da022480a802100121a648fb86b701f21fe478f810102a60f741e4904681db4c6c06040eb80121302074cf1f02020d42028c0b500de41b40968089202a4c6c7bc831306423fdc028906e816b0a04014405394da0b9c4dd4029805201bc8368089059900a6004863105160a342eb80b5244600a478f82b320da19dc096805315a241a40ec931b1ef102d675f85d71f6200847ed82d5058a44cc0048f1f238a044a014c06f051a3afc2eb828124463c7c01492091ef101be32c906b0d6600c2014c13f0202002405a8069022a00a47d880e9202a030403789bb10460084197882d05b2389c5e1906681d3196400491c7051623945b740e7809e0e0a03fc02300fd02b61b580ac81c72dbc701817d13de12dc1738a6d07ee2c6a06fc12d0bce14cc67f40db95da0b52038c02d19e501ae56480a280bf04140568d66801f174c219800f00be16f421c80830e822afc24586ef00d603fa02fc13500e1003e00787410dde1ff4010822c801f003c02f80da81bb02ac46840db8c620a04320405f810610e402f8abf0909017e02f874107f24e2202fcd15087210cc041848b00be1202066c7bd0ab9017e0e081d0801f003c8f2843301161d042e986f1244a14ac36788110416086402f40c19d7e06047bc407582a2066403a40b181621cc42638a3302be033406e80c116020e5c51688fd10fe12dc3f983db0eb20dac06f8ae50696372c95f806901c50306263873114660f6c3ac80c10162033406e81510286036a071c2671541037e46182e700a9036e0af836b000612dc1ed875905ce015457d88c302ba037c2878a2d11fa23ec41e884703160e4c0048101021e077c0d980db077a2dca06fc34b17a103760a883db0eb22c140a1836b00060d2c5ea88c306cd036e5e3814306960dac00140cd8c660dac06640d980464592021c04313f1030606f8493018103563b1876108d21532065c7f705962922057c1510782000a056c009020a2dbc568835d1c0603bc25b8110803b0074044d38d02190076910938d015a44642ba80cb0896020c31881a301aa0074044848318e202ba044c575271a112c31880d52232022405740d58bba03a2068cc730251032e05685dd223204b4336867315ce1ff43ca91d50042071418640af81b6026400483ae8037019440386b72386465c00d84da815b05041c1840d041100ae401802a81134464239810d00a602240fb914e811315a40a892cf25ba094c1e3838b136204c406583fb220d020e01086310c66282c3cc822c80f301042628023153d00ce3e3892e802b0a3400a8033009300243538b6e806741fc018c6a102bd005600a938d20e900561469081002a422404680071e7200c44c6878504fe3efa00ac01504fe3efc03c843b087e41d484490810066012203cc27f1f7e0054843938d20ea00cc144828d208a00fc84440678a421d3a02fc17101b2034428f405d80460552015ca5f0ea1008e011802b00ba0494359405d80460da40458d670046064c0a4814b0492264c0bc808901a9)))) (q (q (ReplayFast.packedGroup 6 0x3c28591d50f8e4b3c30280010016059c1a0808b025e010402e400b87da01bc1c9804b0012024c39690450a7224fc3538ad11202161c1dd8a2d028e1ddc00682070015024e0048094811b142c04384c700e24b3c1f680090c622dbc04683bb09ea2b44049806b00de012429c809580ce0d341738b1a81270494010808f05020842046c08700e24b3c0468023078d02368a9808707da012c0478281065e1be40548238811747543e3835f050e205a043c087011e0bfa043c6310536008414082d8804f08ec11b802680c3004c03040738026022402583ed007901c63fe91028097004c0048b6f003a142c044803d009600d45b6807105ce09145b8805511862ccc1fb807314b2098c5b9401d8026007401e408580e2004c24c402f8b4e0c8c09b4001800200ba021c0010085020e00080e280f700040564077800202ba038c001016101be0008e0280db000407d406b800205f2034c0010221019e00081a080c70004085405f8002031a02cc00100c5015e000823c80a70004127404d800201b2025c001075d0126000822a808f00042994045800207ea01fc001078100f60008a08807300044224035800227ba014c00113f5009e00089f4801b00044f3400b93d20006005800d23f600a4000802701160834175808d0e1218cc049816f0dd200d4051806b271a011a01ac709011a01bc89989a080530834013808b0059000601480010116047424d857502a204dc84b80b8805308341174027a71a15d4000811d006a0034140820d007200a408e81a702ea00040048b6f0d4e06ec3198027012e173c2899045001e004201ac001023a00d2014d1c5001217cc1f6808b019e0132012d1330b66003407c803d004a2e8c5044025804a1dd407c8009000e09f40068abf0c820da41b5835d01a20eec22c40258042001c13e91330b6603e4006802505aa1904115836906d604b48d8805e800f488c98080f9000e002463a8b6e804b03e401e800d17460424178401ba08a00c48214007804a003401e801b025a034c05282f1226616d49119301000e03e455f8269002a037c19083151ea200c47a9401b804a09fc89985b3260203e401e8abf001a00a400d80151746036c017c22b0dc205f200dc02500520084004827f01f200f400686411ace041c00d9273175900a613f938d24462afc3a781630101009689985b12446003401e800701f22afc01282b1001200a40648537005e359c07e82710696038426c402f801228cc260827102fa0d6414a4029804200245b783c901a6299434e827b022e0d7c0be835900a5009607c815f001a04b401e80d3014a0bc406e938d24464c0400380f909021e8400482691a5e2cb4171400d823a022c04680010aea012c01f8115157e03142f3800d09364e341588035151a053423a8056801b012c096808b02a2023408a804b018a179c09683c3056244cc9c6849b01ca0b043e1802f04b200f455f803f008a003400d80a90b2e0094014813c808b04b404682c10392069c099403f8096078c0468115018a00f40259133056206442d9827104ee1d9c27380588073012480d4035801242945b7402d852e1d641a58bc880530234045806701e1009e04680f51d6235747d040018002002e04680c5022900060008575006a4e34014803f01ea0a0401c8187012a39cc34281af001e41e2000c575006a4e34014803f004e03d401c8181005a34bc90582011ce6240c00588a7106201140e780cf01760002022c0450aea009c01f8039006a0604697804b041a02340459341022a0b0444d81a70caa0e52025c08d022a023406780e5204a0f22022c49b007e022c0968035004e00e40c085751a6100d604681bb022a08340728034807f023408a803f0b8644ca01fc08d1d5a009c022803f01ca01ec10681bb013210cc21c8076808b02347568027023a03d4022902b050204647ce81a704ae09640258633037605d404b8513002239cc21c8028808b009c302803f8aea31d201cc08d0aea009c24d88bc804f04740af401f9136057a00dc33104c9006631880048003006c000800580261aca000c0010042007c00c83ff0036112c08a8f2f00623cc4044800502fa02dc905815b010a02fa002c01b003e3cbc0188f3101120a447838001004200641ff844b088a04540048271000a231407b80b70a4602140dc81a8800b006c00f8f2f00623cc4044829104e200641ff84450c02177422580050a46475496780a10f3e026a002c01b1e5e00c479880891e0e03ac000c01f00320ffc00d844b088a04540048001031e148406089bb16de03f4173800506d629b42ee829104ea0bdc050401f80363cbc1448f070002023c00f84351e561c9400480e714fd007e04782890072002400c801b00020ffc0408a7f1df602da00dc28b050200641468e8b005a0004776804b19523c1c146801900363cac0078f330b9e240c745401b851a3a2c00c801b1e660a04776808301e601c4798401b851a3a2c00c80b305023bb2000c01f0036000200fc01905120a2c13e8e8b1e5e0f54776401b86b23c1a000c01b05120004795801f001e3cbc00d80191e0e09fc77685ed229a244485884351e4e0d2c443401f80360004795843f00360a2479780191e66006c0008f2b1e0e09fc7768625062a246477e88a521be3b7c09786c280370064745802d00023cac00d8f33003e) (ReplayFast.packedGroup 5 0x34ba01ec7fb037d00c6003914e80330064041401580320052017c01916dd00b600c80628053006402940278032160a012c0190079007e00c8678803700640008b6f020a00f40378a3306ba010c25b806880270064000807b0079003600c815e801704b4002800d01120dac1b282bb05961384093813b05be0dbc9278a0104fa0c5c005925b0535003600287f70196035429e804a80174dcc0228185039500160968085000a09ac57883b31191001600687a700161fdc0098037010a074c00e809d03f2046c373812d003e0014187809100ee0bbc00d40058e0e007c008871702a200148b0895b02ee3fa4804805b200a2224869815f2126401a00fc02d271a084a006c00b0fee004c0e9801d0019004e04286e70dd22e5c5c8829a80171d9c042812d023e02140968791001604dc009815080170214096801f0016221444887670f22004c09c802f007e1d6c174835514e9007e3b387910f1e0214096801e80171d943b387910f1e0214096800b0052007e2c9802f06c247842c9815100b204da005c7650ece1e443aa812d004a05440178361026e00fc013821d0626007c80384b70016057a00fc12d0ece1e44012802f06c21e343e8828b0eda007a017c151005d009e54a814315d100963b287670eaa04b4013832317c22ff4012892106322f22014cbff18822fac1bf8b0524d224845ea82fb22fe05440c28aaa804f0f6c0094025818649a4581401b8eda057a009c6e9171a1f44005836f02e60a6c13a887c801b060c3d8400b80260ae2002c12f051d00060008089238e00041b4803c80030ce4002800100e200f2000c001259e00f2000c00b0002142c012400b87da12d2000c0090002002c025800d170601b45c088c30dc22ce41a686ef00350036006802580020084047830f08c6010401182d707920f1c1508464801b0094006804b072600040058009011e4d5c43e8c73003609c40038067048a088401881b6804b00245b780010052017c5c48a2d118623f459f893b069a31cc0d8400d8a9200242a88ad1004a01fa000c04d07da002496e8b6f00de01c49678393098e0034285808f00a22b44013804904ba23ec498855100d60004182915100621a9c066405180160a4402683ed0096131c96e806b00122dbc038805100460d7c11a817b0002024c00d405184a6013614d800580160012006c00b0042003412a82530492012c14d8057009a05a4047800b03560f24905822f03e10036005808f08c644dc0d58291064e0144091400b959a021c8ea87c500e24b3c010808d0016036c16b8287044608a419780d900820f1c2628390801718c40438071009200245b784c700d6)) (q (ReplayFast.packedGroup 4 0x86c0c682e70042006401b801b0e0611a41f0802a8007004c00480250016142c0038023003a000c00f84c1002e2b44018845a802f002429c88bf14fd000e012800914f62ce41a5800302862b44514914f0776005a011c2e70019007e0428024801f158c0074015804a2e045c1801510d62b4200ec8c300a9006e151805480330b5c02a40138012006c009401582860d6400880030017005400c801d024a002a00ec009033e006c0a8401984fa4e340038281088a0a040258079241600ec0038041001210b403286010916121400c802303ee07bc84e82610946009a00cc42d02a2055427884a300e9005600485250a4e00548f58024802b0014007c6ef01a1002e0038290800b2c9428e938d0ac2018424584810156002c8dc821b042e2c942b291b10ff600f40238039000a003c3c89333002a1694014824c8017002c961856123621fec2b28151003204dc03981890f66484c1168d2f003d006696185650012400200ad22502ae1bba003c04f000e0074144828d002a070c004802f0d4e184200ac00705120a343a7800916e1001e21f8289001200bc9108c7504fe023c003801505d60fb41f280a707ce08640198018802b10fc21d84350101001e21f8289001200bc9108c75009e10fc21d9221001200bc0478289000e122c00a93490642) (q (ReplayFast.packedGroup 2 0x9449a80010006007c004800e80070014000c009006a0004004801f103a00940048007001a0094004801f0006002c25b82e7003a0694260812d00f9002e004801514f5000e01280090006001e1ae836b0059000e00480250006001c011801d098220740084007804a003400187751466200c52792bb078e) (ReplayFast.packedGroup 0 0x401291ed0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34491 : (runProg 6 (evenMask 217) (s34491,get4 s34491 0) p34491).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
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
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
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
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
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
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [18, 29] [30] 0 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6449 := (m.poolC false [27, 29] [30] 0 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h42 h82 h84 h86 h88 h90 h100 h102 h104 h106
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s34491 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3296 127),Z7630,(R u1 Z3 1)⟩,⟨Z721,Z4802,Z721,Z721⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z5735 u42 42) u106 106),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2636 113),(R Z6576 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z3578,(R Z7832 u104 104),(R u100 (R u84 Z177 84) 100)⟩,⟨(R u84 (R u82 Z1000 82) 84),(R Z4951 u86 86),(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨(R (R u102 Z1971 102) u104 104),Z5970,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u63 Z2821 63),Z6715,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u24 Z365 24),Z3762,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1273,(R (R Z5172 u42 42) u106 106),Z1273,Z1273⟩,⟨Z2236,Z6132,Z2236,Z2236⟩,⟨(R u63 Z3037 63),Z6970,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z579,(R Z4256 u86 86),Z579,Z579⟩,⟨Z1480,(R Z5413 u86 86),Z1480,Z1480⟩,⟨Z2466,Z6432,Z2466,Z2466⟩,⟨Z3196,Z7151,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3352,Z7655,(R u65 Z30 65)⟩,⟨(R u79 Z747 79),Z4845,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1797 100),Z5823,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2684,Z6616,Z2684,Z2684⟩⟩,⟨⟨(R u1 Z212 1),Z3635,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1063,(R (R Z5029 u42 42) u106 106),Z1063,Z1063⟩,⟨Z2015,Z6012,Z2015,Z2015⟩,⟨(R u24 Z2872 24),Z6781,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u1 Z414 1),Z3813,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1304 26),(R Z5319 u86 86),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u100 Z2276 100),Z6236,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3087,Z6998,Z3087,Z3087⟩⟩,⟨⟨Z610,Z4460,Z610,Z610⟩,⟨(R u26 Z1507 26),Z5460,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2515 49),(R Z6468 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3219,Z7341,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3439,Z7685,(R u82 (R u65 Z69 65) 82)⟩,⟨(R u15 Z765 15),(R (R Z4885 u42 42) u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R u100 Z1865 100) u104 104),(R (R Z5843 u42 42) u106 106),(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u49 Z2713 49),(R Z6644 u104 104),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R Z272 u38 38),Z3682,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1101 u18 18),Z5053,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2083,Z6054,Z2083,Z2083⟩,⟨(R u49 Z2921 49),Z6846,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u26 Z462 26),Z3864,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1390,(R Z5352 u86 86),Z1390,Z1390⟩,⟨Z2326,Z6284,Z2326,Z2326⟩,⟨Z3111,Z7067,Z3111,Z3111⟩⟩,⟨⟨(R u79 Z647 79),Z4740,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1542,Z5505,Z1542,Z1542⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6508 u104 104),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u63 Z3242 63),Z7412,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3517,Z7730,(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4910,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1900 102),Z5864,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2776 u38 38),Z6687,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u79 Z328 79),Z3722,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u24 Z1186 24),Z5098,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2135,Z6090,Z2135,Z2135⟩,⟨(R u26 Z2978 26),Z6898,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u15 Z531 15),Z3976,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1427,(R Z5393 u86 86),Z1427,Z1427⟩,⟨(R u102 Z2388 102),(R Z6324 u104 104),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3151 127),Z7113,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z694,Z4766,Z694,Z694⟩,⟨Z1644,(R (R Z5656 u42 42) u106 106),Z1644,Z1644⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6552,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R u127 Z3263 127),(R Z7472 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u127 Z3300 127),Z7637,(R u1 Z7 1)⟩,⟨(R u15 Z727 15),Z4809,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5740,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2658,Z6590,Z2658,Z2658⟩⟩,⟨⟨(R u84 Z184 84),Z3593,Z7852,(R u84 Z184 84)⟩,⟨(R u84 (R u82 Z1010 82) 84),Z4963,(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨(R u102 Z1975 102),Z5984,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z2840 127),Z6721,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z371,Z3767,Z371,Z371⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z5176 u42 42) u106 106),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2241,(R Z6144 u104 104),Z2241,Z2241⟩,⟨(R u127 Z3051 127),Z6976,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z586,(R (R (R Z4285 u42 42) u86 86) u106 106),Z586,Z586⟩,⟨Z1494,(R Z5417 u86 86),Z1494,Z1494⟩,⟨Z2477,Z6444,Z2477,Z2477⟩,⟨Z3201,(R Z7156 u104 104),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3372,(R Z7669 u104 104),(R u1 Z36 1)⟩,⟨(R u79 Z751 79),Z4855,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1808,Z5829,Z1808,Z1808⟩,⟨(R u84 Z2688 84),Z6623,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R u65 Z226 65),Z3642,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z5037 u42 42) u106 106),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R Z2025 u104 104),Z6022,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u24 Z2877 24),Z6806,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u1 Z426 1),Z3828,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 (R Z1314 u18 18) 26),(R Z5325 u86 86),(R u26 (R Z1314 u18 18) 26),(R u26 (R Z1314 u18 18) 26)⟩,⟨(R u100 Z2288 100),Z6248,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3093,(R Z7016 u104 104),Z3093,Z3093⟩⟩,⟨⟨Z614,Z4640,Z614,Z614⟩,⟨(R u26 Z1512 26),(R (R Z5481 u42 42) u106 106),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2520 49),Z6480,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3223,Z7348,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3454,Z7694,(R u1 Z90 1)⟩,⟨(R u79 Z785 79),Z4891,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R u100 Z1869 100) u104 104),(R (R Z5847 u42 42) u106 106),(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R u113 Z2731 113),(R Z6651 u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3688,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1141,(R Z5075 u86 86),Z1141,Z1141⟩,⟨(R Z2104 u42 42),Z6063,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u49 Z2932 49),(R Z6867 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z486,Z3873,Z486,Z486⟩,⟨(R u26 Z1395 26),(R Z5362 u86 86),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2348,Z6291,Z2348,Z2348⟩,⟨Z3118,Z7081,Z3118,Z3118⟩⟩,⟨⟨(R u79 Z658 79),Z4747,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1552 u86 86) u90 90),(R (R Z5601 u42 42) u106 106),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2544 49),Z6522,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3250 127),Z7428,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z141,Z3545,(R Z7750 u104 104),Z141⟩,⟨(R Z939 u20 20),Z4918,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1911,Z5872,Z1911,Z1911⟩,⟨Z2781,Z6696,Z2781,Z2781⟩⟩,⟨⟨(R u79 Z340 79),Z3729,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u24 Z1196 24),(R (R Z5131 u42 42) u106 106),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2193,Z6096,Z2193,Z2193⟩,⟨Z3002,Z6920,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z545 79),Z4000,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u84 Z1437 84),(R (R (R Z5397 u42 42) u86 86) u106 106),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2397 u106 106),Z6338,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3162 127),Z7117,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z703,(R Z4787 u86 86),Z703,Z703⟩,⟨Z1655,(R (R Z5688 u42 42) u106 106),Z1655,Z1655⟩,⟨(R u49 Z2596 49),Z6559,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3267 63),Z7567,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3319,Z7641,(R u1 Z18 1)⟩,⟨(R u15 Z734 15),Z4827,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1782,Z5751,Z1782,Z1782⟩,⟨(R (R Z2671 u20 20) u36 36),Z6596,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨Z194,Z3614,Z194,Z194⟩,⟨(R (R u84 Z1021 84) u88 88),Z4988,(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨Z1980,Z5994,Z1980,Z1980⟩,⟨(R u127 Z2849 127),Z6729,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z400 u88 88),Z3793,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1289 26),Z5187,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2252,Z6160,Z2252,Z2252⟩,⟨(R u127 Z3062 127),Z6980,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z591,(R Z4297 u86 86),Z591,Z591⟩,⟨Z1499,Z5439,Z1499,Z1499⟩,⟨(R Z2502 u104 104),Z6451,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3210,Z7170,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3380,Z7673,(R u1 Z42 1)⟩,⟨(R u79 Z757 79),(R (R Z4876 u42 42) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1848 100),Z5834,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u100 (R u84 Z2692 84) 100),(R Z6631 u104 104),(R u100 (R u84 Z2692 84) 100),(R u100 (R u84 Z2692 84) 100)⟩⟩,⟨⟨(R u65 Z237 65),Z3649,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1079 24),(R (R Z5041 u42 42) u106 106),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2038,Z6028,Z2038,Z2038⟩,⟨(R Z2907 u88 88),Z6827,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u65 Z441 65),Z3847,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1366,(R Z5344 u86 86),Z1366,Z1366⟩,⟨Z2301,Z6256,Z2301,Z2301⟩,⟨Z3097,(R Z7020 u104 104),Z3097,Z3097⟩⟩,⟨⟨Z618,(R (R Z4660 u42 42) u106 106),Z618,Z618⟩,⟨Z1516,(R (R Z5490 u42 42) u106 106),Z1516,Z1516⟩,⟨(R u113 Z2525 113),Z6488,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3227,(R Z7355 u104 104),Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3462,Z7710,(R u1 Z103 1)⟩,⟨(R u79 Z789 79),Z4895,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1886,(R (R Z5851 u42 42) u106 106),Z1886,Z1886⟩,⟨(R u113 Z2739 113),Z6667,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3692,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1174,(R (R (R Z5081 u42 42) u86 86) u106 106),Z1174,Z1174⟩,⟨Z2109,Z6070,Z2109,Z2109⟩,⟨(R u113 Z2947 113),Z6882,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z3878,(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1401,(R Z5368 u86 86),Z1401,Z1401⟩,⟨Z2364,Z6310,Z2364,Z2364⟩,⟨Z3122,Z7104,Z3122,Z3122⟩⟩,⟨⟨Z680,(R Z4752 u86 86),Z680,Z680⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5632 u42 42) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2568 113),Z6534,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3254 127),Z7434,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3551,Z7766,(R Z163 u36 36)⟩,⟨(R u84 Z948 84),(R Z4941 u86 86),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u102 Z1957 102),Z5918,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u102 Z2791 102),Z6704,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u79 Z346 79),Z3742,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u24 (R Z1203 u20 20) 24),(R (R Z5141 u42 42) u106 106),(R u24 (R Z1203 u20 20) 24),(R u24 (R Z1203 u20 20) 24)⟩,⟨Z2211,Z6106,Z2211,Z2211⟩,⟨(R (R Z3015 u90 90) u106 106),Z6931,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z556 79),Z4039,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1443 u90 90),(R (R (R Z5401 u42 42) u86 86) u106 106),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6347,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3166 127),(R Z7121 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z711,(R Z4793 u86 86),Z711,Z711⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5702,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2610 49),Z6564,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3271 63),(R Z7581 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3324,Z7648,(R u65 Z23 65)⟩,⟨(R u79 Z743 79),Z4835,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1787 u36 36),(R (R Z5819 u42 42) u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u84 Z2680 84),(R Z6603 u104 104),(R u84 Z2680 84),(R u84 Z2680 84)⟩⟩,⟨⟨(R u1 Z201 1),Z3619,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1044,Z5008,Z1044,Z1044⟩,⟨Z1998,(R Z6002 u104 104),Z1998,Z1998⟩,⟨Z2859,(R Z6741 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3799,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u26 Z1295 26),Z5191,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R Z2265 u42 42),Z6164,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨Z3073,Z6989,Z3073,Z3073⟩⟩,⟨⟨Z604,(R Z4308 u86 86),Z604,Z604⟩,⟨Z1503,Z5450,Z1503,Z1503⟩,⟨(R u49 Z2509 49),Z6458,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3214,Z7305,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3432,Z7681,(R u82 (R u65 Z64 65) 82)⟩,⟨(R u15 Z761 15),Z4881,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1858 100),(R (R Z5839 u42 42) u106 106),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u49 Z2705 49),(R Z6639 u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z268,Z3665,Z268,Z268⟩,⟨(R u24 Z1090 24),Z5048,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6040,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R (R Z2911 u88 88) u104 104),Z6836,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z450 65),Z3859,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1375,(R Z5348 u86 86),Z1375,Z1375⟩,⟨Z2313,Z6272,Z2313,Z2313⟩,⟨Z3107,Z7036,Z3107,Z3107⟩⟩,⟨⟨(R u15 Z634 15),Z4733,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1520,Z5496,Z1520,Z1520⟩,⟨(R u113 Z2530 113),Z6496,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3233 63),(R Z7382 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3498,(R Z7717 u104 104),(R u65 Z117 65)⟩,⟨(R u79 Z793 79),Z4901,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1894 u38 38),Z5855,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2753,Z6676,Z2753,Z2753⟩⟩,⟨⟨(R u15 Z309 15),Z3701,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1180 u88 88),(R Z5086 u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2130 u106 106),(R Z6076 u104 104),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2961,Z6889,Z2961,Z2961⟩⟩,⟨⟨Z512,Z3883,Z512,Z512⟩,⟨(R u26 Z1410 26),(R Z5372 u86 86),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u102 Z2376 102),Z6318,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3128 63),Z7109,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z689,Z4760,Z689,Z689⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5636 u42 42) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2572 113),Z6540,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3258 127),Z7443,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3569,(R Z7825 u104 104),(R (R Z167 u20 20) u36 36)⟩,⟨(R u84 Z952 84),(R Z4947 u86 86),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u102 Z1967 102),Z5956,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2806,Z6710,Z2806,Z2806⟩⟩,⟨⟨(R u24 Z356 24),Z3758,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 (R Z1208 u20 20) 24),(R (R Z5165 u42 42) u106 106),(R u24 (R Z1208 u20 20) 24),(R u24 (R Z1208 u20 20) 24)⟩,⟨Z2218,Z6121,Z2218,Z2218⟩,⟨(R u63 Z3023 63),Z6943,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z567,Z4044,Z567,Z567⟩,⟨Z1468,(R Z5408 u86 86),Z1468,Z1468⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6408,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3188,(R Z7130 u104 104),Z3188,Z3188⟩⟩,⟨⟨Z717,(R Z4797 u86 86),Z717,Z717⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5729,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2632 113),Z6570,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3292 127),Z7594,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3297 127),Z7633,(R u1 Z4 1)⟩,⟨Z722,(R (R Z4806 u42 42) u106 106),Z722,Z722⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z5736 u42 42) u106 106),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z2645,Z6580,Z2645,Z2645⟩⟩,⟨⟨(R u84 Z179 84),Z3579,Z7846,(R u84 Z179 84)⟩,⟨(R u84 Z1004 84),Z4953,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R u102 Z1972 102) u104 104),Z5972,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u63 Z2826 63),Z6716,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z366,Z3763,Z366,Z366⟩,⟨Z1274,(R (R Z5173 u42 42) u106 106),Z1274,Z1274⟩,⟨Z2237,Z6136,Z2237,Z2237⟩,⟨(R u127 Z3045 127),Z6971,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z580,(R Z4264 u86 86),Z580,Z580⟩,⟨Z1481,(R Z5414 u86 86),Z1481,Z1481⟩,⟨Z2468,Z6436,Z2468,Z2468⟩,⟨Z3197,(R Z7153 u104 104),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3353,Z7659,(R u65 Z32 65)⟩,⟨(R u79 Z748 79),Z4846,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1798 100),Z5824,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u100 Z2685 100),Z6618,(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨(R u1 Z213 1),Z3637,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1064,Z5033,Z1064,Z1064⟩,⟨Z2016,Z6016,Z2016,Z2016⟩,⟨Z2873,Z6782,Z2873,Z2873⟩⟩,⟨⟨(R u1 Z415 1),Z3816,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1307 26),(R (R (R Z5320 u42 42) u86 86) u106 106),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u100 Z2277 100),Z6242,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3088,Z6999,Z3088,Z3088⟩⟩,⟨⟨Z611,Z4544,Z611,Z611⟩,⟨Z1508,Z5461,Z1508,Z1508⟩,⟨(R u49 Z2516 49),Z6472,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3220,Z7343,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3445,Z7686,(R u65 Z70 65)⟩,⟨(R u15 Z766 15),(R (R Z4886 u42 42) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R u100 Z1866 100) u104 104),(R (R Z5844 u42 42) u106 106),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u49 Z2717 49),(R Z6646 u104 104),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R Z273 u38 38),Z3683,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1129,Z5054,Z1129,Z1129⟩,⟨Z2095,Z6056,Z2095,Z2095⟩,⟨(R u49 Z2926 49),(R Z6864 u104 104),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u26 Z471 26),Z3866,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1392,(R (R (R Z5356 u42 42) u86 86) u106 106),Z1392,Z1392⟩,⟨Z2344,Z6286,Z2344,Z2344⟩,⟨Z3112,Z7070,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4744 u42 42) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1547 u86 86) u90 90),Z5506,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2541,Z6512,Z2541,Z2541⟩,⟨(R u63 Z3247 63),Z7423,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3524,Z7731,(R u65 Z129 65)⟩,⟨(R u84 (R u82 Z906 82) 84),(R (R Z4914 u42 42) u106 106),(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨(R u102 Z1901 102),Z5867,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2777 u38 38),Z6688,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u79 Z331 79),Z3724,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u24 Z1190 24),Z5099,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2189,Z6092,Z2189,Z2189⟩,⟨(R u26 Z2980 26),Z6899,(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R u79 Z539 79),(R Z3985 u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u84 Z1428 84),(R Z5394 u86 86),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u102 Z2389 102),Z6328,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3152 127),Z7114,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z695,Z4767,Z695,Z695⟩,⟨Z1645,Z5659,Z1645,Z1645⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6555,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3264,Z7486,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3316,Z7638,(R u1 Z8 1)⟩,⟨(R u15 Z728 15),Z4810,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z5747,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R Z2668 u36 36),Z6592,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u100 Z185 100),Z3595,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u84 (R u82 Z1011 82) 84),Z4964,(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,⟨(R (R u102 Z1976 102) u104 104),Z5988,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u127 Z2841 127),(R Z6724 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u24 Z372 24),Z3769,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z5177 u42 42) u106 106),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2242,Z6148,Z2242,Z2242⟩,⟨(R u127 Z3056 127),Z6977,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z587,(R (R (R Z4287 u42 42) u86 86) u106 106),Z587,Z587⟩,⟨Z1495,Z5432,Z1495,Z1495⟩,⟨Z2478,Z6447,Z2478,Z2478⟩,⟨Z3203,(R Z7157 u104 104),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3373,(R Z7670 u104 104),(R u1 Z37 1)⟩,⟨(R u79 Z753 79),Z4856,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1817,Z5831,Z1817,Z1817⟩,⟨(R u100 (R u84 Z2689 84) 100),Z6624,(R u100 (R u84 Z2689 84) 100),(R u100 (R u84 Z2689 84) 100)⟩⟩,⟨⟨(R u65 Z227 65),Z3644,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z5038 u42 42) u106 106),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R Z2027 u104 104),Z6024,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u24 Z2878 24),Z6818,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u65 Z434 65),Z3830,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,(R Z5326 u86 86),Z1341,Z1341⟩,⟨(R Z2291 u106 106),Z6249,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3094,(R Z7017 u104 104),Z3094,Z3094⟩⟩,⟨⟨Z615,(R (R Z4649 u42 42) u106 106),Z615,Z615⟩,⟨(R u26 Z1513 26),Z5483,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2521 49),Z6482,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3224,Z7350,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3456,Z7695,(R u1 Z91 1)⟩,⟨(R u79 Z786 79),Z4892,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R u100 Z1870 100) u104 104),(R (R Z5848 u42 42) u106 106),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R u113 Z2732 113),Z6656,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z284,Z3689,Z284,Z284⟩,⟨Z1167,(R Z5076 u86 86),Z1167,Z1167⟩,⟨(R Z2105 u42 42),Z6064,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2940 113),(R Z6868 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z496,Z3874,Z496,Z496⟩,⟨(R u26 Z1397 26),(R Z5365 u86 86),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2351,Z6292,Z2351,Z2351⟩,⟨Z3119,Z7095,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z659 79),Z4748,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5605,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2546 49),Z6524,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3251 127),Z7429,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨Z146,Z3546,(R Z7751 u104 104),Z146⟩,⟨(R Z940 u20 20),Z4920,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1923,Z5874,Z1923,Z1923⟩,⟨(R u102 Z2782 102),Z6700,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u79 Z341 79),Z3733,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u24 Z1197 24),Z5134,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2203,Z6098,Z2203,Z2203⟩,⟨(R Z3012 u106 106),Z6921,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z550 79),Z4008,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u84 Z1438 84),(R (R (R Z5398 u42 42) u86 86) u106 106),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2401,Z6340,Z2401,Z2401⟩,⟨(R u127 Z3163 127),Z7118,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z705,(R Z4788 u86 86),Z705,Z705⟩,⟨(R Z1656 u88 88),(R (R Z5689 u42 42) u106 106),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2597 49),Z6560,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3268 63),(R Z7571 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3320,Z7642,(R u65 Z19 65)⟩,⟨(R u15 Z737 15),(R (R Z4831 u42 42) u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1783,Z5752,Z1783,Z1783⟩,⟨(R (R Z2672 u20 20) u36 36),Z6599,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩⟩,⟨⟨(R u1 Z195 1),Z3615,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1023,Z4989,Z1023,Z1023⟩,⟨Z1983,Z5996,Z1983,Z1983⟩,⟨(R u127 Z2850 127),Z6730,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z401 u104 104),Z3794,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u26 Z1291 26),Z5188,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2261,Z6161,Z2261,Z2261⟩,⟨(R u127 Z3063 127),Z6981,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z594,(R Z4299 u86 86),Z594,Z594⟩,⟨Z1500,Z5440,Z1500,Z1500⟩,⟨Z2503,Z6452,Z2503,Z2503⟩,⟨Z3211,Z7171,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3413,Z7676,(R u1 Z44 1)⟩,⟨Z758,Z4878,Z758,Z758⟩,⟨(R u100 Z1852 100),Z5835,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u100 (R u84 Z2693 84) 100),(R Z6632 u104 104),(R u100 (R u84 Z2693 84) 100),(R u100 (R u84 Z2693 84) 100)⟩⟩,⟨⟨(R u65 Z239 65),Z3651,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1080 24),Z5042,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2039,Z6030,Z2039,Z2039⟩,⟨(R (R Z2908 u88 88) u104 104),Z6828,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z446 65),Z3848,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1369,(R (R (R Z5345 u42 42) u86 86) u106 106),Z1369,Z1369⟩,⟨Z2302,Z6260,Z2302,Z2302⟩,⟨Z3099,(R Z7021 u104 104),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4665 u42 42) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u26 Z1517 26),(R (R Z5491 u42 42) u106 106),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2526 113),Z6491,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3228,(R Z7363 u104 104),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3463,(R Z7714 u104 104),(R u1 Z104 1)⟩,⟨(R u79 Z790 79),Z4898,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1891,(R (R Z5852 u42 42) u106 106),Z1891,Z1891⟩,⟨(R u113 Z2743 113),Z6668,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3694,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1176 u88 88),(R Z5082 u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2121,Z6072,Z2121,Z2121⟩,⟨(R u113 Z2953 113),Z6883,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z3879,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1404,(R Z5369 u86 86),Z1404,Z1404⟩,⟨(R (R Z2369 u38 38) u42 42),Z6312,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3123,Z7105,Z3123,Z3123⟩⟩,⟨⟨Z682,Z4753,Z682,Z682⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5633 u42 42) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2569 113),Z6536,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3255 127),(R Z7437 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3563,Z7767,(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z949 84),(R Z4944 u86 86),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u102 Z1958 102),Z5922,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u102 Z2793 102),Z6706,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z349,Z3745,Z349,Z349⟩,⟨(R u24 (R Z1204 u20 20) 24),Z5144,(R u24 (R Z1204 u20 20) 24),(R u24 (R Z1204 u20 20) 24)⟩,⟨Z2212,Z6108,Z2212,Z2212⟩,⟨(R (R Z3016 u90 90) u106 106),Z6934,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z557 79),Z4040,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1447,(R (R (R Z5402 u42 42) u86 86) u106 106),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6348,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3175,Z7125,Z3175,Z3175⟩⟩,⟨⟨Z714,(R Z4794 u86 86),Z714,Z714⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5704,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2621 113),Z6566,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3272 63),Z7586,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3325,Z7650,(R u65 Z24 65)⟩,⟨(R u79 Z744 79),Z4836,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1788 u36 36),(R (R Z5820 u42 42) u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2681 100),(R Z6604 u104 104),(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u1 Z206 1),Z3620,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1045,Z5009,Z1045,Z1045⟩,⟨Z2001,(R Z6003 u104 104),Z2001,Z2001⟩,⟨Z2860,Z6746,Z2860,Z2860⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3800,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u26 Z1298 26),(R Z5314 u86 86),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R (R Z2266 u36 36) u42 42),Z6166,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3082,Z6990,Z3082,Z3082⟩⟩,⟨⟨Z605,(R Z4312 u86 86),Z605,Z605⟩,⟨Z1504,Z5451,Z1504,Z1504⟩,⟨(R u49 Z2510 49),Z6460,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3215,Z7332,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3433,Z7682,(R u65 Z66 65)⟩,⟨(R u15 Z762 15),Z4882,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u100 Z1859 100),(R (R Z5840 u42 42) u106 106),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u49 Z2706 49),(R Z6640 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3666,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u24 Z1091 24),Z5049,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6042,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2912,Z6837,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z452 65),Z3860,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1381,(R Z5349 u86 86),Z1381,Z1381⟩,⟨Z2314,Z6276,Z2314,Z2314⟩,⟨Z3108,Z7056,Z3108,Z3108⟩⟩,⟨⟨Z643,(R Z4735 u86 86),Z643,Z643⟩,⟨Z1529,Z5500,Z1529,Z1529⟩,⟨(R u113 Z2531 113),Z6500,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3235 63),Z7395,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3500,Z7724,(R u65 Z118 65)⟩,⟨(R u79 Z794 79),Z4902,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1896 u38 38),Z5857,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2768,Z6680,Z2768,Z2768⟩⟩,⟨⟨(R u15 Z315 15),Z3703,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1181,(R Z5087 u86 86),Z1181,Z1181⟩,⟨(R Z2131 u106 106),Z6080,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2965,Z6890,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z518 15),Z3884,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1413,(R (R (R Z5390 u42 42) u86 86) u106 106),Z1413,Z1413⟩,⟨Z2377,Z6320,Z2377,Z2377⟩,⟨(R u63 Z3138 63),Z7110,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z690,(R (R Z4761 u42 42) u106 106),Z690,Z690⟩,⟨Z1606,Z5643,Z1606,Z1606⟩,⟨(R u113 Z2573 113),(R Z6543 u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3259 127),(R Z7446 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3572,(R Z7826 u104 104),(R u84 Z173 84)⟩,⟨(R Z969 u81 81),(R Z4948 u86 86),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u102 Z1968 102),Z5960,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z2814 63),Z6711,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u24 Z359 24),Z3759,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1235,Z5166,Z1235,Z1235⟩,⟨Z2223,Z6124,Z2223,Z2223⟩,⟨(R u63 Z3024 63),Z6944,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z569,(R Z4060 u86 86),Z569,Z569⟩,⟨Z1470,(R Z5410 u86 86),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6410,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3191,Z7135,Z3191,Z3191⟩⟩,⟨⟨Z718,(R Z4798 u86 86),Z718,Z718⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5732 u42 42) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2633 113),Z6572,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3293 127),Z7596,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3298 127),Z7634,(R u1 Z5 1)⟩,⟨Z723,Z4807,Z723,Z723⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5737 u42 42) u106 106),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2647,Z6584,Z2647,Z2647⟩⟩,⟨⟨(R u84 Z181 84),Z3589,Z7847,(R u84 Z181 84)⟩,⟨(R u84 Z1005 84),Z4955,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R (R u102 Z1973 102) u104 104),Z5980,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u127 Z2834 127),Z6719,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u24 Z369 24),Z3764,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1280,(R (R Z5174 u42 42) u106 106),Z1280,Z1280⟩,⟨Z2238,Z6140,Z2238,Z2238⟩,⟨(R u127 Z3049 127),Z6972,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z581,(R Z4272 u86 86),Z581,Z581⟩,⟨Z1482,(R Z5415 u86 86),Z1482,Z1482⟩,⟨Z2469,Z6438,Z2469,Z2469⟩,⟨Z3199,(R Z7154 u104 104),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3357,Z7662,(R (R u65 Z34 65) u81 81)⟩,⟨(R u79 Z749 79),(R (R Z4852 u42 42) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1799 100),Z5825,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u84 Z2686 84),Z6620,(R u84 Z2686 84),(R u84 Z2686 84)⟩⟩,⟨⟨(R u65 Z221 65),Z3639,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1070 u81 81) u86 86),Z5035,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2022,Z6018,Z2022,Z2022⟩,⟨(R u24 Z2874 24),Z6791,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u1 Z421 1),Z3817,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u26 (R Z1309 u18 18) 26),(R Z5323 u86 86),(R u26 (R Z1309 u18 18) 26),(R u26 (R Z1309 u18 18) 26)⟩,⟨(R u100 Z2285 100),Z6244,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3091,Z7000,Z3091,Z3091⟩⟩,⟨⟨Z612,(R (R Z4621 u42 42) u106 106),Z612,Z612⟩,⟨Z1510,Z5462,Z1510,Z1510⟩,⟨(R u49 Z2517 49),Z6474,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3221,Z7344,Z3221,Z3221⟩⟩⟩,⟨⟨⟨Z88,Z3451,Z7687,Z88⟩,⟨(R u15 Z767 15),(R (R Z4887 u42 42) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R Z5845 u42 42) u106 106),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u49 Z2719 49),(R Z6647 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z275,Z3684,Z275,Z275⟩,⟨(R u24 Z1130 24),Z5056,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2096,Z6060,Z2096,Z2096⟩,⟨(R u49 Z2929 49),(R Z6865 u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u26 Z473 26),Z3868,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1393,(R Z5359 u86 86),Z1393,Z1393⟩,⟨Z2345,Z6288,Z2345,Z2345⟩,⟨Z3113,Z7071,Z3113,Z3113⟩⟩,⟨⟨(R u79 Z656 79),Z4745,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1548 u86 86) u90 90),Z5507,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2542 49),Z6516,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3248 127),Z7424,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3525,Z7732,(R u65 Z130 65)⟩,⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),Z4916,(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨(R u102 Z1905 102),Z5869,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2778 u38 38),Z6692,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u79 Z334 79),Z3725,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u24 Z1191 24),(R (R Z5120 u42 42) u106 106),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2191,Z6094,Z2191,Z2191⟩,⟨(R Z2986 u42 42),Z6900,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z543 79),(R Z3987 u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u84 Z1429 84),(R Z5395 u86 86),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2390,Z6332,Z2390,Z2390⟩,⟨(R u127 Z3153 127),Z7115,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z697,(R Z4784 u86 86),Z697,Z697⟩,⟨(R Z1653 u88 88),Z5660,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2594,Z6556,Z2594,Z2594⟩,⟨(R u63 Z3265 63),Z7487,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3317,Z7639,(R u1 Z9 1)⟩,⟨(R u15 Z730 15),Z4811,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5749,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R Z2669 u20 20),Z6594,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z3596,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 (R u82 Z1012 82) 84),Z4980,(R u84 (R u82 Z1012 82) 84),(R u84 (R u82 Z1012 82) 84)⟩,⟨Z1977,Z5990,Z1977,Z1977⟩,⟨(R u127 Z2846 127),Z6727,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z380,Z3773,Z380,Z380⟩,⟨(R (R Z1286 u81 81) u90 90),Z5179,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2248,Z6152,Z2248,Z2248⟩,⟨(R u127 Z3057 127),Z6978,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z588,(R (R (R Z4288 u42 42) u86 86) u106 106),Z588,Z588⟩,⟨Z1496,(R (R Z5436 u42 42) u106 106),Z1496,Z1496⟩,⟨Z2479,Z6448,Z2479,Z2479⟩,⟨Z3208,Z7164,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3375,(R Z7671 u104 104),(R u1 Z39 1)⟩,⟨(R u79 Z754 79),Z4857,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1846 100),Z5832,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u100 Z2690 100),Z6627,(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R u65 Z232 65),Z3645,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1075 u81 81),(R (R Z5039 u42 42) u106 106),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R Z2028 u104 104),Z6026,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2880,(R Z6822 u104 104),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z437 65),Z3831,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1343,(R Z5340 u86 86),Z1343,Z1343⟩,⟨Z2295,Z6250,Z2295,Z2295⟩,⟨Z3095,(R Z7018 u104 104),Z3095,Z3095⟩⟩,⟨⟨Z616,(R (R Z4653 u42 42) u106 106),Z616,Z616⟩,⟨Z1514,Z5485,Z1514,Z1514⟩,⟨(R u49 Z2522 49),Z6484,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3225,Z7351,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3458,Z7696,(R u1 Z92 1)⟩,⟨(R u79 Z787 79),Z4893,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1871,(R (R Z5849 u42 42) u106 106),Z1871,Z1871⟩,⟨(R u113 Z2733 113),Z6660,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3690,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1168,(R Z5077 u86 86),Z1168,Z1168⟩,⟨(R Z2107 u42 42),Z6066,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2943 113),Z6880,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z506 u90 90),Z3875,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u26 Z1398 26),(R (R (R Z5366 u42 42) u86 86) u106 106),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2352,Z6304,Z2352,Z2352⟩,⟨Z3120,Z7096,Z3120,Z3120⟩⟩,⟨⟨(R u79 Z660 79),Z4749,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5606,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2547 49),Z6528,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3252 127),Z7432,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z152,Z3547,(R Z7752 u104 104),Z152⟩,⟨(R Z941 u20 20),(R Z4937 u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u102 Z1955 102),Z5882,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u102 Z2787 102),Z6702,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u79 Z343 79),Z3735,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u24 Z1198 24),Z5135,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2204,Z6099,Z2204,Z2204⟩,⟨(R Z3013 u90 90),(R Z6925 u104 104),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z551 79),Z4020,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1439,(R (R (R Z5399 u42 42) u86 86) u106 106),Z1439,Z1439⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6342,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3164 127),Z7119,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z708,(R Z4791 u86 86),Z708,Z708⟩,⟨(R Z1657 u88 88),(R (R Z5690 u42 42) u106 106),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2598 49),Z6562,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3269 63),Z7573,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3321,(R Z7645 u104 104),(R u65 Z20 65)⟩,⟨(R u15 Z741 15),Z4832,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1785,(R (R Z5817 u42 42) u106 106),Z1785,Z1785⟩,⟨(R (R Z2673 u20 20) u36 36),Z6600,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩⟩,⟨⟨(R u1 Z199 1),Z3616,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1025,(R (R Z4995 u42 42) u106 106),Z1025,Z1025⟩,⟨Z1984,Z5998,Z1984,Z1984⟩,⟨(R u127 Z2852 127),Z6736,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3795,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u26 Z1292 26),Z5189,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R (R Z2263 u36 36) u42 42),Z6162,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3068,Z6982,Z3068,Z3068⟩⟩,⟨⟨Z595,(R Z4300 u86 86),Z595,Z595⟩,⟨(R u26 Z1501 26),Z5441,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R Z2504 u104 104),Z6454,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3212,Z7172,Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3417,Z7679,(R u65 Z62 65)⟩,⟨(R u15 Z759 15),Z4879,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u100 Z1853 100),Z5836,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2700,(R Z6635 u104 104),Z2700,Z2700⟩⟩,⟨⟨Z247,Z3661,Z247,Z247⟩,⟨Z1085,Z5044,Z1085,Z1085⟩,⟨Z2040,Z6032,Z2040,Z2040⟩,⟨(R (R Z2909 u88 88) u104 104),Z6829,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z447 65),Z3854,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1370,(R Z5346 u86 86),Z1370,Z1370⟩,⟨Z2303,Z6264,Z2303,Z2303⟩,⟨Z3100,Z7034,Z3100,Z3100⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4669 u42 42) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u26 Z1518 26),(R (R Z5492 u42 42) u106 106),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2527 113),Z6492,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3229,(R Z7378 u104 104),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3465,(R Z7715 u104 104),(R u65 Z115 65)⟩,⟨(R u79 Z791 79),Z4899,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1892 u38 38),Z5853,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2744 113),Z6671,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3696,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1177 u88 88),(R Z5084 u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2122,(R Z6074 u104 104),Z2122,Z2122⟩,⟨(R u113 Z2956 113),Z6885,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z3880,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u26 Z1406 26),(R Z5370 u86 86),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6314,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3124,Z7107,Z3124,Z3124⟩⟩,⟨⟨Z686,Z4755,Z686,Z686⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5634 u42 42) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2570 113),Z6538,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3256 127),Z7441,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3564,Z7768,(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z950 84),(R (R (R Z4945 u42 42) u86 86) u106 106),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u102 Z1959 102),Z5942,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u102 Z2796 102),Z6707,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z353,Z3746,Z353,Z353⟩,⟨(R u24 (R Z1205 u20 20) 24),Z5145,(R u24 (R Z1205 u20 20) 24),(R u24 (R Z1205 u20 20) 24)⟩,⟨Z2214,Z6112,Z2214,Z2214⟩,⟨(R (R Z3017 u90 90) u106 106),Z6935,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z562,Z4041,Z562,Z562⟩,⟨Z1452,(R Z5404 u86 86),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6402,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3177,Z7126,Z3177,Z3177⟩⟩,⟨⟨Z715,(R Z4795 u86 86),Z715,Z715⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5705,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2622 113),Z6567,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3274 63),Z7587,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3327,Z7651,(R u65 Z25 65)⟩,⟨(R u79 Z745 79),Z4837,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1789 u36 36),(R (R Z5821 u42 42) u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u84 Z2682 84),Z6608,(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R u1 Z207 1),Z3632,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1046,Z5010,Z1046,Z1046⟩,⟨Z2002,(R Z6004 u104 104),Z2002,Z2002⟩,⟨Z2870,Z6747,Z2870,Z2870⟩⟩,⟨⟨Z406,Z3810,Z406,Z406⟩,⟨(R u26 Z1300 26),(R Z5315 u86 86),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u100 Z2273 100),Z6167,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3085,Z6991,Z3085,Z3085⟩⟩,⟨⟨Z606,(R (R Z4341 u42 42) u106 106),Z606,Z606⟩,⟨(R u26 Z1505 26),(R (R Z5457 u42 42) u106 106),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u49 Z2512 49),Z6464,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3217,(R Z7336 u104 104),Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3434,Z7683,(R u82 (R u65 Z67 65) 82)⟩,⟨(R u15 Z763 15),(R (R Z4883 u42 42) u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u100 Z1860 100),(R (R Z5841 u42 42) u106 106),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u49 Z2707 49),(R Z6642 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3670,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u24 Z1092 24),Z5051,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6044,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u49 Z2917 49),Z6838,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z455,Z3861,Z455,Z455⟩,⟨Z1388,(R Z5350 u86 86),Z1388,Z1388⟩,⟨Z2315,Z6280,Z2315,Z2315⟩,⟨Z3109,Z7057,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z645 79),Z4736,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1530,Z5502,Z1530,Z1530⟩,⟨(R u113 Z2534 113),Z6504,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3237 63),Z7396,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3501,Z7725,(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4903,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1897,Z5859,Z1897,Z1897⟩,⟨(R Z2774 u38 38),Z6683,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u15 Z318 15),Z3716,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u24 Z1184 24),Z5091,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R Z2133 u106 106),Z6084,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2966,Z6891,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z519 15),Z3885,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u84 Z1425 84),(R Z5391 u86 86),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u102 Z2382 102),(R Z6322 u104 104),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3140 63),(R Z7111 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z691,Z4764,Z691,Z691⟩,⟨(R u24 Z1617 24),Z5647,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z6544 u104 104),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨(R u127 Z3260 127),Z7451,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3574,(R Z7830 u104 104),(R u100 Z174 100)⟩,⟨(R u84 (R u82 Z998 82) 84),(R Z4949 u86 86),(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨(R u102 Z1969 102),Z5966,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z2815 63),Z6712,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z360,Z3760,Z360,Z360⟩,⟨(R u26 Z1236 26),Z5168,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2224,Z6128,Z2224,Z2224⟩,⟨(R u63 Z3025 63),(R Z6964 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z576,(R (R Z4096 u42 42) u106 106),Z576,Z576⟩,⟨Z1478,(R Z5411 u86 86),Z1478,Z1478⟩,⟨Z2454,Z6412,Z2454,Z2454⟩,⟨Z3194,Z7136,Z3194,Z3194⟩⟩,⟨⟨Z719,Z4800,Z719,Z719⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5733 u42 42) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2634 113),(R Z6574 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3294 127),(R Z7617 u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3299 127),(R Z7636 u104 104),(R u1 Z6 1)⟩,⟨(R u15 Z726 15),Z4808,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5738,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2652,Z6588,Z2652,Z2652⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z3591,Z7848,(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z1006 84),(R (R Z4959 u42 42) u106 106),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R (R u102 Z1974 102) u104 104),Z5982,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u127 Z2837 127),Z6720,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u24 Z370 24),Z3765,(R u24 Z370 24),(R u24 Z370 24)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z5175 u42 42) u106 106),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2240,(R Z6143 u104 104),Z2240,Z2240⟩,⟨(R u127 Z3050 127),(R Z6975 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z585,(R Z4284 u86 86),Z585,Z585⟩,⟨Z1492,(R Z5416 u86 86),Z1492,Z1492⟩,⟨Z2475,Z6440,Z2475,Z2475⟩,⟨Z3200,(R Z7155 u104 104),Z3200,Z3200⟩⟩⟩,⟨⟨⟨Z35,Z3359,(R Z7668 u104 104),Z35⟩,⟨(R u79 Z750 79),Z4853,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1800 100),Z5828,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u100 Z2687 100),Z6622,(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u65 Z225 65),Z3641,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R Z5036 u42 42) u106 106),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R Z2024 u104 104),Z6020,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u24 Z2875 24),Z6792,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u1 Z424 1),Z3823,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u26 (R Z1310 u18 18) 26),(R Z5324 u86 86),(R u26 (R Z1310 u18 18) 26),(R u26 (R Z1310 u18 18) 26)⟩,⟨(R u100 Z2286 100),Z6246,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3092,(R Z7002 u104 104),Z3092,Z3092⟩⟩,⟨⟨Z613,Z4637,Z613,Z613⟩,⟨(R u26 Z1511 26),Z5463,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u49 Z2518 49),Z6476,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3222,(R Z7346 u104 104),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3452,(R Z7690 u104 104),(R u1 Z89 1)⟩,⟨(R u15 Z768 15),(R (R Z4888 u42 42) u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u100 Z1868 100),(R (R Z5846 u42 42) u106 106),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u113 Z2727 113),(R Z6648 u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3686,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u24 Z1135 24),(R Z5073 u86 86),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2102,Z6062,Z2102,Z2102⟩,⟨(R u49 Z2930 49),(R Z6866 u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z481 u42 42),Z3869,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1394,(R Z5360 u86 86),Z1394,Z1394⟩,⟨Z2347,Z6290,Z2347,Z2347⟩,⟨Z3116,Z7079,Z3116,Z3116⟩⟩,⟨⟨(R u79 Z657 79),Z4746,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z5591 u42 42) u106 106),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2543 49),Z6520,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3249 127),(R Z7427 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨Z139,Z3530,(R Z7741 u104 104),Z139⟩,⟨Z917,Z4917,Z917,Z917⟩,⟨(R u102 Z1906 102),Z5870,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2779 u38 38),Z6695,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u79 Z335 79),Z3726,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u24 Z1192 24),Z5124,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2192,Z6095,Z2192,Z2192⟩,⟨Z2992,Z6917,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z544 79),(R Z3988 u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1430,(R Z5396 u86 86),Z1430,Z1430⟩,⟨(R u102 Z2394 102),Z6336,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3154 127),Z7116,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z702,(R Z4786 u86 86),Z702,Z702⟩,⟨(R Z1654 u88 88),Z5684,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2595 49),Z6558,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 Z3266 63),Z7488,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3318,Z7640,(R u1 Z12 1)⟩,⟨(R u15 Z731 15),Z4812,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1765,Z5750,Z1765,Z1765⟩,⟨(R (R Z2670 u20 20) u36 36),Z6595,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3613,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z1016 84),(R (R Z4984 u42 42) u106 106),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1978,Z5992,Z1978,Z1978⟩,⟨(R u127 Z2847 127),Z6728,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z390,Z3774,Z390,Z390⟩,⟨(R Z1287 u81 81),Z5183,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2249,Z6156,Z2249,Z2249⟩,⟨(R u127 Z3061 127),Z6979,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z590,(R Z4292 u86 86),Z590,Z590⟩,⟨Z1497,Z5438,Z1497,Z1497⟩,⟨(R Z2501 u104 104),Z6449,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3209,Z7166,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3378,(R Z7672 u104 104),(R u1 Z40 1)⟩,⟨(R u79 Z755 79),Z4858,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u100 Z1847 100),Z5833,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u84 Z2691 84),Z6628,(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨(R u65 Z233 65),Z3647,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1078 24),(R (R Z5040 u42 42) u106 106),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2029,Z6027,Z2029,Z2029⟩,⟨(R Z2906 u104 104),Z6824,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u65 Z440 65),Z3842,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1364,(R Z5341 u86 86),Z1364,Z1364⟩,⟨Z2300,Z6252,Z2300,Z2300⟩,⟨Z3096,(R Z7019 u104 104),Z3096,Z3096⟩⟩,⟨⟨Z617,(R (R Z4657 u42 42) u106 106),Z617,Z617⟩,⟨Z1515,(R (R Z5489 u42 42) u106 106),Z1515,Z1515⟩,⟨(R u49 Z2524 49),Z6486,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3226,Z7352,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3460,Z7703,(R u1 Z101 1)⟩,⟨(R u79 Z788 79),Z4894,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1885,(R (R Z5850 u42 42) u106 106),Z1885,Z1885⟩,⟨(R u113 Z2738 113),Z6664,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3691,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1171,(R Z5080 u86 86),Z1171,Z1171⟩,⟨(R Z2108 u42 42),Z6068,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2946 113),Z6881,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z507 u106 106),Z3876,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1400,(R Z5367 u86 86),Z1400,Z1400⟩,⟨Z2358,Z6308,Z2358,Z2358⟩,⟨Z3121,(R Z7100 u104 104),Z3121,Z3121⟩⟩,⟨⟨Z671,Z4750,Z671,Z671⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5625 u42 42) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2549 49),Z6532,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3253 127),Z7433,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3550,(R Z7753 u104 104),(R Z162 u20 20)⟩,⟨Z943,(R Z4939 u86 86),Z943,Z943⟩,⟨(R u102 Z1956 102),Z5890,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2790,Z6703,Z2790,Z2790⟩⟩,⟨⟨(R u79 Z344 79),Z3741,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u24 Z1202 24),Z5137,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2210,Z6100,Z2210,Z2210⟩,⟨(R (R Z3014 u90 90) u106 106),Z6930,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z555 79),Z4037,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u84 Z1440 84),(R (R (R Z5400 u42 42) u86 86) u106 106),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6344,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3165 127),Z7120,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z710,(R (R (R Z4792 u42 42) u86 86) u106 106),Z710,Z710⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5700,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2606 49),Z6563,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨(R u63 Z3270 63),Z7575,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3322,Z7647,(R u65 Z21 65)⟩,⟨(R u79 Z742 79),Z4834,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1786 u36 36),(R (R Z5818 u42 42) u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2678,(R Z6602 u104 104),Z2678,Z2678⟩⟩,⟨⟨(R u1 Z200 1),Z3618,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1027,(R (R Z5005 u42 42) u106 106),Z1027,Z1027⟩,⟨Z1990,Z6000,Z1990,Z1990⟩,⟨Z2855,Z6737,Z2855,Z2855⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3797,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u26 Z1294 26),Z5190,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R (R Z2264 u36 36) u42 42),Z6163,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3071,(R Z6985 u104 104),Z3071,Z3071⟩⟩,⟨⟨Z601,(R Z4301 u86 86),Z601,Z601⟩,⟨Z1502,Z5442,Z1502,Z1502⟩,⟨(R Z2505 u104 104),Z6456,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3213,Z7296,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3420,Z7680,(R u65 Z63 65)⟩,⟨(R u15 Z760 15),Z4880,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1854 100),(R (R Z5838 u42 42) u106 106),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u49 Z2701 49),(R Z6636 u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z261,Z3663,Z261,Z261⟩,⟨Z1086,Z5047,Z1086,Z1086⟩,⟨Z2050,Z6038,Z2050,Z2050⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6832 u104 104),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z449 65),Z3858,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1371,(R Z5347 u86 86),Z1371,Z1371⟩,⟨Z2312,(R Z6268 u104 104),Z2312,Z2312⟩,⟨Z3101,Z7035,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z633 15),Z4724,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u26 Z1519 26),(R (R Z5493 u42 42) u106 106),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2528 113),Z6494,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3232 63),(R Z7381 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3467,(R Z7716 u104 104),(R u65 Z116 65)⟩,⟨(R u79 Z792 79),Z4900,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1893 u38 38),Z5854,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2745 113),Z6672,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3697,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1179 u88 88),(R Z5085 u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2125,(R Z6075 u104 104),Z2125,Z2125⟩,⟨(R u113 Z2958 113),Z6886,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z3881,(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R u26 Z1407 26),(R Z5371 u86 86),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R (R Z2374 u38 38) u42 42),Z6316,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u63 Z3127 63),Z7108,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z688,Z4757,Z688,Z688⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5635 u42 42) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6539,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u127 Z3257 127),Z7442,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3566,(R Z7824 u104 104),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z951 84),(R Z4946 u86 86),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u102 Z1960 102),Z5954,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2801 u86 86),Z6708,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z354,Z3756,Z354,Z354⟩,⟨(R u24 (R Z1207 u20 20) 24),Z5147,(R u24 (R Z1207 u20 20) 24),(R u24 (R Z1207 u20 20) 24)⟩,⟨Z2217,Z6120,Z2217,Z2217⟩,⟨(R u63 Z3019 63),Z6936,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z565,Z4043,Z565,Z565⟩,⟨Z1466,(R Z5406 u86 86),Z1466,Z1466⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6404,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3185,Z7127,Z3185,Z3185⟩⟩,⟨⟨Z716,(R Z4796 u86 86),Z716,Z716⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5725 u42 42) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2623 113),Z6568,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3291 127),(R Z7590 u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3351,(R Z7653 u104 104),(R u65 Z28 65)⟩,⟨(R u79 Z746 79),(R (R Z4842 u42 42) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1796 100),(R (R Z5822 u42 42) u106 106),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u100 (R u84 Z2683 84) 100),Z6612,(R u100 (R u84 Z2683 84) 100),(R u100 (R u84 Z2683 84) 100)⟩⟩,⟨⟨(R u1 Z211 1),Z3633,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1048,Z5011,Z1048,Z1048⟩,⟨Z2003,Z6008,Z2003,Z2003⟩,⟨Z2871,Z6768,Z2871,Z2871⟩⟩,⟨⟨(R u1 Z411 1),Z3811,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u26 Z1301 26),(R Z5316 u86 86),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2274,Z6168,Z2274,Z2274⟩,⟨Z3086,(R Z6994 u104 104),Z3086,Z3086⟩⟩,⟨⟨Z607,(R (R Z4343 u42 42) u106 106),Z607,Z607⟩,⟨(R u26 Z1506 26),Z5458,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2514 49),(R Z6467 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3218,Z7338,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3437,Z7684,(R u65 Z68 65)⟩,⟨(R u15 Z764 15),(R (R Z4884 u42 42) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u100 Z1864 100),(R (R Z5842 u42 42) u106 106),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u49 Z2712 49),(R Z6643 u104 104),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R Z271 u38 38),Z3680,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1096,Z5052,Z1096,Z1096⟩,⟨(R (R Z2056 u36 36) u38 38),Z6052,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u49 Z2920 49),(R Z6841 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z459,Z3863,Z459,Z459⟩,⟨Z1389,(R Z5351 u86 86),Z1389,Z1389⟩,⟨Z2319,Z6282,Z2319,Z2319⟩,⟨Z3110,Z7066,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z646 79),Z4738,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1536,Z5503,Z1536,Z1536⟩,⟨(R u113 Z2537 113),(R Z6507 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3239 63),Z7397,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3505,Z7726,(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4905 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1899 102),Z5863,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2775,Z6684,Z2775,Z2775⟩⟩,⟨⟨(R u15 Z320 15),Z3719,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 Z1185 24),(R (R Z5095 u42 42) u106 106),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R Z2134 u106 106),Z6088,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u26 Z2969 26),(R Z6894 u104 104),(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u15 Z524 15),Z3886,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1426,(R Z5392 u86 86),Z1426,Z1426⟩,⟨(R u102 Z2383 102),(R Z6323 u104 104),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3149,Z7112,Z3149,Z3149⟩⟩,⟨⟨Z692,Z4765,Z692,Z692⟩,⟨Z1629,Z5650,Z1629,Z1629⟩,⟨(R u113 Z2575 113),Z6548,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3261 127),Z7452,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3575,(R Z7831 u104 104),(R u84 Z175 84)⟩,⟨(R u84 (R u82 Z999 82) 84),(R Z4950 u86 86),(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨(R u102 Z1970 102),Z5968,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u63 Z2820 63),Z6713,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z364,Z3761,Z364,Z364⟩,⟨Z1248,Z5169,Z1248,Z1248⟩,⟨Z2229,Z6130,Z2229,Z2229⟩,⟨(R u63 Z3035 63),Z6968,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z578,Z4112,Z578,Z578⟩,⟨Z1479,(R Z5412 u86 86),Z1479,Z1479⟩,⟨Z2465,Z6416,Z2465,Z2465⟩,⟨Z3195,Z7144,Z3195,Z3195⟩⟩,⟨⟨Z720,Z4801,Z720,Z720⟩,⟨Z1712,(R (R Z5734 u42 42) u106 106),Z1712,Z1712⟩,⟨(R u113 Z2635 113),(R Z6575 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3295 127),Z7624,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34491 ok34491)
