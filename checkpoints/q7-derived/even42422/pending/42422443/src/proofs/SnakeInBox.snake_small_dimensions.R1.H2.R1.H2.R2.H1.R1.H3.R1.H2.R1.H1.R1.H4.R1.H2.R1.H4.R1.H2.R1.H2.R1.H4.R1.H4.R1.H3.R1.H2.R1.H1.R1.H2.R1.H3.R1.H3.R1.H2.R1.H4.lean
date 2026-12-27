import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s31571 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490125) (lf 8560181037701221892104) (lf 57349)) (node (lf 1564815) (lf 981863889643962384) (lf 9002902928456405270596) (lf 1564815)) (node (lf 1728707) (lf 9150422825756193669166) (lf 1728707) (lf 1728707)) (node (lf 942183) (lf 108858027065380) (lf 942183) (lf 942183))) (node (node (lf 79174032212100) (lf 878301992559493136) (lf 8560235083095773691916) (lf 79174032212100)) (node (lf 57728185999399) (lf 783712100156669976) (lf 57728185999399) (lf 57728185999399)) (node (lf 51132458639373) (lf 8265069192104676802624) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577896691) (lf 111057050353712) (lf 16577896691) (lf 16577896691))) (node (node (lf 82208726765350394861289480) (lf 783718705078321192) (lf 891820483057057828) (lf 82208726765350394861289480)) (node (lf 11289668611578869858322) (lf 963886874261880856) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 5704933397) (lf 105014769737770) (lf 5704933397) (lf 5704933397)) (node (lf 14020102025499227619420) (lf 1044942878508122180) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 3825410057) (lf 981890282822516800) (lf 1044938474622779440) (lf 3825410057)) (node (lf 16711622825) (lf 9150548916650155622428) (lf 16711622825) (lf 16711622825)) (node (lf 104576584825608357357895706) (lf 1004413776973873164) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3391773) (lf 6567707497755597504520) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335435) (lf 3539291) (lf 76969035464716) (lf 1335435)) (node (lf 15100813469) (lf 9150341744470226436112) (lf 9003056051943247773766) (lf 15100813469)) (node (lf 1035945575865442498) (lf 954858786836348974) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7047274567) (lf 860280998456541222) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476885643) (lf 1116999919636250640) (lf 1044916484390125588) (lf 11476885643)) (node (lf 101166412513416) (lf 927833887449874456) (lf 101166412513416) (lf 101166412513416)) (node (lf 131405532684431) (lf 963883575726948428) (lf 131405532684431) (lf 131405532684431)) (node (lf 13724936103172250566740) (lf 882803389875388466) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 936836693155217544) (lf 107214061273134) (lf 882796790993518630) (lf 936836693155217544)) (node (lf 12685041813) (lf 6862945485923151052828) (lf 12685041813) (lf 12685041813)) (node (lf 121510330785941) (lf 860288693024784392) (lf 121510330785941) (lf 121510330785941)) (node (lf 2105591) (lf 1098987173548294214) (lf 2105591) (lf 2105591))) (node (node (lf 1286173) (lf 119859854393420) (lf 7231952437086679138354) (lf 1286173)) (node (lf 9224227823600260169882) (lf 7084369471799921393704) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725987057755) (lf 860278798225293332) (lf 68725987057755) (lf 68725987057755)) (node (lf 3326245) (lf 936823494652755976) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9463472261) (lf 3482023) (lf 990868890009862156) (lf 9463472261)) (node (lf 1368103) (lf 9150422809263519252496) (lf 1368103) (lf 1368103)) (node (lf 7047094341) (lf 1116992771199696950) (lf 7047094341) (lf 7047094341)) (node (lf 16712016103) (lf 945860936248999974) (lf 16712016103) (lf 16712016103))) (node (node (lf 10537246859) (lf 5100822552) (lf 9002947938064399990804) (lf 10537246859)) (node (lf 837765199679471754) (lf 1116988373152940056) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6510223377) (lf 1117015860944044108) (lf 6510223377) (lf 6510223377)) (node (lf 16577781975) (lf 936853738202202168) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161240211) (lf 927848737836482614) (lf 8117414160427787976742) (lf 14161240211)) (node (lf 65424633258007) (lf 819740899189112860) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804116164807) (lf 945830694914506760) (lf 135804116164807) (lf 135804116164807)) (node (lf 8658067521) (lf 1044949469739343952) (lf 8658067521) (lf 8658067521))) (node (node (lf 121506572230797) (lf 1008922877850550356) (lf 7748479288848530505784) (lf 121506572230797)) (node (lf 12953559197) (lf 9150449844055423057960) (lf 12953559197) (lf 12953559197)) (node (lf 105180088500219139439820828) (lf 891794096455729172) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3277107) (lf 9002776794681489833992) (lf 3277107) (lf 3277107)))) (node (node (node (lf 10134560903) (lf 3539325) (lf 7305793435686459179020) (lf 10134560903)) (node (lf 127005875364007) (lf 8265069165716397735952) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291179273090748661770) (lf 8265105217603160948794) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911055) (lf 1004413778987139114) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892722831) (lf 837759151358033948) (lf 103358119936036) (lf 13892722831)) (node (lf 855780147877691534) (lf 1008911876090232856) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 133605092925651) (lf 8265123246295321624660) (lf 133605092925651) (lf 133605092925651)) (node (lf 141303956185273) (lf 1098981670956818492) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1237015) (lf 963877535123947578) (lf 8560181056392919564330) (lf 1237015)) (node (lf 35737953558553) (lf 954848888547278876) (lf 35737953558553) (lf 35737953558553)) (node (lf 712729) (lf 1004393985764278284) (lf 712729) (lf 712729)) (node (lf 3424519) (lf 1099000919389798492) (lf 3424519) (lf 3424519))) (node (node (lf 221199) (lf 1117015863829921888) (lf 7748515319844572790844) (lf 221199)) (node (lf 96718788228421268288241696) (lf 9150548923247225389096) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1827035) (lf 1098983322371915796) (lf 1827035) (lf 1827035)) (node (lf 3408193) (lf 8560117987306438590472) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 155659) (lf 3490127) (lf 8117504215927661133832) (lf 155659)) (node (lf 2214830105) (lf 6198808649475800924176) (lf 8560199085085080240196) (lf 2214830105)) (node (lf 97926681115943859833552900) (lf 8043645202929371578414) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892547) (lf 114362027737124) (lf 1892547) (lf 1892547))) (node (node (lf 92368641532036) (lf 878307490117713936) (lf 801722100888141844) (lf 92368641532036)) (node (lf 57727649128485) (lf 85767007469592) (lf 57727649128485) (lf 57727649128485)) (node (lf 12249052440094493409292) (lf 954868682440998976) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16577880275) (lf 115461539381296) (lf 16577880275) (lf 16577880275))) (node (node (lf 79724190736521) (lf 878307491728326696) (lf 1044942872669356068) (lf 79724190736521)) (node (lf 12282388627) (lf 981902372551442456) (lf 12282388627) (lf 12282388627)) (node (lf 46734814781461) (lf 630578720997998600) (lf 46734814781461) (lf 46734814781461)) (node (lf 14020088513050675216444) (lf 1098986069003329604) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 6107144219) (lf 1116998271643877440) (lf 1044942872669356080) (lf 6107144219)) (node (lf 33539064487979) (lf 9150593952646429409308) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003542139083) (lf 945832893937762316) (lf 138003542139083) (lf 138003542139083)) (node (lf 3522845) (lf 8117233999950018412552) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7158066364012550996100) (lf 3375457) (lf 936825693676011532) (lf 7158066364012550996100)) (node (lf 303139) (lf 7084333429808762830864) (lf 8560280156475442823248) (lf 303139)) (node (lf 8486466157489704943750) (lf 9150593962542034059310) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040927463) (lf 860288695038050342) (lf 16040927463) (lf 16040927463))) (node (node (lf 1155085) (lf 107212852920344) (lf 7231970434992514236436) (lf 1155085)) (node (lf 1044936279962468488) (lf 1008898681950502936) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8781650092566125265038) (lf 113258019799116) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16712114389) (lf 1004413779524010034) (lf 16712114389) (lf 16712114389))) (node (node (lf 3422724115) (lf 981880387217866798) (lf 1044926379994775590) (lf 3422724115)) (node (lf 16443220153) (lf 7895963154052764991516) (lf 16443220153) (lf 16443220153)) (node (lf 134705007206597) (lf 882810539452432392) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056439) (lf 945866978798223434) (lf 2056439) (lf 2056439))) (node (node (lf 33537319477269) (lf 10939760716) (lf 7305793456577180106802) (lf 33537319477269)) (node (lf 68723570860061) (lf 819747499480105000) (lf 68723570860061) (lf 68723570860061)) (node (lf 51133398229021) (lf 81370236190740) (lf 51133398229021) (lf 51133398229021)) (node (lf 3195179) (lf 747672308155727880) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221601413) (lf 3342709) (lf 7231925394598193938444) (lf 13221601413)) (node (lf 56628003266567) (lf 8265006115321614434320) (lf 56628003266567) (lf 56628003266567)) (node (lf 7046995977) (lf 8265123229802647207990) (lf 7046995977) (lf 7046995977)) (node (lf 136355080093864) (lf 1004423674323501094) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 702640716170477700) (lf 117658683621400) (lf 9003056024455457079316) (lf 702640716170477700)) (node (lf 1548429) (lf 1008906378532012056) (lf 1548429) (lf 1548429)) (node (lf 15101206673) (lf 8043735292514105196622) (lf 15101206673) (lf 15101206673)) (node (lf 8658034805) (lf 1044936275599810616) (lf 8658034805) (lf 8658034805))) (node (node (lf 46731190542357) (lf 1116992774085738550) (lf 8117477210822571278374) (lf 46731190542357)) (node (lf 101717107957927) (lf 7084387479601361141788) (lf 101717107957927) (lf 101717107957927)) (node (lf 999917328870719638) (lf 1044940126038065160) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2105593) (lf 990907373118521426) (lf 2105593) (lf 2105593))) (node (node (lf 103914386137229) (lf 981902379597906006) (lf 7674728341350577111096) (lf 103914386137229)) (node (lf 516155) (lf 963862685006004264) (lf 516155) (lf 516155)) (node (lf 123709890928797) (lf 1004413777510744084) (lf 123709890928797) (lf 123709890928797)) (node (lf 3424567) (lf 882780298319101960) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355835527) (lf 3539327) (lf 8560172032700990390284) (lf 13355835527)) (node (lf 8486285992611741450374) (lf 8043735258429244735504) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 981897982089117834) (lf 9150593969139103825978) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1958097) (lf 1044940128319766570) (lf 1958097) (lf 1958097))) (node (node (lf 13892706439) (lf 107212853313564) (lf 127550328537124) (lf 13892706439)) (node (lf 8781505959233624260750) (lf 116553870311448) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 133605361377491) (lf 8265123247394833252438) (lf 133605361377491) (lf 133605361377491)) (node (lf 1153058410315186360) (lf 909834889686761540) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 3691175943) (lf 1008913531397734458) (lf 936846584397054000) (lf 3691175943)) (node (lf 66524279136281) (lf 1116978477548535836) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510256153) (lf 76972189679628) (lf 6510256153) (lf 6510256153)) (node (lf 3293453) (lf 630578717038575624) (lf 3293453) (lf 3293453))) (node (node (lf 1319067) (lf 136350381604984) (lf 7453376421863937851452) (lf 1319067)) (node (lf 1153027620231151800) (lf 981877086065737768) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 106390194929471084095471648) (lf 105014769303588) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3547567) (lf 7674692286165279014920) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3277139) (lf 9003001974662858768392) (lf 1204357)) (node (lf 2214797329) (lf 8264843985735028801552) (lf 9002956971651933814852) (lf 2214797329)) (node (lf 116561454579844) (lf 927837185985052718) (lf 116561454579844) (lf 116561454579844)) (node (lf 133056343589026) (lf 122609640030244) (lf 133056343589026) (lf 133056343589026))) (node (node (lf 5033517067) (lf 927848735286345744) (lf 6789167512429386874900) (lf 5033517067)) (node (lf 31339370061833) (lf 1008892084880637976) (lf 31339370061833) (lf 31339370061833)) (node (lf 100948774286038799349235726) (lf 963875881695756352) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16309182643) (lf 122610311200816) (lf 16309182643) (lf 16309182643))) (node (node (lf 114908697043081) (lf 1008898686447255592) (lf 936859778536783908) (lf 114908697043081)) (node (lf 16308920467) (lf 1008926169741606936) (lf 16308920467) (lf 16308920467)) (node (lf 6241820693) (lf 1004384089891045384) (lf 6241820693) (lf 6241820693)) (node (lf 1056879) (lf 936857580520210502) (lf 1056879) (lf 1056879))) (node (node (lf 10537361547) (lf 107215269625920) (lf 936859778536783920) (lf 10537361547)) (node (lf 138001394393267) (lf 6862972514117985091624) (lf 138001394393267) (lf 138001394393267)) (node (lf 9224371956933029675210) (lf 1044940126306500620) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3473695) (lf 765686706262540296) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 7674593209172499939340) (lf 2483101701)) (node (lf 1368227) (lf 9150368766067990708240) (lf 1368227) (lf 1368227)) (node (lf 4765294601) (lf 7822257256844736544822) (lf 4765294601) (lf 4765294601)) (node (lf 16040911047) (lf 882796792805621798) (lf 16040911047) (lf 16040911047))) (node (node (lf 15944059559941) (lf 100066497314840) (lf 9002857866071852417044) (lf 15944059559941)) (node (lf 10994520702000933650442) (lf 837765192095219736) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 53331750412365) (lf 1117009263874179148) (lf 53331750412365) (lf 53331750412365)) (node (lf 8121147447) (lf 1004423675128807474) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570453523) (lf 1116988376039227438) (lf 7231952430489609371686) (lf 5570453523)) (node (lf 134153036562610) (lf 756690507627036700) (lf 134153036562610) (lf 134153036562610)) (node (lf 1098999269653364932) (lf 891787499385962504) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2023663) (lf 1004423676739420234) (lf 2023663) (lf 2023663))) (node (node (lf 51131384569869) (lf 1008919577168183374) (lf 7453376416366379712562) (lf 51131384569869)) (node (lf 1423205656064114716) (lf 8264979106917989695528) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 53332555767837) (lf 860288693830090772) (lf 53332555767837) (lf 53332555767837)) (node (lf 3359023) (lf 7674593206973476683784) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2617319431) (lf 3449251) (lf 7231952416195958210572) (lf 2617319431)) (node (lf 88859811120682653817520134) (lf 963849490866470928) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 860169) (lf 8265006138411358617658) (lf 860169) (lf 860169)) (node (lf 1957999) (lf 93464864096298) (lf 1957999) (lf 1957999))) (node (node (lf 3154239499) (lf 123158389325848) (lf 882796790993436708) (lf 3154239499)) (node (lf 26941189349391) (lf 1008908577555300376) (lf 26941189349391) (lf 26941189349391)) (node (lf 63228026216531) (lf 963883578277150798) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121032761) (lf 1004410481660166204) (lf 8121032761) (lf 8121032761))) (node (node (lf 10182981046450943836164) (lf 864793393975787578) (lf 936842186350526506) (lf 10182981046450943836164)) (node (lf 135802102669479) (lf 9150422815860589019164) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510272597) (lf 1098983321566609416) (lf 6510272597) (lf 6510272597)) (node (lf 2105537) (lf 1044957723190165586) (lf 2105537) (lf 2105537))) (node (node (lf 6936696433977169445004) (lf 1117010368419266646) (lf 8560181064089500958776) (lf 6936696433977169445004)) (node (lf 1564859) (lf 92367298854952) (lf 1564859) (lf 1564859)) (node (lf 121510666338460) (lf 945860935041040404) (lf 121510666338460) (lf 121510666338460)) (node (lf 3277113) (lf 1044909887320358920) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1122313) (lf 89619861536784) (lf 8117459182130410602508) (lf 1122313)) (node (lf 26940786663461) (lf 8265105194513416765456) (lf 26940786663461) (lf 26940786663461)) (node (lf 51132727140427) (lf 954868679756578880) (lf 51132727140427) (lf 51132727140427)) (node (lf 2105553) (lf 105015708942384) (lf 2105553) (lf 2105553))) (node (node (lf 9346855575561) (lf 963877533110681628) (lf 882806686598234148) (lf 9346855575561)) (node (lf 35737416572945) (lf 136347495530520) (lf 35737416572945) (lf 35737416572945)) (node (lf 8043744303020015894674) (lf 1117010363654537302) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389615675) (lf 936856481008582724) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429642899) (lf 107214866972730) (lf 891813885987192880) (lf 14429642899)) (node (lf 66524279021593) (lf 8265069172313467502620) (lf 66524279021593) (lf 66524279021593)) (node (lf 991329) (lf 846753702135431180) (lf 991329) (lf 991329)) (node (lf 3490065) (lf 7231754255613330292744) (lf 3490065) (lf 3490065))) (node (node (lf 1826977) (lf 783705503086870544) (lf 8117477222917199183932) (lf 1826977)) (node (lf 1597507) (lf 6863008546213539004462) (lf 1597507) (lf 1597507)) (node (lf 1013431976714698912) (lf 105015306240036) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3342661) (lf 7305793433487435923464) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 6936642381429482881036) (lf 1204359)) (node (lf 6509830161) (lf 7084306408210998558736) (lf 8560199086184591867974) (lf 6509830161)) (node (lf 47834057990151) (lf 8043708253324154880046) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852564549) (lf 127556167467044) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476770955) (lf 981874338628845584) (lf 891794094777827348) (lf 11476770955)) (node (lf 101716168335497) (lf 819747494782369816) (lf 101716168335497) (lf 101716168335497)) (node (lf 131405666967755) (lf 9150593972437638709312) (lf 131405666967755) (lf 131405666967755)) (node (lf 13724936103172250681444) (lf 134148203995184) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 7674566190327676371080) (lf 837765199141748782) (lf 765703199339659302) (lf 7674566190327676371080)) (node (lf 8929061901273685835922) (lf 123153624596504) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327672045637) (lf 1004393985495842824) (lf 64327672045637) (lf 64327672045637)) (node (lf 1007711) (lf 1004423676470984774) (lf 1007711) (lf 1007711))) (node (node (lf 14698111123) (lf 116559171977292) (lf 990906273405468720) (lf 14698111123)) (node (lf 7010609527555859234970) (lf 7822203205952626606120) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9224371956382669815962) (lf 1098955282677751820) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195173) (lf 846751500763168776) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630618117) (lf 3309923) (lf 846753699786522636) (lf 4630618117)) (node (lf 1315106069458231330) (lf 9150404794865009737744) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 860231) (lf 9150449851752004452406) (lf 860231) (lf 860231)) (node (lf 15503777959) (lf 1004411579695415334) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887580933094851559428) (lf 105564055535640) (lf 8560172037099036901396) (lf 9887580933094851559428)) (node (lf 12550791339) (lf 954858784151683096) (lf 12550791339) (lf 12550791339)) (node (lf 53331750412305) (lf 1117010363385823308) (lf 53331750412305) (lf 53331750412305)) (node (lf 16712130775) (lf 882806688410271800) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161191059) (lf 837769597188259894) (lf 7231970444888118886438) (lf 14161191059)) (node (lf 1499191) (lf 8264925057125391384604) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 936853734980976648) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1958079) (lf 1098989367538212938) (lf 1958079) (lf 1958079))) (node (node (lf 85837127663780156267462668) (lf 113262784905294) (lf 7748569357542543196210) (lf 85837127663780156267462668)) (node (lf 12685107357) (lf 7600923341861002149928) (lf 12685107357) (lf 12685107357)) (node (lf 68725718556749) (lf 882810540257738772) (lf 68725718556749) (lf 68725718556749)) (node (lf 3326257) (lf 6789167505832317108232) (lf 3326257) (lf 3326257)))) (node (node (node (lf 4764917767) (lf 3391869) (lf 7305757406889440149516) (lf 4764917767)) (node (lf 100616656707719) (lf 79173159321616) (lf 100616656707719) (lf 100616656707719)) (node (lf 50032947060747) (lf 102262903504954) (lf 50032947060747) (lf 50032947060747)) (node (lf 7449731119) (lf 882810541734133802) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301985295) (lf 13087244312) (lf 93461709930532) (lf 5301985295)) (node (lf 91277957943850287122169870) (lf 927847081589604376) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 102158438002440724053245970) (lf 9150593980134220103758) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 136905775456441) (lf 990895278490615868) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10537312389) (lf 927848738104918074) (lf 7305757423382114566186) (lf 10537312389)) (node (lf 9076653869361651826838) (lf 8265006121918684200988) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794711) (lf 666609717040283660) (lf 794711) (lf 794711)) (node (lf 3260675) (lf 1044956066809110620) (lf 3260675) (lf 3260675))) (node (node (lf 8117414155484147122316) (lf 1008926176385433690) (lf 8560280143281303289912) (lf 8117414155484147122316)) (node (lf 35738222010417) (lf 8265096200508301541416) (lf 35738222010417) (lf 35738222010417)) (node (lf 778331) (lf 1004423673115541524) (lf 778331) (lf 778331)) (node (lf 3522875) (lf 7231952413996934955016) (lf 3522875) (lf 3522875)))) (node (node (node (lf 79790579942186610048679940) (lf 756694357259911184) (lf 8560199054298754662412) (lf 79790579942186610048679940)) (node (lf 31339370061863) (lf 9150593946049359642640) (lf 31339370061863) (lf 31339370061863)) (node (lf 51132458688525) (lf 1116998268757835840) (lf 51132458688525) (lf 51132458688525)) (node (lf 7852679219) (lf 107758515421232) (lf 7852679219) (lf 7852679219))) (node (node (lf 44531361882121) (lf 1008913529384468508) (lf 882808885621522468) (lf 44531361882121)) (node (lf 1369129474381381648) (lf 981897974504865816) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 1744981) (lf 1117015861212676192) (lf 1744981) (lf 1744981)) (node (lf 16846119099) (lf 1004418178778546244) (lf 16846119099) (lf 16846119099))) (node (node (lf 963870385950048390) (lf 927848738507571264) (lf 891816085010481200) (lf 963870385950048390)) (node (lf 12416639145) (lf 9150539909450900865052) (lf 12416639145) (lf 12416639145)) (node (lf 1794139) (lf 891817738975625228) (lf 1794139) (lf 1794139)) (node (lf 3326229) (lf 8559919828922833928200) (lf 3326229) (lf 3326229))) (node (node (lf 1826971) (lf 79169937670160) (lf 9002956967253887303740) (lf 1826971)) (node (lf 680003) (lf 9150404811357684154414) (lf 680003) (lf 680003)) (node (lf 876645) (lf 107764957872164) (lf 876645) (lf 876645)) (node (lf 3342667) (lf 9002893888271801679880) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 155653) (lf 3359055) (lf 9002902895471056437256) (lf 155653)) (node (lf 1826959) (lf 1008885487810838544) (lf 7674755369545411149892) (lf 1826959)) (node (lf 1613893) (lf 864786791067549742) (lf 1613893) (lf 1613893)) (node (lf 942187) (lf 122608834625572) (lf 942187) (lf 942187))) (node (node (lf 756683911430455428) (lf 837759150552727568) (lf 8560280119092047478796) (lf 756683911430455428)) (node (lf 57727112241161) (lf 819740897712504856) (lf 57727112241161) (lf 57727112241161)) (node (lf 12249052440094493458500) (lf 9150512907644345892928) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16846332147) (lf 114354578513968) (lf 16846332147) (lf 16846332147))) (node (node (lf 82209907356971112272592904) (lf 819747502097350696) (lf 909834881834975268) (lf 82209907356971112272592904)) (node (lf 11289920813158002606098) (lf 1008922871206674456) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 51132995625029) (lf 107764958093380) (lf 51132995625029) (lf 51132995625029)) (node (lf 14020102025499227619388) (lf 1044942872669577284) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 84626873552489231146975240) (lf 981891934036115520) (lf 891820483057057840) (lf 84626873552489231146975240)) (node (lf 136902151184553) (lf 8265123215508996046876) (lf 136902151184553) (lf 136902151184553)) (node (lf 121510733439179) (lf 936825694683004940) (lf 121510733439179) (lf 121510733439179)) (node (lf 3440925) (lf 6936642379230459625480) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597579) (lf 3178845) (lf 846753699786424332) (lf 1597579)) (node (lf 12953329809) (lf 756683910557270032) (lf 8117504252211544850506) (lf 12953329809)) (node (lf 963883583311200390) (lf 8265105211006091182126) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7047274535) (lf 105014500917286) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624369291) (lf 89619862355984) (lf 7231925398996240449556) (lf 13624369291)) (node (lf 127555698237606) (lf 954855485616750616) (lf 127555698237606) (lf 127555698237606)) (node (lf 8781650092566125297862) (lf 981897974504865868) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 136905641320661) (lf 1004410480989077554) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1204243) (lf 927837191689322542) (lf 909818389160394790) (lf 1204243)) (node (lf 16443220147) (lf 7084306414808068325404) (lf 16443220147) (lf 16443220147)) (node (lf 134704470319301) (lf 828737104602660872) (lf 134704470319301) (lf 134704470319301)) (node (lf 2105583) (lf 1098987168514957382) (lf 2105583) (lf 2105583))) (node (node (lf 15944730714125) (lf 123156241842252) (lf 7305739413381651562546) (lf 15944730714125)) (node (lf 1548349) (lf 819747496258879528) (lf 1548349) (lf 1548349)) (node (lf 53332555816989) (lf 1004393986301149204) (lf 53332555816989) (lf 53332555816989)) (node (lf 3162407) (lf 990866690986508296) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000343173) (lf 3178869) (lf 1044912086343614476) (lf 10000343173)) (node (lf 30239724216359) (lf 837748703850086416) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436383241) (lf 9150512902146787754038) (lf 5436383241) (lf 5436383241)) (node (lf 15638257833) (lf 1004418176765280294) (lf 15638257833) (lf 15638257833))) (node (node (lf 9731940485) (lf 13086851096) (lf 8117513229723985657876) (lf 9731940485)) (node (lf 12684976269) (lf 95665833492504) (lf 12684976269) (lf 12684976269)) (node (lf 15101206735) (lf 123153624596556) (lf 15101206735) (lf 15101206735)) (node (lf 16577781943) (lf 990896933730746424) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161436819) (lf 981884785264377910) (lf 8560172046994641551398) (lf 14161436819)) (node (lf 65424633159703) (lf 7822239228152575868956) (lf 65424633159703) (lf 65424633159703)) (node (lf 118211661586583) (lf 990896930509520904) (lf 118211661586583) (lf 118211661586583)) (node (lf 8658034785) (lf 1098992671106433104) (lf 8658034785) (lf 8658034785))) (node (node (lf 121508719730843) (lf 1117009268907638868) (lf 8117414170323392626744) (lf 121508719730843)) (node (lf 1548445) (lf 864783495753891880) (lf 1548445) (lf 1548445)) (node (lf 123709890978005) (lf 1004411578487455764) (lf 123709890978005) (lf 123709890978005)) (node (lf 3309875) (lf 801715503818473480) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11208302727) (lf 3359103) (lf 7453367388276404027404) (lf 11208302727)) (node (lf 127005875298439) (lf 9150512881256066826256) (lf 127005875298439) (lf 127005875298439)) (node (lf 99740291233316286277107722) (lf 9150548933142830039098) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040911023) (lf 1004418177033715754) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222795) (lf 864780749122306076) (lf 107756703318052) (lf 11745222795)) (node (lf 1071961176664260774) (lf 1116998268757737496) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 118211795902611) (lf 9150593983432754987092) (lf 118211795902611) (lf 118211795902611)) (node (lf 1153058410315284712) (lf 891820491177246788) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1677910023) (lf 981886984287633466) (lf 8117504234619358806058) (lf 1677910023)) (node (lf 66524816023607) (lf 963856087936237596) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120885273) (lf 860280996711710732) (lf 8120885273) (lf 8120885273)) (node (lf 3211529) (lf 1099005865245966440) (lf 3211529) (lf 3211529))) (node (node (lf 778267) (lf 1117015865977405536) (lf 8117450201319434911804) (lf 778267)) (node (lf 96718788228421268288176160) (lf 963862687556223016) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1827031) (lf 1099000914557960212) (lf 1827031) (lf 1827031)) (node (lf 3440961) (lf 9002839845076273135624) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539279) (lf 8560226073697495678984) (lf 77978150488493595035746308)) (node (lf 2214830097) (lf 6862891436130552741904) (lf 8117504248913009967172) (lf 2214830097)) (node (lf 14228693186) (lf 8265006131814288850990) (lf 14228693186) (lf 14228693186)) (node (lf 1892515) (lf 114355585286180) (lf 1892515) (lf 1892515))) (node (node (lf 1138699) (lf 89619861962768) (lf 1044916484390027284) (lf 1138699)) (node (lf 31338833158153) (lf 927827290380009496) (lf 31338833158153) (lf 31338833158153)) (node (lf 1695823) (lf 8043744292016778559552) (lf 1695823) (lf 1695823)) (node (lf 16577880243) (lf 115455096930352) (lf 16577880243) (lf 16577880243))) (node (node (lf 114908697059469) (lf 92369916100648) (lf 1098986069003108388) (lf 114908697059469)) (node (lf 16308953267) (lf 1008923970718318616) (lf 16308953267) (lf 16308953267)) (node (lf 64327135158293) (lf 666607515869544456) (lf 64327135158293) (lf 64327135158293)) (node (lf 14020102025498824769596) (lf 1099000917779185732) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 6107127827) (lf 1116999922857476160) (lf 1098986069003108400) (lf 6107127827)) (node (lf 32439015923739) (lf 1008892086760243228) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510733373595) (lf 990896930777956364) (lf 121510733373595) (lf 121510733373595)) (node (lf 3359007) (lf 8559955857719852957704) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1089541) (lf 3408225) (lf 990868890009763852) (lf 1089541)) (node (lf 319523) (lf 783705505100316688) (lf 319523) (lf 319523)) (node (lf 5436399685) (lf 1008901982364893230) (lf 5436399685) (lf 5436399685)) (node (lf 16577798375) (lf 1004403883113906214) (lf 16577798375) (lf 16577798375))) (node (node (lf 15944059559947) (lf 92369915805720) (lf 7453331363877431509012) (lf 15944059559947)) (node (lf 127555698237576) (lf 1116985074618007576) (lf 127555698237576) (lf 127555698237576)) (node (lf 8781650092016033906830) (lf 963886874261880908) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136355885498580) (lf 945860937054306354) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 5570207763) (lf 981891932828155950) (lf 1098969576328527910) (lf 5570207763)) (node (lf 16443187349) (lf 8043537106642709839900) (lf 16443187349) (lf 16443187349)) (node (lf 121510330671253) (lf 882780300131205128) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056431) (lf 1004418179181199434) (lf 2056431) (lf 2056431))) (node (node (lf 33537050976269) (lf 13087244364) (lf 7453367409167124955186) (lf 33537050976269)) (node (lf 68723839311901) (lf 7084387486198430908456) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725718605853) (lf 860285395295158292) (lf 68725718605853) (lf 68725718605853)) (node (lf 3244331) (lf 6789149491433807593480) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221666949) (lf 3252619) (lf 7305712370893166362636) (lf 13221666949)) (node (lf 88858040197222780681601030) (lf 9150449830861283524624) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 860241) (lf 9150593966940080570422) (lf 860241) (lf 860241)) (node (lf 7449960491) (lf 1044940128051331110) (lf 7449960491) (lf 7449960491))) (node (node (lf 1171471) (lf 117660831105048) (lf 91262686642212) (lf 1171471)) (node (lf 12617859212) (lf 1116992771199516696) (lf 12617859212) (lf 12617859212)) (node (lf 123159329751184) (lf 8043744299713359953998) (lf 123159329751184) (lf 123159329751184)) (node (lf 8121131113) (lf 1098983324787834936) (lf 8121131113) (lf 8121131113))) (node (node (lf 10182728842672787832836) (lf 1116999922186387510) (lf 8560226090190170095654) (lf 10182728842672787832836)) (node (lf 101717107957911) (lf 837755297698627612) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568553951382) (lf 1044909887320743944) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17249018081) (lf 1004423677276291154) (lf 17249018081) (lf 17249018081))) (node (node (lf 121506572181645) (lf 1008923975214694486) (lf 8560172056890246201400) (lf 121506572181645)) (node (lf 516151) (lf 981877083783921704) (lf 516151) (lf 516151)) (node (lf 123160135155924) (lf 936853735786283028) (lf 123160135155924) (lf 123160135155924)) (node (lf 3506487) (lf 891787497708060680) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208417415) (lf 89619861889040) (lf 9002893890470824935436) (lf 11208417415)) (node (lf 8486322021408760414342) (lf 8265096187314162008080) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 113263322349706) (lf 1008908579434659898) (lf 113263322349706) (lf 113263322349706)) (node (lf 16040927441) (lf 1098983323848310826) (lf 16040927441) (lf 16040927441))) (node (node (lf 13892968591) (lf 927831143905607708) (lf 882803388063301668) (lf 13892968591)) (node (lf 35737416622121) (lf 117653516156952) (lf 35737416622121) (lf 35737416622121)) (node (lf 120410953375891) (lf 9150566962934502342742) (lf 120410953375891) (lf 120410953375891)) (node (lf 2056315) (lf 909834883244310596) (lf 2056315) (lf 2056315))) (node (node (lf 5838659591) (lf 1116994973108994106) (lf 1044932977064558640) (lf 5838659591)) (node (lf 35737953443865) (lf 85770229088284) (lf 35737953443865) (lf 35737953443865)) (node (lf 991317) (lf 860285394758287372) (lf 991317) (lf 991317)) (node (lf 3375377) (lf 6272523563778688778248) (lf 3375377) (lf 3375377))) (node (node (lf 1319063) (lf 136352529088632) (lf 8560181066288524214332) (lf 1319063)) (node (lf 9445602264933595545760) (lf 9150593959243499175976) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 141302345474257) (lf 93464864047140) (lf 141302345474257) (lf 141302345474257)) (node (lf 3178821) (lf 8117414143935113560072) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335429) (lf 3293523) (lf 9003056017858387312648) (lf 1335429)) (node (lf 4362346521) (lf 9150287701274697891856) (lf 8560280149878373056580) (lf 4362346521)) (node (lf 1630279) (lf 1008901980485681198) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 120959097602084) (lf 7852597349) (lf 7852597349))) (node (node (lf 80396297311661228071944203) (lf 954852740864573456) (lf 828743699055116308) (lf 80396297311661228071944203)) (node (lf 57728186064937) (lf 1116978477548142616) (lf 57728186064937) (lf 57728186064937)) (node (lf 100949364644900102929465358) (lf 8265123235300205346880) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9224480056519836713138) (lf 127556167467056) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 114909770817677) (lf 1116985077504344104) (lf 990902974870536228) (lf 114909770817677)) (node (lf 133603213631667) (lf 1117012562409111576) (lf 133603213631667) (lf 133603213631667)) (node (lf 7852433477) (lf 105012487553032) (lf 7852433477) (lf 7852433477)) (node (lf 1056863) (lf 1004417079401119814) (lf 1056863) (lf 1056863))) (node (node (lf 12550643867) (lf 113260637044812) (lf 1044946171204288560) (lf 12550643867)) (node (lf 138001260109995) (lf 7084333443002902364200) (lf 138001260109995) (lf 138001260109995)) (node (lf 8191345281055680184474) (lf 1044912086343999500) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3490079) (lf 74770012209160) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630585349) (lf 3539297) (lf 7305676342096147333132) (lf 4630585349)) (node (lf 1400995) (lf 7084369458605781860368) (lf 1400995) (lf 1400995)) (node (lf 663623) (lf 864791189114060854) (lf 663623) (lf 663623)) (node (lf 16040911015) (lf 1004410480183771174) (lf 16040911015) (lf 16040911015))) (node (node (lf 42332338626565) (lf 107214597963800) (lf 7305793440084505690132) (lf 42332338626565)) (node (lf 10994736881380318601250) (lf 864786790262095896) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 44535523155985) (lf 116556554731596) (lf 44535523155985) (lf 44535523155985)) (node (lf 7986667575) (lf 1044940128856637490) (lf 7986667575) (lf 7986667575))) (node (node (lf 10134659219) (lf 1116999921649516590) (lf 7305739406784581795878) (lf 10134659219)) (node (lf 134152768077972) (lf 6862972507520915324956) (lf 134152768077972) (lf 134152768077972)) (node (lf 990909030104334484) (lf 1004411577682149384) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2023647) (lf 1044946177043005514) (lf 2023647) (lf 2023647))) (node (node (lf 85835946946058649289785356) (lf 1008919579315667022) (lf 7748524321546269409330) (lf 85835946946058649289785356)) (node (lf 1423205656265465884) (lf 9150422822457658785832) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 68725987057741) (lf 860290892853379092) (lf 68725987057741) (lf 68725987057741)) (node (lf 3457327) (lf 8560036922513145774088) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4764803079) (lf 3187075) (lf 7453313345080875483148) (lf 4764803079)) (node (lf 100617059377319) (lf 981863889644388368) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663051) (lf 9150449853951027707962) (lf 1663051) (lf 1663051)) (node (lf 7449960527) (lf 860285396771553322) (lf 7449960527) (lf 7449960527))) (node (node (lf 5301723147) (lf 136350381572120) (lf 936839987327189028) (lf 5301723147)) (node (lf 61026184060967) (lf 1116994970222805016) (lf 61026184060967) (lf 61026184060967)) (node (lf 50033618214931) (lf 8265123242996786741326) (lf 50033618214931) (lf 50033618214931)) (node (lf 113643749955258445950943288) (lf 1004411581171810364) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10182981046451145187332) (lf 878307492936286266) (lf 6936777505910978658346) (lf 10182981046451145187332)) (node (lf 7010591510958326464662) (lf 864776895462899740) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 712789) (lf 1098953083654496264) (lf 712789) (lf 712789)) (node (lf 17248821441) (lf 1098993770618060882) (lf 17248821441) (lf 17248821441))) (node (node (lf 8117288054694580748428) (lf 117658683932758) (lf 7674755362948341383224) (lf 8117288054694580748428)) (node (lf 1564855) (lf 8043708250025619996712) (lf 1564855) (lf 1564855)) (node (lf 123160135106716) (lf 945837291984273428) (lf 123160135106716) (lf 123160135106716)) (node (lf 3359035) (lf 1098953083654111240) (lf 3359035) (lf 3359035)))) (node (node (node (lf 22541666230281) (lf 107212047581200) (lf 8560181039900245147660) (lf 22541666230281)) (node (lf 31338833174565) (lf 9150548910053085855760) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535388921869) (lf 963875879145537600) (lf 44535388921869) (lf 44535388921869)) (node (lf 140753462165712) (lf 105015977410608) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 26939175854093) (lf 981874339434151964) (lf 891813885987192868) (lf 26939175854093)) (node (lf 11215908654132681310224) (lf 8322121752) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 8929188018558074372242) (lf 9150593986731289870426) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8255135803) (lf 1004417079266902084) (lf 8255135803) (lf 8255135803))) (node (node (lf 12282159239) (lf 105564055633984) (lf 936849882931986480) (lf 12282159239)) (node (lf 11511308769138242404392) (lf 9150512887853136592924) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 794649) (lf 882810539720867852) (lf 794649) (lf 794649)) (node (lf 3178773) (lf 7305541231908302716936) (lf 3178773) (lf 3178773))) (node (node (lf 1269911) (lf 819734300642705424) (lf 8117504244514963456060) (lf 1269911)) (node (lf 565315) (lf 7084369475098456277038) (lf 565315) (lf 565315)) (node (lf 1153045214564941984) (lf 105015708942372) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3162443) (lf 7453367386077380771848) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1335431) (lf 3440987) (lf 7231790286609372577804) (lf 1335431)) (node (lf 6510092321) (lf 756683907336044560) (lf 8117504250012521594950) (lf 6510092321)) (node (lf 127008023109831) (lf 8265069182209072152622) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852564517) (lf 127550328922148) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624254603) (lf 1008895936393117712) (lf 909808493555744788) (lf 13624254603)) (node (lf 128105521160359) (lf 837761893560287256) (lf 128105521160359) (lf 128105521160359)) (node (lf 131405532717255) (lf 1008911877969543232) (lf 131405532717255) (lf 131405532717255)) (node (lf 13724936103172250681428) (lf 860288695843356722) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 936828446616682632) (lf 864786796906020910) (lf 801731996492890150) (lf 936828446616682632)) (node (lf 12685090995) (lf 136347764326424) (lf 12685090995) (lf 12685090995)) (node (lf 64327135043605) (lf 105012487651336) (lf 64327135043605) (lf 64327135043605)) (node (lf 974943) (lf 1044943978019749958) (lf 974943) (lf 974943))) (node (node (lf 12550627467) (lf 116561319460940) (lf 1044949469739221040) (lf 12550627467)) (node (lf 9224227824150620029098) (lf 8264925063722461151272) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810525) (lf 105013292859412) (lf 1810525) (lf 1810525)) (node (lf 3227941) (lf 882780298319003656) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483200005) (lf 3342691) (lf 882782497342357516) (lf 2483200005)) (node (lf 10773348921001831055364) (lf 7084387473004291375120) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 581641) (lf 864791192335286326) (lf 581641) (lf 581641)) (node (lf 9076870068535266164902) (lf 909832139229970470) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9887797105876965343236) (lf 107215269134360) (lf 9002893894868871446548) (lf 9887797105876965343236)) (node (lf 11745452171) (lf 963865983540641816) (lf 11745452171) (lf 11745452171)) (node (lf 6510223437) (lf 1008926169741606988) (lf 6510223437) (lf 6510223437)) (node (lf 16712130743) (lf 891813887665029176) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013723795) (lf 878304194132918326) (lf 7305757421183091310630) (lf 12013723795)) (node (lf 31339772796967) (lf 9150368772665060474908) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098999269653250196) (lf 936823495659749384) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9445859000902036996286) (lf 945870283775557712) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 85837127663781805736230924) (lf 963886881576763476) (lf 9002956961756329164850) (lf 85837127663781805736230924)) (node (lf 12685107357) (lf 7822284270745919422504) (lf 12685107357) (lf 12685107357)) (node (lf 51132995575837) (lf 882786897200971796) (lf 51132995575837) (lf 51132995575837)) (node (lf 3162419) (lf 7231889363602151653384) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4765048839) (lf 3416479) (lf 7453331359479384997900) (lf 4765048839)) (node (lf 127005875314855) (lf 7822347307946563190800) (lf 127005875314855) (lf 127005875314855)) (node (lf 58829040082955) (lf 7896134307331279798330) (lf 58829040082955) (lf 58829040082955)) (node (lf 1958119) (lf 882798991828877354) (lf 1958119) (lf 1958119))) (node (node (lf 9731956875) (lf 756694358065217564) (lf 846770192460890148) (lf 9731956875)) (node (lf 91277957943850287122137102) (lf 954868679756480536) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 102158438020455122562727954) (lf 1117005965608026190) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 141303956283625) (lf 1044940129527726140) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14295474325) (lf 954865386523361338) (lf 7748479281151949111338) (lf 14295474325)) (node (lf 9076653868811560468630) (lf 9150449837458353291292) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120967255) (lf 105012755988492) (lf 8120967255) (lf 8120967255)) (node (lf 3285391) (lf 1044957723861254236) (lf 3285391) (lf 3285391))) (node (node (lf 8117414157133615890572) (lf 1117012567442522202) (lf 7305793462074738245692) (lf 8117414157133615890572)) (node (lf 70922862534705) (lf 9150539916047970631720) (lf 70922862534705) (lf 70922862534705)) (node (lf 778327) (lf 1044940126843371540) (lf 778327) (lf 778327)) (node (lf 3277117) (lf 7305739390291907379208) (lf 3277117) (lf 3277117)))) (node (node (node (lf 92918464454791) (lf 783715955024183312) (lf 8117504218126684389388) (lf 92918464454791)) (node (lf 26940786663433) (lf 1008885489690476560) (lf 26940786663433) (lf 26940786663433)) (node (lf 51132727140421) (lf 105561438388288) (lf 51132727140421) (lf 51132727140421)) (node (lf 7986896947) (lf 122608700391472) (lf 7986896947) (lf 7986896947))) (node (node (lf 26940249612301) (lf 1116982328255512604) (lf 909830483788398628) (lf 26940249612301)) (node (lf 1466419) (lf 1008919572671741976) (lf 1466419) (lf 1466419)) (node (lf 6241820755) (lf 105012756471820) (lf 6241820755) (lf 6241820755)) (node (lf 138004951417018) (lf 990899682979577924) (lf 138004951417018) (lf 138004951417018))) (node (node (lf 31337759285257) (lf 954868685058244672) (lf 909830483788398640) (lf 31337759285257)) (node (lf 16711622839) (lf 954848891231698972) (lf 16711622839) (lf 16711622839)) (node (lf 51133398278219) (lf 891789698409218060) (lf 51133398278219) (lf 51133398278219)) (node (lf 3375385) (lf 666607514057605128) (lf 3375385) (lf 3375385))) (node (node (lf 1237135) (lf 927820693310210064) (lf 7453376426261984362564) (lf 1237135)) (node (lf 1614019) (lf 7084387489496965791790) (lf 1614019) (lf 1614019)) (node (lf 942181) (lf 107758515421220) (lf 942181) (lf 942181)) (node (lf 3375437) (lf 7453376393276635529224) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 286725) (lf 3408207) (lf 8560199052099731406856) (lf 286725)) (node (lf 8191210140627507527822) (lf 1116971880478343184) (lf 7748542345840383574084) (lf 8191210140627507527822)) (node (lf 5704884293) (lf 7822284274044454305838) (lf 5704884293) (lf 5704884293)) (node (lf 106994141370981130044981282) (lf 111063492804644) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 92368171745412) (lf 878304191582781456) (lf 9003056020057410568204) (lf 92368171745412)) (node (lf 31339370061861) (lf 837755296490422296) (lf 31339370061861) (lf 31339370061861)) (node (lf 100344237589254090412032012) (lf 8265096213702441074752) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16443662547) (lf 114362027737136) (lf 16443662547) (lf 16443662547))) (node (node (lf 82209907429036952849072140) (lf 837761900606865448) (lf 936856480001851428) (lf 82209907429036952849072140)) (node (lf 11289920815357025861650) (lf 1117009263874179096) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 51132995624981) (lf 127556167467103) (lf 51132995624981) (lf 51132995624981)) (node (lf 114852675792889672658288700) (lf 1044957722250641476) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1269787) (lf 1008911880586788928) (lf 909834881834975280) (lf 1269787)) (node (lf 1116998273120780456) (lf 9150566931048665137180) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 138003542139091) (lf 1004417075508805644) (lf 138003542139091) (lf 138003542139091)) (node (lf 3473693) (lf 7231790284410349322248) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1335443) (lf 3277149) (lf 882782497342259212) (lf 1335443)) (node (lf 15100813457) (lf 6715398548333900709904) (lf 8560226109981379395658) (lf 15100813457)) (node (lf 1035941177349128326) (lf 9150548926545760272430) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449927751) (lf 860285396503117862) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624500363) (lf 107212048400400) (lf 7305712375291212873748) (lf 13624500363)) (node (lf 127554691580040) (lf 963862685005709336) (lf 127554691580040) (lf 127554691580040)) (node (lf 8191291231262545068174) (lf 1008919572671742028) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16712114419) (lf 891817741525762098) (lf 16712114419) (lf 16712114419))) (node (node (lf 1543675923) (lf 927848737299611694) (lf 936839987327270950) (lf 1543675923)) (node (lf 16443138197) (lf 756690504405811228) (lf 16443138197) (lf 16443138197)) (node (lf 117112149942421) (lf 860290892048072712) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105567) (lf 1099000917913403462) (lf 2105567) (lf 2105567))) (node (node (lf 33537051025429) (lf 123158389325900) (lf 7231970451485188653106) (lf 33537051025429)) (node (lf 35738222026781) (lf 8264961092519480180776) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718605909) (lf 860280997248581652) (lf 68725718605909) (lf 68725718605909)) (node (lf 3211559) (lf 1044909887320260616) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221568645) (lf 3277173) (lf 1098955282677366796) (lf 13221568645)) (node (lf 30239724199943) (lf 864770298393133072) (lf 30239724199943) (lf 30239724199943)) (node (lf 860229) (lf 954863184882860086) (lf 860229) (lf 860229)) (node (lf 136904835915945) (lf 990896932522786854) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10537279629) (lf 113262784528408) (lf 9002956945263654748180) (lf 10537279629)) (node (lf 1548459) (lf 864791188308672536) (lf 1548459) (lf 1548459)) (node (lf 123709085573265) (lf 136347764326476) (lf 123709085573265) (lf 123709085573265)) (node (lf 16577650871) (lf 990893079467360312) (lf 16577650871) (lf 16577650871))) (node (node (lf 7748434236364146507923) (lf 1008906383028650038) (lf 7674737338654227218470) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 8264961085922410414108) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116066455) (lf 990866691188293640) (lf 135804116066455) (lf 135804116066455)) (node (lf 8658034753) (lf 1098992666073096272) (lf 8658034753) (lf 8658034753))) (node (node (lf 88521223348365) (lf 116559172304980) (lf 7305793459875714990136) (lf 88521223348365)) (node (lf 1564735) (lf 927833887450169384) (lf 1564735) (lf 1564735)) (node (lf 123709890977949) (lf 909832138022010900) (lf 123709890977949) (lf 123709890977949)) (node (lf 3326259) (lf 828737101985349640) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13355786375) (lf 3383707) (lf 7674728317161321299980) (lf 13355786375)) (node (lf 6715398561535624495238) (lf 927820696397660176) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 99740291233317385788735498) (lf 963872583160873018) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040714415) (lf 990885382885965866) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892706443) (lf 878307490923020316) (lf 111055640854564) (lf 13892706443)) (node (lf 1071961176664260750) (lf 105561438289944) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 133605361361107) (lf 1008922873085821012) (lf 133605361361107) (lf 133605361361107)) (node (lf 9445854497302812360888) (lf 891820484734795844) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3691192343) (lf 981891933633462330) (lf 846774590507466800) (lf 3691192343)) (node (lf 31339772715033) (lf 981870486714155036) (lf 31339772715033) (lf 31339772715033)) (node (lf 794709) (lf 765688908842614796) (lf 794709) (lf 794709)) (node (lf 3457291) (lf 1099005860212703327) (lf 3457291) (lf 3457291))) (node (node (lf 778263) (lf 123156242071648) (lf 8560172059089269456956) (lf 778263)) (node (lf 96718788228421268019740704) (lf 8265123222106065813544) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1827023) (lf 105014500835364) (lf 1827023) (lf 1827023)) (node (lf 3506497) (lf 7231970428395444469768) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1106053) (lf 3162451) (lf 9002947931467330224136) (lf 1106053)) (node (lf 4362346525) (lf 7084252365015470014480) (lf 8560226106682844512324) (lf 4362346525)) (node (lf 13222035588) (lf 9150449847353957941294) (lf 13222035588) (lf 13222035588)) (node (lf 1990851) (lf 115461539381284) (lf 1990851) (lf 1990851))) (node (node (lf 2885787659) (lf 107212048007184) (lf 747678905225494548) (lf 2885787659)) (node (lf 57728185999397) (lf 954848888546885656) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535523139655) (lf 8265105220901695832128) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846315731) (lf 122609640030256) (lf 16846315731) (lf 16846315731))) (node (node (lf 114908697059465) (lf 963862690173468712) (lf 936857579513495588) (lf 114908697059465)) (node (lf 12550824083) (lf 1117010363385823256) (lf 12550824083) (lf 12550824083)) (node (lf 6241820741) (lf 860268901815189512) (lf 6241820741) (lf 6241820741)) (node (lf 1056891) (lf 1004413780866187334) (lf 1056891) (lf 1056891))) (node (node (lf 6107389979) (lf 105564056027200) (lf 936857579513495600) (lf 6107389979)) (node (lf 94905178124558541550665754) (lf 1116978477817331740) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003542139035) (lf 990868890211549196) (lf 138003542139035) (lf 138003542139035)) (node (lf 3408159) (lf 9002677715489687502856) (lf 3408159) (lf 3408159)))) (node (node (node (lf 872488965) (lf 3473761) (lf 1044912086343516172) (lf 872488965)) (node (lf 352291) (lf 7822203192758487072784) (lf 352291) (lf 352291)) (node (lf 581701) (lf 1116988373421981742) (lf 581701) (lf 581701)) (node (lf 15638257863) (lf 860290894061338662) (lf 15638257863) (lf 15638257863))) (node (node (lf 42332338626571) (lf 95668450738200) (lf 7674692292762348781588) (lf 42332338626571)) (node (lf 1400875) (lf 92367298560024) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 981901273039798348) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 990896933328093234) (lf 2023543) (lf 2023543))) (node (node (lf 5570224147) (lf 1008901984982138926) (lf 6936777503711955402790) (lf 5570224147)) (node (lf 16443220117) (lf 8264898035527627112476) (lf 16443220117) (lf 16443220117)) (node (lf 134705007206549) (lf 1004410478170505224) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056415) (lf 990902981514461258) (lf 2056415) (lf 2056415))) (node (node (lf 51129237020685) (lf 954876383787122766) (lf 7748515314347014651954) (lf 51129237020685)) (node (lf 1423172670715281436) (lf 837761894768394280) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 53332555767885) (lf 801722103908155412) (lf 53332555767885) (lf 53332555767885)) (node (lf 3260715) (lf 6936723444023752441864) (lf 3260715) (lf 3260715)))) (node (node (node (lf 882786900221427845) (lf 3375481) (lf 8560090967907697573900) (lf 882786900221427845)) (node (lf 88859811120685952419553314) (lf 864770301614358544) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 663561) (lf 864793388137316410) (lf 663561) (lf 663561)) (node (lf 8255266859) (lf 1098983323579875366) (lf 8255266859) (lf 8255266859))) (node (node (lf 3154255887) (lf 119859854393368) (lf 828753594659684388) (lf 3154255887)) (node (lf 1433647) (lf 864793387331960856) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 8265105228598277226574) (lf 1728595) (lf 1728595)) (node (lf 66528306077753) (lf 882810542942093372) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10182981046451145187346) (lf 100066497888310) (lf 9003056034351061729318) (lf 10182981046451145187346)) (node (lf 135802102669491) (lf 7822257242551085383708) (lf 135802102669491) (lf 135802102669491)) (node (lf 1108007568553853078) (lf 1044957718224109576) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17249018049) (lf 1044950575089516626) (lf 17249018049) (lf 17249018049))) (node (node (lf 121508719730837) (lf 1008923977362178134) (lf 7674737348549831868472) (lf 121508719730837)) (node (lf 516143) (lf 1008898681950797864) (lf 516143) (lf 516143)) (node (lf 1008927827197329564) (lf 936830092729516052) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3522871) (lf 909801896485978120) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13355901063) (lf 102265520676922) (lf 7453376395475658784780) (lf 13355901063)) (node (lf 8486322024707295297670) (lf 954842294161932304) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119860392116362) (lf 1116994970491748410) (lf 119860392116362) (lf 119860392116362)) (node (lf 2105577) (lf 1098971775352168490) (lf 2105577) (lf 2105577))) (node (node (lf 7600842263877932630150) (lf 927848736091652124) (lf 891810587452260388) (lf 7600842263877932630150)) (node (lf 26941189333009) (lf 119852807847960) (lf 26941189333009) (lf 26941189333009)) (node (lf 133605092909203) (lf 9150593984532266614870) (lf 133605092909203) (lf 133605092909203)) (node (lf 8389615723) (lf 1004413780731969604) (lf 8389615723) (lf 8389615723))) (node (node (lf 5838921751) (lf 1116999922454822970) (lf 846777889042399280) (lf 5838921751)) (node (lf 66524816023593) (lf 7896134290838605381660) (lf 66524816023593) (lf 66524816023593)) (node (lf 696345) (lf 860288693293219852) (lf 696345) (lf 696345)) (node (lf 3408145) (lf 6789032397843495747592) (lf 3408145) (lf 3408145))) (node (node (lf 1319055) (lf 702640708586242064) (lf 7674755365147364638780) (lf 1319055)) (node (lf 1153027620231151776) (lf 1008898683830009896) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 123709890896033) (lf 12818186276) (lf 123709890896033) (lf 123709890896033)) (node (lf 3260741) (lf 8560136001704948105224) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597573) (lf 3342675) (lf 666609713080860684) (lf 1597573)) (node (lf 6509830169) (lf 702640715028725776) (lf 9003002007648207601732) (lf 6509830169)) (node (lf 5839118407) (lf 1116988373153185838) (lf 5839118407) (lf 5839118407)) (node (lf 7047258181) (lf 120952655151140) (lf 7047258181) (lf 7047258181))) (node (node (lf 9597722763) (lf 954870333050617872) (lf 846758097833033748) (lf 9597722763)) (node (lf 57727649128457) (lf 85770228695064) (lf 57727649128457) (lf 57727649128457)) (node (lf 100949364644900102929432590) (lf 9150566950839874437184) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2007157) (lf 127550328922160) (lf 2007157) (lf 2007157))) (node (node (lf 114909770817673) (lf 92369916493864) (lf 1044949469739221028) (lf 114909770817673)) (node (lf 133602945163411) (lf 119855089664024) (lf 133602945163411) (lf 133602945163411)) (node (lf 5704818709) (lf 122604673597448) (lf 5704818709) (lf 5704818709)) (node (lf 1056831) (lf 1004418178912763974) (lf 1056831) (lf 1056831))) (node (node (lf 14698127515) (lf 113262784528460) (lf 1098989367538040880) (lf 14698127515)) (node (lf 138001260109979) (lf 783718699239850024) (lf 138001260109979) (lf 138001260109979)) (node (lf 9224371956933029675162) (lf 1044957718492545036) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3522847) (lf 801715503818375176) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409392645) (lf 3162467) (lf 8560054939110678544396) (lf 1409392645)) (node (lf 1466531) (lf 819734302119346192) (lf 1466531) (lf 1466531)) (node (lf 7047094343) (lf 7822284278442500816950) (lf 7047094343) (lf 7047094343)) (node (lf 16577781959) (lf 891817740720455718) (lf 16577781959) (lf 16577781959))) (node (node (lf 42333143965709) (lf 102265520603160) (lf 7748515297854340235284) (lf 42333143965709)) (node (lf 10994736874783047434250) (lf 95662612267032) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6510223439) (lf 981902372551442508) (lf 6510223439) (lf 6510223439)) (node (lf 16712130803) (lf 860290895269298232) (lf 16712130803) (lf 16712130803))) (node (node (lf 10403094675) (lf 95668451377198) (lf 7674674288259443916838) (lf 10403094675)) (node (lf 134153036513428) (lf 7084333436405832597532) (lf 134153036513428) (lf 134153036513428)) (node (lf 1098999269653364884) (lf 909801897895477256) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023615) (lf 1044946171204460618) (lf 2023615) (lf 2023615))) (node (node (lf 85837127663781805736280084) (lf 1117005970372755534) (lf 8560181060790966075442) (lf 85837127663781805736280084)) (node (lf 12953559227) (lf 837761897989619752) (lf 12953559227) (lf 12953559227)) (node (lf 53332555702301) (lf 846758100181942292) (lf 53332555702301) (lf 53332555702301)) (node (lf 3506479) (lf 9002758780282980319240) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2617368583) (lf 3219847) (lf 7674674273965792755724) (lf 2617368583)) (node (lf 96218610196615) (lf 1008885487811264528) (lf 96218610196615) (lf 96218610196615)) (node (lf 50033081294923) (lf 864793391358541882) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449960495) (lf 1004400584847409194) (lf 7449960495) (lf 7449960495))) (node (node (lf 3154239495) (lf 136352529055768) (lf 1044926379994693668) (lf 3154239495)) (node (lf 25841409253391) (lf 102262903357464) (lf 25841409253391) (lf 25841409253391)) (node (lf 102158438020456222141603906) (lf 9150566958536455831630) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 136905775554793) (lf 909830485197799484) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10537312403) (lf 102265520750650) (lf 6936804527508742930474) (lf 10537312403)) (node (lf 9076653869361651925158) (lf 7822284264148849655836) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120885333) (lf 1099000913752653832) (lf 8120885333) (lf 8120885333)) (node (lf 3162371) (lf 1098993765584724050) (lf 3162371) (lf 3162371))) (node (node (lf 8117414157133615939732) (lf 117660831416406) (lf 9002920936257845018680) (lf 8117414157133615939732)) (node (lf 1564847) (lf 9150512894450206359592) (lf 1564847) (lf 1564847)) (node (lf 1826911) (lf 1004418175557320724) (lf 1826911) (lf 1826911)) (node (lf 3391803) (lf 7305712368694143107080) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1677860873) (lf 734172510832263184) (lf 7674755338759085572108) (lf 1677860873)) (node (lf 22542605918217) (lf 8265123208911926280208) (lf 22542605918217) (lf 22542605918217)) (node (lf 51132458688581) (lf 981890277923455040) (lf 51132458688581) (lf 51132458688581)) (node (lf 1990771) (lf 103360468844592) (lf 1990771) (lf 1990771))) (node (node (lf 26939175854089) (lf 981891931620196380) (lf 936849882931986468) (lf 26939175854089)) (node (lf 1369129474381430824) (lf 954876376337989656) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 8929206032956583854226) (lf 1008926171620704346) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846315739) (lf 945863686705791044) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429642887) (lf 107215269232704) (lf 1044936275599491120) (lf 14429642887)) (node (lf 11511308769138242289688) (lf 8043735265026314502172) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 8120967193) (lf 882782499154460684) (lf 8120967193) (lf 8120967193)) (node (lf 3277077) (lf 7453115184498247565320) (lf 3277077) (lf 3277077))) (node (node (lf 1269903) (lf 837748699420622864) (lf 8560226102284798001212) (lf 1269903)) (node (lf 581699) (lf 7822239238048180518958) (lf 581699) (lf 581699)) (node (lf 1153045214564843680) (lf 105015977410596) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3244363) (lf 7674728314962298044424) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1597575) (lf 3473755) (lf 7674512144379207122956) (lf 1597575)) (node (lf 10805813393) (lf 7822176171160722800656) (lf 8560226107782356140102) (lf 10805813393)) (node (lf 118211393151111) (lf 9150512897748741242926) (lf 118211393151111) (lf 118211393151111)) (node (lf 6778560549) (lf 134153237332004) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476787339) (lf 1008913528579162128) (lf 936830091722620948) (lf 11476787339)) (node (lf 128104447402121) (lf 864783491727163416) (lf 128104447402121) (lf 128104447402121)) (node (lf 113813078204559) (lf 1116998269026631744) (lf 113813078204559) (lf 113813078204559)) (node (lf 13724918087124272316500) (lf 860290894866645042) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 936836693155233932) (lf 878307492130979886) (lf 828753594659766310) (lf 936836693155233932)) (node (lf 12416606357) (lf 6420223628153316507676) (lf 12416606357) (lf 12416606357)) (node (lf 121510330785989) (lf 74773166424072) (lf 121510330785989) (lf 121510330785989)) (node (lf 115457138689183988937637950) (lf 1044943972181205062) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698111115) (lf 117660831105100) (lf 1098992666072973360) (lf 14698111115)) (node (lf 9224227824150620029082) (lf 9150368779262130241576) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555817045) (lf 81370236092436) (lf 53332555817045) (lf 53332555817045)) (node (lf 3260709) (lf 891787497707962376) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630683653) (lf 3211625) (lf 909804095509233676) (lf 4630683653)) (node (lf 10773348921001831055364) (lf 837748700628860944) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7047012361) (lf 927841584031563830) (lf 7047012361) (lf 7047012361)) (node (lf 1908841) (lf 1004413778718703654) (lf 1908841) (lf 1908841))) (node (node (lf 9887797112474035109892) (lf 5100560408) (lf 8560181044298291658772) (lf 9887797112474035109892)) (node (lf 12550758539) (lf 981880382318559256) (lf 12550758539) (lf 12550758539)) (node (lf 5436448785) (lf 1117012562409111628) (lf 5436448785) (lf 5436448785)) (node (lf 16577880279) (lf 1004411580903374904) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161207443) (lf 864791194952532022) (lf 7453331373773036159014) (lf 14161207443)) (node (lf 31339772796951) (lf 783712105391308828) (lf 31339772796951) (lf 31339772796951)) (node (lf 1761367) (lf 1004417075240370184) (lf 1761367) (lf 1761367)) (node (lf 8658067577) (lf 990906280049344592) (lf 8658067577) (lf 8658067577))) (node (node (lf 86322065875085) (lf 981901280086278228) (lf 7231970454783723536440) (lf 86322065875085)) (node (lf 1581245) (lf 7896071247040891846696) (lf 1581245) (lf 1581245)) (node (lf 68725718556701) (lf 1004410478975811604) (lf 68725718556701) (lf 68725718556701)) (node (lf 3195187) (lf 7305676339897124077576) (lf 3195187) (lf 3195187)))) (node (node (node (lf 79187223900077411688054791) (lf 3473789) (lf 7674692288364302270476) (lf 79187223900077411688054791)) (node (lf 127004935774343) (lf 7896134284241535614992) (lf 127004935774343) (lf 127004935774343)) (node (lf 58829979639883) (lf 9150539925943575281722) (lf 58829979639883) (lf 58829979639883)) (node (lf 1958095) (lf 1004410480452206634) (lf 1958095) (lf 1958095))) (node (node (lf 9731956871) (lf 783715955829489692) (lf 97859890708516) (lf 9731956871)) (node (lf 91277957943849737030778894) (lf 963875879145439256) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 102158438020456222074355730) (lf 8265105231896812109908) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 141303956283577) (lf 1044938474623066172) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14295408773) (lf 954870335869190202) (lf 7305793452179133595690) (lf 14295408773)) (node (lf 1515577) (lf 864776898684125212) (lf 1515577) (lf 1515577)) (node (lf 6510272537) (lf 76972189581324) (lf 6510272537) (lf 6510272537)) (node (lf 3293443) (lf 1098999268176199772) (lf 3293443) (lf 3293443))) (node (node (lf 270363) (lf 119857707188314) (lf 7453367414664683094076) (lf 270363)) (node (lf 96716463925156082222497824) (lf 954855488301465640) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 778319) (lf 1044916484390510612) (lf 778319) (lf 778319)) (node (lf 3350935) (lf 7674674271766769500168) (lf 3350935) (lf 3350935)))) (node (node (node (lf 92918464454789) (lf 878297594512916496) (lf 8560226075896518934540) (lf 92918464454789)) (node (lf 57727649128487) (lf 1116971880747565072) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535388872717) (lf 7822347334334842257472) (lf 44535388872717) (lf 44535388872717)) (node (lf 8255332435) (lf 108858027065392) (lf 8255332435) (lf 8255332435))) (node (node (lf 44533509398541) (lf 1116999920441557020) (lf 936852081955274788) (lf 44533509398541)) (node (lf 32439284424723) (lf 1117005965339246616) (lf 32439284424723) (lf 32439284424723)) (node (lf 5704933445) (lf 105013293342740) (lf 5704933445) (lf 5704933445)) (node (lf 68727732084829) (lf 990899676537126980) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1677893641) (lf 954870336271843392) (lf 936852081955274800) (lf 1677893641)) (node (lf 12953526441) (lf 8043744272225569259548) (lf 12953526441) (lf 12953526441)) (node (lf 104576584825608357357961290) (lf 1004411577950584844) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3424537) (lf 6124985639985762959368) (lf 3424537) (lf 3424537))) (node (node (lf 1564823) (lf 954842291477086224) (lf 7674737355146901635140) (lf 1564823)) (node (lf 1630403) (lf 7822257252446690033710) (lf 1630403) (lf 1630403)) (node (lf 827459) (lf 122608700391460) (lf 827459) (lf 827459)) (node (lf 3391821) (lf 7674737322161552801800) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 155655) (lf 3457359) (lf 9002920909869565952008) (lf 155655)) (node (lf 1318945) (lf 79173158895632) (lf 8117477227315245695044) (lf 1318945)) (node (lf 6778626117) (lf 7896071250339426730030) (lf 6778626117) (lf 6778626117)) (node (lf 1990887) (lf 111057050353700) (lf 1990887) (lf 1990887))) (node (node (lf 92368641532038) (lf 864780748316999696) (lf 747678904554389524) (lf 92368641532038)) (node (lf 26940786647049) (lf 864776894657298456) (lf 26940786647049) (lf 26940786647049)) (node (lf 12249052440094493458444) (lf 9150539929242110165056) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16443662515) (lf 114355585286192) (lf 16443662515) (lf 16443662515))) (node (node (lf 82209907429036952849072136) (lf 864783498371137576) (lf 990899676335603748) (lf 82209907429036952849072136)) (node (lf 12550856883) (lf 116556554731544) (lf 12550856883) (lf 12550856883)) (node (lf 64327135158341) (lf 860264503768612872) (lf 64327135158341) (lf 64327135158341)) (node (lf 14020102025499227422780) (lf 1098986074036666436) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 3959660571) (lf 1008913531800387648) (lf 936856480001851440) (lf 3959660571)) (node (lf 1531963) (lf 981870488995971100) (lf 1531963) (lf 1531963)) (node (lf 121510733439131) (lf 945860934504169484) (lf 121510733439131) (lf 121510733439131)) (node (lf 3490077) (lf 7305577260705321746440) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597587) (lf 3318163) (lf 909804095509135372) (lf 1597587)) (node (lf 15101075617) (lf 6862972500923845558288) (lf 8560280153176907939914) (lf 15101075617)) (node (lf 1035945575395639430) (lf 8265123225404600696878) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6912794663) (lf 1004400584578973734) (lf 6912794663) (lf 6912794663))) (node (node (lf 7453250302387237781643) (lf 89620666875928) (lf 7748434233061047418900) (lf 7453250302387237781643)) (node (lf 1044936279962468488) (lf 981877083783626776) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8781650092566125297806) (lf 1117005965339246668) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16443662549) (lf 1004411580500721714) (lf 16443662549) (lf 16443662549))) (node (node (lf 1812111379) (lf 954858789453594670) (lf 990883183661023270) (lf 1812111379)) (node (lf 12685090965) (lf 7822176177757792567324) (lf 12685090965) (lf 12685090965)) (node (lf 134704470319253) (lf 846751503112175624) (lf 134704470319253) (lf 134704470319253)) (node (lf 2105535) (lf 1004417079669555274) (lf 2105535) (lf 2105535))) (node (node (lf 18143888187405) (lf 136352529055820) (lf 7748479285549995622450) (lf 18143888187405)) (node (lf 68723839311931) (lf 9150404808059149271080) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718605901) (lf 105013292957716) (lf 68725718605901) (lf 68725718605901)) (node (lf 3162411) (lf 1098953083654012936) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10000375941) (lf 3309941) (lf 6936777489418304241676) (lf 10000375941)) (node (lf 56628540203047) (lf 7822284257551779889168) (lf 56628540203047) (lf 56628540203047)) (node (lf 565257) (lf 8265105215404137693238) (lf 565257) (lf 565257)) (node (lf 16712016041) (lf 990883183862710310) (lf 16712016041) (lf 16712016041))) (node (node (lf 10537246853) (lf 116561319460888) (lf 9003001981259928535060) (lf 10537246853)) (node (lf 1400973) (lf 100060658843672) (lf 1400973) (lf 1400973)) (node (lf 14027448465) (lf 7896161339924160348238) (lf 14027448465) (lf 14027448465)) (node (lf 2039929) (lf 1044940129259290680) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 1008913531129298998) (lf 8560181054193896308774) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 9150404801462079504412) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108007568553951430) (lf 1004423672310235144) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8657838145) (lf 990907379560972370) (lf 8657838145) (lf 8657838145))) (node (node (lf 121506840682637) (lf 116561319788628) (lf 7453367412465659838520) (lf 121506840682637)) (node (lf 532543) (lf 954855485617045544) (lf 532543) (lf 532543)) (node (lf 121510733455517) (lf 909808494965243924) (lf 121510733455517) (lf 121510733455517)) (node (lf 3359031) (lf 846751500763267080) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208351879) (lf 3506559) (lf 8117450174931155845132) (lf 11208351879)) (node (lf 8486322024707362447522) (lf 7896161305839299887120) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 119860593516738) (lf 8265123232001670463546) (lf 119860593516738) (lf 119860593516738)) (node (lf 1958121) (lf 1004423674591936554) (lf 1958121) (lf 1958121))) (node (node (lf 11745222791) (lf 89620667269148) (lf 114354578391076) (lf 11745222791)) (node (lf 1071961176664227982) (lf 113254932774936) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 120410819158163) (lf 1117009264142909524) (lf 120410819158163) (lf 120410819158163)) (node (lf 1153058410315284664) (lf 1004411581708681284) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5838675991) (lf 1008908582051905594) (lf 882803388063301680) (lf 5838675991)) (node (lf 66524279136297) (lf 1008892084881031196) (lf 66524279136297) (lf 66524279136297)) (node (lf 8120967253) (lf 105012756086796) (lf 8120967253) (lf 8120967253)) (node (lf 3178765) (lf 5460866824533992112136) (lf 3178765) (lf 3178765))) (node (node (lf 86441664369572614215221262) (lf 123158389555296) (lf 9002893916859104002108) (lf 86441664369572614215221262)) (node (lf 869299194305118368) (lf 9150566937645734903848) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1843297) (lf 122606686879780) (lf 1843297) (lf 1843297)) (node (lf 3522881) (lf 7305757404690416893960) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138821) (lf 3227987) (lf 8560235080896750436360) (lf 1138821)) (node (lf 6509830173) (lf 702640711807500304) (lf 9002947964452679057476) (lf 6509830173)) (node (lf 116561454579844) (lf 864786794288775214) (lf 116561454579844) (lf 116561454579844)) (node (lf 1990819) (lf 115455096930340) (lf 1990819) (lf 1990819))) (node (node (lf 5033271307) (lf 927831143100301328) (lf 8560036929110215540756) (lf 5033271307)) (node (lf 57727112224777) (lf 963856087935844376) (lf 57727112224777) (lf 57727112224777)) (node (lf 61028197556295) (lf 9150548936441364922432) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846315699) (lf 120952655151152) (lf 16846315699) (lf 16846315699))) (node (node (lf 88520417976457) (lf 981877088682983464) (lf 1044943972181000228) (lf 88520417976457)) (node (lf 16308986035) (lf 117656066375704) (lf 16308986035) (lf 16308986035)) (node (lf 7852499029) (lf 666607518017028104) (lf 7852499029) (lf 7852499029)) (node (lf 1056887) (lf 936857586962661446) (lf 1056887) (lf 1056887))) (node (node (lf 10537361555) (lf 105561438314560) (lf 1044943972181000240) (lf 10537361555)) (node (lf 94905178124558541550600218) (lf 6715398561528040243240) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138003407855819) (lf 1004423672578670604) (lf 138003407855819) (lf 138003407855819)) (node (lf 3440927) (lf 747672307484622856) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409359877) (lf 3490145) (lf 747674507178983436) (lf 1409359877)) (node (lf 417827) (lf 8264925050528321617936) (lf 417827) (lf 417827)) (node (lf 7047012421) (lf 7084387493895012302902) (lf 7047012421) (lf 7047012421)) (node (lf 15638257831) (lf 882810541465698342) (lf 15638257831) (lf 15638257831))) (node (node (lf 42333143932939) (lf 107214061027352) (lf 7748479269057321205780) (lf 42333143932939)) (node (lf 32438747488267) (lf 819750793317302296) (lf 32438747488267) (lf 32438747488267)) (node (lf 5436465229) (lf 1008922871206674508) (lf 5436465229) (lf 5436465229)) (node (lf 8121147479) (lf 990889780932476978) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570256915) (lf 1008913530592428078) (lf 6936804525309719674918) (lf 5570256915)) (node (lf 103366442500244) (lf 9150341751067296202780) (lf 103366442500244) (lf 103366442500244)) (node (lf 134704470204565) (lf 891817738707189768) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056383) (lf 990902975072010314) (lf 2056383) (lf 2056383))) (node (node (lf 51131384569877) (lf 963883583041880142) (lf 9002893911361545863218) (lf 51131384569877)) (node (lf 1423205656265465914) (lf 7822257249148155150376) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 68725987057749) (lf 1004400583371014164) (lf 68725987057749) (lf 68725987057749)) (node (lf 3309867) (lf 7231871349203642138632) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1105927) (lf 3408249) (lf 6936804511016068513804) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 927820693310636048) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047094281) (lf 7822284280641524072506) (lf 7047094281) (lf 7047094281)) (node (lf 7181262891) (lf 1099000915765919782) (lf 7181262891) (lf 7181262891))) (node (node (lf 5301739535) (lf 123156241842200) (lf 846767993437601828) (lf 5301739535)) (node (lf 26941189349415) (lf 102259682131992) (lf 26941189349415) (lf 26941189349415)) (node (lf 50033618231379) (lf 9150548944137946316878) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121131065) (lf 882808887433527356) (lf 8121131065) (lf 8121131065))) (node (node (lf 10182981044251920580612) (lf 107214598537270) (lf 846770192460939306) (lf 10182981044251920580612)) (node (lf 101717107859607) (lf 8264979100320919928860) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 1098953083654234120) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105569) (lf 1044950569250971730) (lf 2105569) (lf 2105569))) (node (node (lf 121508719730829) (lf 1117010366271782998) (lf 8117459206319666413624) (lf 121508719730829)) (node (lf 1581247) (lf 1116985074618302504) (lf 1581247) (lf 1581247)) (node (lf 123160135155868) (lf 1004417076045676564) (lf 123160135155868) (lf 123160135155868)) (node (lf 3211577) (lf 936823494652854280) (lf 3211577) (lf 3211577)))) (node (node (node (lf 13356032135) (lf 107215269134371) (lf 7674737324360576057356) (lf 13356032135)) (node (lf 1384489) (lf 8043744265628499492880) (lf 1384489) (lf 1384489)) (node (lf 44535388921925) (lf 927847081589702720) (lf 44535388921925) (lf 44535388921925)) (node (lf 1908945) (lf 105015306240048) (lf 1908945) (lf 1908945))) (node (node (lf 1187857) (lf 954870333855924252) (lf 846777889042399268) (lf 1187857)) (node (lf 35737416622097) (lf 123151745384472) (lf 35737416622097) (lf 35737416622097)) (node (lf 8929206034056162730178) (lf 1008923972597448790) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8389615707) (lf 936856487451033668) (lf 8389615707) (lf 8389615707))) (node (node (lf 12282159251) (lf 102265521143866) (lf 882806686598234160) (lf 12282159251)) (node (lf 66524816023577) (lf 8043708243428550230044) (lf 66524816023577) (lf 66524816023577)) (node (lf 8120868889) (lf 860290892316508172) (lf 8120868889) (lf 8120868889)) (node (lf 3457297) (lf 6936606350433440595976) (lf 3457297) (lf 3457297))) (node (node (lf 1564833) (lf 756683904919994384) (lf 7748542341442337062972) (lf 1564833)) (node (lf 1153027620231119008) (lf 1116985074887098408) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1153045214564942032) (lf 6375735332) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3293509) (lf 9002857859474782650376) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 666609713886167052) (lf 1138823)) (node (lf 4362346513) (lf 6420223621556246741008) (lf 9003056050843736145988) (lf 4362346513)) (node (lf 5302181895) (lf 95665833738286) (lf 5302181895) (lf 5302181895)) (node (lf 7047258149) (lf 122610311200804) (lf 7047258149) (lf 7047258149))) (node (node (lf 10403029131) (lf 963877532305375248) (lf 882786895388868628) (lf 10403029131)) (node (lf 57728185999369) (lf 783718697226534936) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912858300615) (lf 981890280205271104) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727597867093) (lf 134153237332016) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 720655664502898824) (lf 819750800632234030) (lf 1099005860212703268) (lf 720655664502898824)) (node (lf 133603213598867) (lf 1117015860944044056) (lf 133603213598867) (lf 133603213598867)) (node (lf 7852433429) (lf 860278797419986952) (lf 7852433429) (lf 7852433429)) (node (lf 1007727) (lf 990900776048754758) (lf 1007727) (lf 1007727))) (node (node (lf 12550627475) (lf 116553870311459) (lf 945870276460675120) (lf 12550627475)) (node (lf 138001260044443) (lf 7600842277067709333544) (lf 138001260044443) (lf 138001260044443)) (node (lf 9224371956933029609626) (lf 1098983321835044876) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178789) (lf 828737101985251336) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483134469) (lf 3260771) (lf 828739301008605196) (lf 2483134469)) (node (lf 1315073083908046852) (lf 8264961079325340647440) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 5436399625) (lf 8265006136212335362102) (lf 5436399625) (lf 5436399625)) (node (lf 16577781927) (lf 891803992060379174) (lf 16577781927) (lf 16577781927))) (node (node (lf 42333143932933) (lf 107214866432024) (lf 8117450179329202356244) (lf 42333143932933)) (node (lf 10994736881380117200906) (lf 927837185984806936) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5436465169) (lf 1008923970718318668) (lf 5436465169) (lf 5436465169)) (node (lf 16712130791) (lf 882810542673657912) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013707411) (lf 107214061666350) (lf 8560118003799113007142) (lf 12013707411)) (node (lf 134153036562580) (lf 783712102170083356) (lf 134153036562580) (lf 134153036562580)) (node (lf 1098995421161226388) (lf 1004413776705437704) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1958111) (lf 1044957722653294666) (lf 1958111) (lf 1958111))) (node (node (lf 85837127663781805736280076) (lf 113260637421646) (lf 9002902918560800620594) (lf 85837127663781805736280076)) (node (lf 1548475) (lf 864783492532666408) (lf 1548475) (lf 1548475)) (node (lf 68725987057693) (lf 1004406080929234964) (lf 68725987057693) (lf 68725987057693)) (node (lf 3244337) (lf 765686706665242632) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2617434119) (lf 3375485) (lf 7231970430594467725324) (lf 2617434119)) (node (lf 127005338443943) (lf 1116971880478769168) (lf 127005338443943) (lf 127005338443943)) (node (lf 58829174317131) (lf 1116994970222952506) (lf 58829174317131) (lf 58829174317131)) (node (lf 7449927727) (lf 860288695306485802) (lf 7449927727) (lf 7449927727))) (node (node (lf 5301723143) (lf 10939760664) (lf 1098969576328445988) (lf 5301723143)) (node (lf 61026049810471) (lf 105558217064472) (lf 61026049810471) (lf 61026049810471)) (node (lf 102157552558725185994768402) (lf 981897976786665550) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 136905775554745) (lf 936853738470637628) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14295408787) (lf 927843788759089210) (lf 7231970447087142141994) (lf 14295408787)) (node (lf 9076653869361651925142) (lf 8043645193033766928412) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5839167513) (lf 860268902083624972) (lf 5839167513) (lf 5839167513)) (node (lf 3219847) (lf 1099000918718709842) (lf 3219847) (lf 3219847))) (node (node (lf 8117414157133615939724) (lf 1008926174237950042) (lf 8560226100085774745656) (lf 8117414157133615939724)) (node (lf 1581121) (lf 7896161319033439420456) (lf 1581121) (lf 1581121)) (node (lf 794719) (lf 990873288258060308) (lf 794719) (lf 794719)) (node (lf 3506491) (lf 8560090965708674318344) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2751602697) (lf 878287698908119056) (lf 8117477196528920117260) (lf 2751602697)) (node (lf 57727112241189) (lf 9150566924451595370512) (lf 57727112241189) (lf 57727112241189)) (node (lf 42336231399437) (lf 1008911876090331200) (lf 42336231399437) (lf 42336231399437)) (node (lf 7852679251) (lf 107764957872176) (lf 7852679251) (lf 7852679251))) (node (node (lf 26939175837705) (lf 1008895937198424092) (lf 1044936275599491108) (lf 26939175837705)) (node (lf 1369121227842846736) (lf 963883575726948376) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 8929206034056095482002) (lf 1117012562677792858) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315707) (lf 945863680263340100) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429905047) (lf 927847087293972544) (lf 882808885621522480) (lf 14429905047)) (node (lf 12953526455) (lf 8265096193911231774748) (lf 12953526455) (lf 12953526455)) (node (lf 991257) (lf 1004410478438940684) (lf 991257) (lf 991257)) (node (lf 3293461) (lf 8117197971152999383048) (lf 3293461) (lf 3293461))) (node (node (lf 1564827) (lf 864770297587499024) (lf 9002947960054632546364) (lf 1564827)) (node (lf 614467) (lf 8264961095818015064110) (lf 614467) (lf 614467)) (node (lf 843877) (lf 103360468844580) (lf 843877) (lf 843877)) (node (lf 3260747) (lf 8560172030501967134728) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1204363) (lf 3490139) (lf 8117234002149041668108) (lf 1204363)) (node (lf 12953329821) (lf 7895963147455695224848) (lf 8560235114981610897478) (lf 12953329821)) (node (lf 127008023044231) (lf 8265096203806836424750) (lf 127008023044231) (lf 127008023044231)) (node (lf 1892455) (lf 134148203995172) (lf 1892455) (lf 1892455))) (node (node (lf 13624270987) (lf 1116982327450206224) (lf 990873288056373268) (lf 13624270987)) (node (lf 128105521160329) (lf 92364077334552) (lf 128105521160329) (lf 128105521160329)) (node (lf 131405532717199) (lf 954876376337989708) (lf 131405532717199) (lf 131405532717199)) (node (lf 13724936101522781798484) (lf 882810542271004722) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 936836693155233928) (lf 95668450983982) (lf 846767993437683750) (lf 936836693155233928)) (node (lf 16443187379) (lf 6715371533333206204444) (lf 16443187379) (lf 16443187379)) (node (lf 134705007206611) (lf 860285394489851912) (lf 134705007206611) (lf 134705007206611)) (node (lf 2105595) (lf 1044957722384859206) (lf 2105595) (lf 2105595))) (node (node (lf 14698373275) (lf 119857706909772) (lf 6936804531906789441586) (lf 14698373275)) (node (lf 9224227824150619963546) (lf 783718702461075496) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332555817037) (lf 122605478903828) (lf 53332555817037) (lf 53332555817037)) (node (lf 3309861) (lf 909801896485879816) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630814725) (lf 3285391) (lf 936825693676109836) (lf 4630814725)) (node (lf 1315106069256880132) (lf 8264979093723850162192) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 663621) (lf 1008906378532192310) (lf 663621) (lf 663621)) (node (lf 13282196222757368004648) (lf 936853736994242598) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 9731940491) (lf 10939367448) (lf 8117504222524730900500) (lf 9731940491)) (node (lf 102816082649227) (lf 1008901980485435416) (lf 102816082649227) (lf 102816082649227)) (node (lf 53331750395921) (lf 119855089664076) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577880247) (lf 909832140437930040) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013756563) (lf 878307492667850806) (lf 7674692302657953431590) (lf 12013756563)) (node (lf 30239992635415) (lf 7084369465202851627036) (lf 30239992635415) (lf 30239992635415)) (node (lf 5839151175) (lf 945860934235734024) (lf 5839151175) (lf 5839151175)) (node (lf 8658067553) (lf 1004423677142073424) (lf 8658067553) (lf 8658067553))) (node (node (lf 121506572230805) (lf 1008922875703066708) (lf 7453331383668640809016) (lf 121506572230805)) (node (lf 12953559197) (lf 8265006128515753967656) (lf 12953559197) (lf 12953559197)) (node (lf 68725718491165) (lf 891817739512496148) (lf 68725718491165) (lf 68725718491165)) (node (lf 3227955) (lf 8560054936911655288840) (lf 3227955) (lf 3227955)))) (node (node (node (lf 9597689991) (lf 3506557) (lf 7748479264659274694668) (lf 9597689991)) (node (lf 100617059360903) (lf 8043708236831480463376) (lf 100617059360903) (lf 100617059360903)) (node (lf 99739700883462732043010058) (lf 954865383906115642) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1958063) (lf 1004411579963850794) (lf 1958063) (lf 1958063))) (node (node (lf 11745239183) (lf 819744752848519196) (lf 101158828245028) (lf 11745239183)) (node (lf 96218744414351) (lf 981890277923356696) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410953392339) (lf 9150548947436481200212) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641238713) (lf 1098983325056270396) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 954848892909928580) (lf 963872585778118714) (lf 8560172049193664806954) (lf 954848892909928580)) (node (lf 35737953558569) (lf 927827290380402716) (lf 35737953558569) (lf 35737953558569)) (node (lf 991319) (lf 860278797688422412) (lf 991319) (lf 991319)) (node (lf 3326211) (lf 1098999263142862940) (lf 3326211) (lf 3326211))) (node (node (lf 778273) (lf 119859854671962) (lf 7674728343549600366652) (lf 778273)) (node (lf 96718788228421268288241712) (lf 8265105207707556298792) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1843423) (lf 1044957719029415956) (lf 1843423) (lf 1843423)) (node (lf 3375425) (lf 8117396129536604045320) (lf 3375425) (lf 3375425)))) (node (node (node (lf 756683911430455428) (lf 819744752043212816) (lf 9002947933666353479692) (lf 756683911430455428)) (node (lf 31338833174537) (lf 756690501989793816) (lf 31338833174537) (lf 31338833174537)) (node (lf 51132727140365) (lf 8043708263219759530048) (lf 51132727140365) (lf 51132727140365)) (node (lf 7718199347) (lf 122608834625584) (lf 7718199347) (lf 7718199347))) (node (node (lf 44533509398537) (lf 89620667662364) (lf 990895278289027108) (lf 44533509398537)) (node (lf 63225878470707) (lf 113258019799064) (lf 63225878470707) (lf 63225878470707)) (node (lf 7852433491) (lf 105014501302310) (lf 7852433491) (lf 7852433491)) (node (lf 68727329235005) (lf 1004423676336767044) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3825410069) (lf 963877535526600768) (lf 990895278289027120) (lf 3825410069)) (node (lf 16711688377) (lf 8265105201110486532124) (lf 16711688377) (lf 16711688377)) (node (lf 104575551798932480008470554) (lf 909804096918732812) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3375389) (lf 666607514862911496) (lf 3375389) (lf 3375389))) (node (node (lf 1826967) (lf 963849490866044944) (lf 8560181070686570725444) (lf 1826967)) (node (lf 1663171) (lf 8264979110216524578862) (lf 1663171) (lf 1663171)) (node (lf 876647) (lf 108864469516324) (lf 876647) (lf 876647)) (node (lf 3457357) (lf 7748524298456525225992) (lf 3457357) (lf 3457357)))))))
set_option maxRecDepth 524288 in
private def p31571 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eda3e7c8550f9d1e4e42987928eab214c3aa480d90a6203238ec8690e3920d6433871c8f2b218c38e4605906e18123c9c8350c091e4641d86048f1f20e430241e78f26079a3c5c79103cd1d963ca81e68ec31e3c0f3475f8f16079a049c765012501763b0805c80171d7c005475d8eba002a3acc75900151d563aa800aa5cb012c2958410871b0f241c6438f87920e3a248c5dd092112562ee849488bf0fdc22f446387ee118a26dc3f909b5405628a9014881f0fec20743ef844e0fba961c2312585430e1fd90c2a5c708cc5d352c588024b1293ec74724f94ac632792b0a51f0ffc94752918d224a42940c3ff250149ae1f9926a881b0884206528b87fe4a2a0edc3fb03b502261ea808885c70f5417142e987aa0ba2255c5e5095516462f0859088230fec208440b87f6102a234c3ff08d1119e1ff8466894b179425244a38bca128a254c5e509510d561e9835486b30f4c1ac435b87a60d6a1d0c3d107410e6e1e8839a87330f441cc426b846209aa133c23104cd09b6118826c89ef100427b44f1880213c2132c23104c9109e1fe84268a9f178c2a7454d8bc615322a5c5e30a950d4e1e9835286af0f4c1ab523d81c648f218cc23506310b0611982c0884b0ff4212442187fa1082211c3fd084511ae1ff846a88db0ffc23644f5880213d22a3c5e30a8d15262f1854887d30f3c1f443eb879e0faa1f3c3cf07cd17ce2ef85f28b3317842cc45958bc216522c9c5e10b25165e2f085968be3177c2f845ef8bbe17ba214c3fd085113be20084eea4c7178c931527187a649c2970c04924a14976118925ca5bf012c40852dd8cbe19ca96dc8430d391df6428877c85cb0994135863305c91f2642887c8a5af4b5c34e52d985720e6296bc7ef108d10a60378639085145fe07380e30051410684f917f0356410296ac4ff0a2e144c85a44f3880213ca969c3d501be0222968c20d074a061c0da47898fd21e22207c045081d4b3e31786488aab15bc2b385551615484632d86109fd73fac9088a9d06c62a62908c36f06d22e827f5c37106ce0db45624f83818a07627b3cf831fd606bc0d88f669fd73e240d58f769f073e0c7b781ad1fd52b2e85d8501242113ce34884f286cb0d9456552cd88020fec29b52cb832203040e844f3828613ca631cc8f074a318a964caf1016a2812963cae3074a2b4a5d3c3ff0c210e761e8839c86cb0d941b58361174d0d965e0836518712b2e5658aab06be2b8a962c13909e94b0e031826a89df17842f184eea58318dc319873aa57f0ae41cd4303845e0c0a95ec2310c5e099a95dc0cd05b50e7e1e8839ea573064c0eb52b7843a031408e42e787aa0b9a95ac3cf043e0f9a903c2e30cc7198c3085093845a023415b43ef8ea60fba81bc47f08fa11cc9034f6d9eda3f1407c90369edb03f407f8f6ca123424c0be8fc49f733ee40be9090a5671ca438f86e8a56308b404882b68fdf209c3f752af825600ec2859265255b1e340a74777904e1dda955c7f10ef31f743bc52a98c0e1bea921c63924854a9e397872b0e5209841ad81fb05d14a961e78753044e0faa951c753044e0fb2950c74107c14a7e11183eca45b0314060922d00ce00a294ec7a70f2d4a6e1fe85e50bc610a22fac7530be91b8636c86e10e754a660be8517029d4a5e04882b48f770aec236412190a61eea08dc12103da046a2fac5df044e17d294ac28704f64342949d0e304ea4482948c14309ed0d161e58344a4fb0f1c93e43158052491c18a8356a51f026c23447b190ca1ec23c0c85b0f014a36873912504ea3f3a134c23104d14a2e04d846aa48708c4921528988d6119c01092878dea1842942c3cf07dd4a0e0c48580894f179407584a6a503026c236527f8fca20be418882ea4fb086c1f2440d8bbe17242f941db809610320ecc1d903d2076a11ec61704791d8e3cc88550ec549ee0888082a4f304440645277851208ea11fc229006e08fa93ac1a102a149ce114823ea4e31b140bb8356a4df005c007926d82220202935c619007a146c20452698cda199c39d52678a1604ac0a852658c3608fa931c6c502ee152a930c1510f1b1e743bac83f0ee91b6e0f3881910b61e3236ac6d50db61cea044c65f05cd021e044800d010d497e2ef85f4a4b70ffc92d525d8c5e0a6c1a7806b04d5496e052846aa4b304d40998204894f1994253525787aa0b92929c5e50cca12aa916c1bd038a030410281330462032401481bd038a48b241ec5e5094d1fce42987f2800b00140008623049d1f0600280030f811ffe42087fe90230fec92947a790a61e9a3adc75b10211d5e3ab883c8f830e2433c83048f7b1d6c3e047a58f4a21543de525590aa1e92929c52f08210b861ea82e0a4a30fec206524f8f4a21543d447a390a61e8a926c7bf0f57212c3d5524b905a1dbe420876ea49305c40ba8028a48f05cc0b7802887db0f3c1f65245819a0bbc083524380de09aa920c7d310ca215a1f1c3c707c548fe03d807d005148f6393872305760b9291dc5690ace1544586523983d607cc0eb523795e233042ae8cb8a46b07b40fa81d6847708a411d43138462181c189826ca4671c9c38f8193073948c625d84bd095e2982917c067245b01ac10250c38092104280ac4fd0a1a430a7b4cf69245a00b40189014a45b3da47bd80371ecd3da6017803500763da2915c21b07c1) (ReplayFast.packedGroup 6 0x4fe60f98598a6c703649b153f7905e1f742f481dd0b011d8e3b1823a81bb036c06e8028a7eb1d2c97453f3a5ea0f929f8c1870de20e329f7c6c306b54fb639f85a10bd14f6e2cf84550962488a1e0c3c107d90e0e111838327b54fae2db81b6a7d316fc98c53d1a7a233e29f3c69506694f9658d931915a54f8e11183e6a7c30a2c87453df8b6e4c629eec37f27b71d34942531987524c629ecd3d927b643dc1439174a7b70a5414790dea7b33f147f082891f2d4f5e378930ca7ab0c341ce53d3a49215329e8c57716314f3e1b481650d620d1a1f3c3bd07cd4f362b1856f19b94f2e9e58b170abe2c2a9e5c5610aee33b29e4c5710aca2c129e3c5730ae22a4a9dfc573277d4f162ac8aa4a78705dc2a753c187524c329dfc571277b156458653b58ea24ed20a0c575246d04f60a0813d0409139e27385ce970f16cc2da859f170d4eee26f8546a7734ee42d985b715114ee657985b515294ede0ad81d0a76b088c1de83eca767003c00b8084a76308842e485f0a75f4ebc53c84b114c54ebe25f84b319b14eb61e8819304094eae37b8610a753199407584a88fab1f543f052f384364bca082d24b02091eee33292bb01d60b9c3dd825504ae109c25553a782da1acc0f387cb06894e96073825f05cd1e0e26f854a81e7061c1e4820b0f0606cc07980f70ec21df40c147838f061dfc3be875f01ea060a9c7c665271d1d4e3a985f2a7471d4c20653a18dde1c1a9cfd39f171216fc660539f8b6e16cc5b4539d808602029cdc80710594ae61dd92b8a733059c0f347cd82ee153238ec3450f9a1c729cbc0cf019a3072986c73f26194e568bf82e6a7271ca42ca539188020ffc2c9538f81d60b9a9c6c76510154e2e0fa883ca7134c5c0db53878f0e1f5a98cc1870de24c640db53858576495a9c1c3c90fa61d7c1c6816105f60d5a9c0c1f50b2d4dfe26f9262a6db0ed49b652bb81d64aea9bec2210be14d861e89360a4f7010c93d8028a6f707d408f5379832a17140eb52ef84364bba9bbc19f07394dd62f4924b2699206640c882aa6e70f8c0db93718f0e1f929b7c74f24bd4db69a482b907da07a40f69344a6d71cac98d529f8ea24a7a0c8c18f032248fa9a1c18707524d0a402c81910094da63168610a6431d041d3932090b7064c42d934703aa04dc8bf53678d7a1cea9b2c45526c7196424953618dee0e749afc68b0e754d7610f935b8ea20fb216cc65905b14d663ab8798a68f064c9a3535780ca02029aac79724e54d4e0c383a5036d4d461d5874107c54d3e105934b25270ea4949534d819a0bbc082534b8b6e1cfc2f4534985721c7c391839f03ea4c6a9a3c2b9268b4c6c395839ea6871bc41c7533f8e824cfa9a0c7510ce54cfe1f1933d8e0e4cee41c87e0a673094c1ac81fb01114cde03a8106a66b032c0f092f6a6671e843f8476b8f621daa379c6f308aa1602998d24706b14cbe06c8494a65b12b42f7532b8df21662994c0c3017e00a2993c5990b2e137c2e952938de216dc39f9292a64b0bbc0669320a647011c064532187c64bd4082531f8dee065c18b83a0a63b037c98dc2b924ad4c6638393178f12218298ac18d0de60e3a989c27502014c4606f92b6a61f018c134530da52617a2985c62f04d14c26110925ea60f19740708673254212a2982c1950b2d4c0e03b8106a60318e421352ff83ea046297ec7dd10bd4bee0cf86f90b2d4be6398854ca5ef0e3c1569256a5eb1dc43f252f38e8e0f8a978c0df257d4bbe3a383e324ff49fc2f452ed86d60bc41ee52eb844a497a974c2210be54b9e401876aa5b3037c15c92bf8cbe495a95dc66524ad4abe32c82daa54318b432452998ede1e1294bc75b0fd94a5623b9104a5271c1c41c882aa5130a0c87443ef879e0fba941c21f250949ee02f8061040949de0f38834a4cb19742545245802e01fa916c6ef108948ae32e8672a40f197c1714acb808e48b218ac3d306290b9611882e490d30f549034867a5aa2b2a432d2952525218e017929890b70f4496c4859879a4aea42ac3d5257d0d967f5836490a70f1c950485184524aba425c64f252d1eee1ff87ba908b176494148418076499241fc61b24e508f6114823c90770ffc9444831808249ea413c61724ed0c061178300846f08a411b43e5878e0f9216cc3cd05b10ace11682b2856f08b415b42b5845a0ad2232c3f708c9207e10b92448bd3175c2f4434787960d1a128c22b04a10936115824c849f08ac127424b8456092a16dc3cd05b511861fb846085bb0f3416e4239845208e2158c22d05610c1611783048fd30f1c91543e1878e0f821efc3c707bd0f761e383dc88130fcc20444d987f2136226ac3f909a913761fc84dc89af0fe426b457f8bb215fa2c0c5d90b01124e2ee84928afb17642be47658fd21d923f3c7e90fcd1f663f487d88f9b1fa43e641e79062079a3c3c8310f0d20064188800901320c440447dd9062207a3b8c8310ee1002e3ee800a8f731f743dc47a18fba1e823e2c7dd0f891d76413875c8ed3209c3b44813904e204a049c8410125201e42088068f6721043d9405d90a2017241cc85b10b1206642d88188ffb216c3fe47d590b61f523cac8650f291d7e432875e902f219440b480390ca200a3e9c8650fa51f1e43287c6906f20fc4224825907e20923edc83f0fb51f4641f87d08feb212c3fa47b79096)) (q (ReplayFast.packedGroup 6 0x54428485051c5e511c722498f99fe39346f283af1c96185c34c803b24e61e7c0d783a91c8a263c28494471c5d505e1518baa99ff0e8c6f283af1c96185c34c803b24e61e7441b879f0eee1e5c406944b028e33fc1e883c507a60f541e7869526d20cdc19a835d05f6510c72092670a1613640d581a503521a7c6af83a9185e2fec16393a71c420b447114699875e392c6d09437065639343658de5075e392c30b941704de08e43ce88370f3e1da46d0943707020cac7269369063a38941938e2d07a20f541e78c530d321a741c483a909f238845ad82c702b210441608d5f1c5e022c0528037017a11dc71d54179b4250dc1958e4d26d20c7471283271c5a37941d78e4b0c2e0f441ea83cf28ae505c11c8bab0f3e1e741c48769106e388434c869d058e0ea427c82c11abe003c04580a5006e516e20880bd1c7611dc7175417875e392ca0b8de4a8b31e7441b8698a8af0cac3658e4ca86f0ebc7258e290da250daa27c3d307aa0f3c5f98369156550dea1b8de5075e392c714828d07a20f3ca2b8baaa86f513c1928e251c5237941d78e4b051a185c11c832d1c5a1e643ab83cf0712388411994370d4a515c484863f0c3e1842a2bc3af054550de6f283af1c9638a414683cf286d513e6f283af1c9638a414687270e6a0f3c72686e50d9a50de1518bc0a8630ebc7258de51a2e0a3c1e78e29054e50da1d7c3af2896379401d8147286217ec30e861b1c5e3934a27945702a21dcc406945928b607bc0fb92e103a5516e722872703de0f3c5aa8b5d0a4617cc7208b590b42136aa2cc1ef03ee0f3ca23852916aa0f0c0e854579bca50c430d8e4d0c3a38bc1d794531c8a5156294840aa8a706b40d78d5f059238b2a27d43109f2379430e944d881638baa1cc5111c8950c66f283af007649cc3cf94311c9a50e4a26898e98ab1454717498f879e32243bb8de50076512c0a8814f041208a467f83d1078a0f4c1ea83cf0d5232744c78c551876303c9e7818702ca1f2c0f380d501a21d72a1cd439289b50c47268de5075e00ec939879d0fa21e7c3bb944b09f21454717944f0296430ca2654518d0a1aaaa27c4f902fa145468b840f1c5d51366af84f9075e37940a481ab1c5a0ca471485010a2a390471786850d561b1c1ba828b081e345aa1cd4311c9a37941d7803b24e61e7c3f787772896053c0a89439289a357c0d58e2d065205fc714544d8b3607f439a83cf289a1aa428f854b0aee1584647544d8152082467f83d1078a0f4c1ea83cf189e301461a83a9030e059471681b705861dfc7108e2305a21d7aa23c529218550e61d78de5007639140d685bf1abe1024a1c5431a6d237941d7803b24e61e7441b879f0eee50c428b9446a6d319e49b48e24a88f0ebca2583d3079e511c619544b825604a472094431c49511e34e8de50076053ca2583691c5150c66f283af007649cc3ce88370f3e1ddca1894471c4a04a433c85172897379401d83d3079e1a740a786c7070a0a7ca24c17d1a2d511e6f283af007649cc3ce88370f2e20349b494431c82142c428812b288b1a74a19c56309b150c634a8de5075e051c714833328863904428817b1a2e50cca188d5ea8870f441e9944182861a4418c5433a83638bc23e866f1c7d50c66f283af007650c49398e290f3a20dc34a814706664da4a1e543189f2146c8618e2ea6d30f441e986750cee0c640a18e40875f3684a1883af064238941968e4d0cf2379430d832724e61e7441b93690d3a13e416483c32866010c0af813909fe3902a19ce231c520a84a195369875e0cb472683270d9e38a21d7cde507a20f4c1d78e25063a0c9409b8e291c9a0c6430d867526d250c4939879d106e50f6367869ca86337940159430a6d30f441e9813706321a44720832509fe39321d7ce2d287a0bec6f283d107aa0f3c1d782c71abe388c16080370116005c0528e3b26d250fc3cf876928820cc496f8e2f08ee02f41d48c7aa883010c14f8084a87f379493982370c360a14726832b1c514da61e883cf189a11e423b942f1c890ebe716943d008637941e88201079e38841c4895112a60b2c1d792511c5e187401f92730f2e1e743d381210fb64ac415b83ad1c76002404581a125160c14064867526d250321d7c3891bca0f441e785f90c06193c71d809b189a11b41d79273286300fca1843af8f2e1e7409087db060a0eb41d781310b7e39042c18e44a87b388c6f28d1700620a1c11b879b0f6e50f46af80f705f150f66f28d1700620a1c11b879d0fb61e5c3d38e2d040207bc02382c71c420e241d692b1034238ec04d928b019250ee263811ea8734b847175435a86a38b2a1bc17b153950d61ec8e22a867357c10081ef079e345c08b80f705222862a18d2511c5d50be9728e2ea85b00eca15c14f0f1a08f2a14c03b029e1e3411d54278e4e1cd437454258c5a109aa11c67f02621362a10c7270e6a1b9aa0fd2730d3a507641b879ca837011492854198cf21a72a0bc2891c4550561438e22a58b1a1496254138e4e1cd4371541180c60992a07c4c326dd50362639264a8170f243788794a8131f1c3ef5333a66608ea276c607084a13b2a03c23304620b8a276c4ed0a9d4d7e347935ea80b1bc43835385805245fc9c25403807608daa00c0b5041606da9ffc2e704ae18429fdc6a927f6314a9fec22509924dba9fdc5771599) (ReplayFast.packedGroup 6 0xfc1d78d2f1dbe39ac139823b0f361edc74b8f2187b20bd616782f49e37510c1928f4728ae19d434e8071008e10fc2168f1b26ae3c827a3c51309fa3d4a153c047063a515c33a8607026e0c94a2182a71fd613e47ae85070a3250bc7a34f5d9fd613e40238f530a0650bc7ae4feb8e4e1cd434e8f630dce51aa153c6c7063a515c303946b075e09041e983cf1d8e0a9c7f5546b875e0904a335469875e0904150546785421922a26c6cd0d393b2e2228eca9e3735440888f429d970ebc13b82391ae61e5c3cd87a30f6e3b2c694804108c6396473b83af0c4609dc167824f05ee013c07780809d971e5c3d18d73075e188c13b8051049e118c74dce59059e39da231c3d107aa5132019c57b08c500b674d8033005a35ca74dcd290072341a711c43b089a3c3a697cecb064a3a6a68fc3d107aa517a1d7c3af1a3e3c6c69783d307aa4af414e8e231dc610ec69454658256518e1e883d328860c643438f529be304a40958df128863832a30c08d011e3964a1f8ee89a5f0f4c1ea92bd053a388c223842d1a5d517e16082caa8bb517430b86151bf15176780861d1c31516e3e487609e370ebc68f8f1aa8af0f441e99453826e0c62a24c23926b34d6431f4f1ba8923c6c780544d81320b0278dce23085a3c6aa25c08d01755126711844508723b8aa1fc3d107aa50e605282c0a8631e5c11c4141a86232dc0a08aeaa86f15d465b543595e250aea158c40a86314f491b855b0ac62bbaa15c36106d231e2936c00d24a1347e1d7840b1a3e4942752c57519d138a63098e289c9b15746794e4b8ac615d45384e4594e628142ae8a789c6b1c9c1e98735079e38d271fc5dd01b2079a71dc9f306c627da71ac3850d521b8a6bcc1292855347e27c8e2307a20f4c1ea800d002200ac025804500920994136826f0c0e18bc18c8d791a3e3c6c6978dbf1bfe3a9430b81291c5f08ec3cf87771c5b05f40a74d1f9a3e376c21e8d0c9a3f0f441e9831909f210ec6898d491a3e185c09482370f3e1e743bb883702a206b46a185291aa238a633c8c549af336446bc843d1a0d38963ae879e9c470f4c1ea8e218c7201bc1364de59bca1b443678f629bcb3b1c3658eca9b43005c1364b4989f210421d7cb491b420ebc0ed8e2e9abf020468bc01701910ebe7258e45169236841d78de50e5e0f440fb83d5007e49b424084751abe38ec023809b25020b042ca8e2128863894711943f0f3a1f6c68b80c90342072471683d9071238a41d8832b0dfe393268bce4b1c8a49b423a8e3b0902357c23d8e3f2516125c71a81110862345a936ce4b1c8a2d246d083af2862146493654319bca505e01f861d08121fc43d092729c97392c71f9417087e38baa0bcb4925ca3682725cb491b424b947178e4b085a38d2725cb491b424b947178e4b00ca111c68b4e4b969236849728e2f075e392c289926d9c9a0cac19694351c51392e9368e4b0c5a109424b8e3b282e2d246d08521027237949728e2f007e1874939879f0fde102423b8d5f008e50be0e5815ea82f49b4725862d169236849728e2f03fa1cd42a58447084e019468b5369811e1e7c3b480bca4db2d246d08445285d3906032842696932d2427c8515289933fe3cf8777131d2d26a258cff0f2e04843ce88371bca00ec3cf877702a2053c9368e4116923932720c3af041a4da434f869d07561d041b78e2d07c238a43f1831b0f9238949e783029693379401d944b1692391467f879f0eee053c0a8879702420ebc1e8817f1c520ca418f8e2d1c4a0e941d5830518be19fc28f8e40a82b19d4182526d9bca00eca258cff0f3e1ddc0a7861d1c5e506ca244cff9bca00ec939861d1c5e506ca0a4b499bca08a467f8e4d10823794a25803b16921e7a67fd44b1bca00ec67f8d17282a1e7c3bb8151029e06bc0bd926ca82b345c6f29415280549b671683291c5133fe6f2803b283638bc30e8cff0f3e49ca67fcde5289600ec5a4c77728a605424c7c17f029d14163108792875f141471682c9075d1a66032926c875f37941d78e4b0c2e1a6401d92730f3e1ddca258cff02a250e467f86992896379401d83af1c96185c939879f0eee05444c78e2f1692145c7264cff931e38bc6af8de5075e392c30b8699007649cc3ce8837035a39145a48e4d26d2315636585170d392d262828e2d0d320ca4294840f2861263e6af85051c5a37941d78e4b0c2e1a6401d92730f3e1fbc1e78e230512263c9358e4d06520a8c5db498f8a0a38b41e1898f075e392c6f28e230512185c34c803b24e61e6c3db80b505f1263e1d78e4b1bca388c14485051c5a185c34c803b24e61e7c3bb944b079e0544591851b05460ca472645059bca0ebc72586170d3200ec939879f0ed21ddca25814707a207bc0fb83d5079e0e8c2828e25131e357c0e881ab169205441c484f91c420b04007808b014a516a4c7c5051c4a263c1c482c71c41263e34c85051c4a33fc7268de5075e392c30b803b24e61e743ed87970242512c1e883cf060a0eb433f81af1c82391428f944718aa313a282ccff1c9a0ebc7258de507a20f3c18f94431c523904146898f0a0a505a4c7cde5075e392c67f8e4d063e38a41d186170d3200ec939879f0eee512c0a381ef03ee0f4c1e78d5f03a206ac59f814b06d2509c5ad450599fe39346f283af1c96185c34c803b24e61e7c3bb944b131e))) (q (q (ReplayFast.packedGroup 6 0x37a40628df31b360ebc1ea83cf02f637b416783d9156505ee0bd80811a250a9e07a8d5b054e118c6f442a781ea510c7068677054e356c6fc85070c8a515c6cd83d107a60c6409185fd0d3e1a7439e803d075e1cbc0fb83d5079e181494085790b2a136c2cd88150ef205440a7820926320b246fa8ded07560b3c5fd46059c1a141c33b85fd0d3a0fcc1d7822b1c0a193c3dc87ed0c0a49ac311846f1c3219bc70447b9807a1dd43ad86ffa866053a2fec5070cee17f2322d4431c1a141c33b84631bd2191437f869f0bfb210c40684db0af24a0470280910c9e17f237fd4431c1a141c2318de9062218341d783d107aa37b416482cf1bea1bfc70987b901223814940898f074e0eac5fe85c71665263e1e883d5079e2fec60283a90b8e2cd23dcc3af059e0fcc11a822b07a20f541e787b917f60ea459a81cb0182031c6cd8029007a054402787550ee51ee61d782cf07b20e9c1d58df305620c743d78d9b0eee00f40a84645a88600246f88d9b063a0c846f98df508c637a470685070cee191434e8e6b1bd9191642487b91086011c2318de9075e1cbc0fb85fd0c9e381404d92810b2a072c06480ef1bda09e475a45fd8f4e118c6f483af056a0b3c6f642f58f46093a153c0f5054e18646fc42a781ea510c1e883d31bf238743438319064a048c7068d9b0a1200f430a85fb0bfa0ebc11583d107a61a1c18f8319003238646ad8df308c637a44c78773101a136426d853d0af24a0470280910eaa016ca128dfe81eb510c1d780f50c3a186c77a8f07063e0c9475b8db904e600ec7f594030f3e1ddc097c501131d03d6a2183af07a20f4c76582a70c8a00fc78d80f51b0e355c0958509025e365c343831f063235b4008801904e608ec3cf8777029e05ec0408d06825f19141538ecb1e3603d46ab94431b0e00fc76183af04e2359a07ad443075e03d40978f4d05ea34fc1388e929a7f00fc76142f5a8863d34284812b007e0ebc1e883d31ec61a1c18f83191d8e004400c827304761e7c3bb814f02f602046a4412f875e04bc3638d3f1b8a09c417a831f1d2d371628a8feb007e0f441e9823b0f2e1e7c4068777029e05440d084590632518c33a8db18ac2136269fc03f28860f441e9851b1a7e08ec3cf879d0eee20dc34e86750632048c93a84589a7f00fc1d7822b04e2395c420412fa88604bc27c85090a363d4c697c6870d5504be0978d3f0d2a34bc6afc3c3066d34be1d7824107a20f4c6974d3f85ea00fc1d7824107a20f4c7f5823b0f3e1ddc0a881a11a5f116418c860728ce33f60208d5e88b3004400f80c885eb34bc1d7412f87a60f3c09783851fd60c7c01f826f053e38bc6a8412f87a60f3c1c2803f288609bc14f8ec31a7e110c3378f3a81eb00fc1f99443075e08ac1e883d31bb637447a38db1063e3784283867701ea0c640088123003204bc17a826f053e08ec68687970f3e014440687550fde136c204857908b24a046e242f587a60f3c1c2412f870201fc2238d0c81eb510c6e88f471b620c7c6f086770a0e0bec1d783d508c6369407a85371b4e09c41678647173103d66d384631b4a181c6d88cfd007e0ebc11583c504e20b3c11d87970f361e9c3d1880d0f6e212c6e292810c9215e414f84db09aa0bd417b8d0d000e04bc10b80f5274e092a7a3c35d05920cdc1d78273007e36cc11d879d0fa20f441e986870632004400c8da707b23d1c3638375030202046864f4786ba0ebc12083d3079e0d94790c08105413c6e32282a71e363c846ab8f47075e09cc077803f064608ec6d9879b0f6e369c75a8f5d88c63692790cf1b0c8a0a9c7908f5d0a2a3fac1d7803f19ff09cc67f823a9fd7048ca324c2f875230ba7aec6951e8f0d7416483369e430ebc01f827304761e7c3bb94431b0e04ac284898e9e37191401f82a71d96510c78d8f211b0e355c6b68ec3063e365a790c03f28863c847a38f5d1fd63b0c2238d3e9fd70c7c2238d509ebb111c6904f479e4204447a3843f1d813d1e01f9443063e3d1c7a68ec31ec53d1e0fe872703de1cd414f854b0a6e497c7a34ec39d8608ea7a3c51517ae15645ec4f21888e3434088843f1b953c6e1d782711b4e0ebc1388f1b1d2e0c7c7384f1b875e09c401f944324e6395e7618e888c8b0a9c7659443075e3c046b98ef51b7200ec3228e571d8608ec76fc2711ced3b0e33b850b02563afe3cb879f0f3a20343bb883709b2053c2b1869c9caf03bc01d83af1e0e0c7c1918eb71d9a09cc11d879b0f6e39dc75a8e568c8b191472bc4631cb119161d78e7704e200eca218ef504761e7441b8797101a1e9c095822b059e212c77486450a1619dca2288508c8b026c1ff8e77288608d439783d103ee0f4c1ea83cf1e0e0c8c343831f1d9a0c6475b928100220f642ca861101922e4c32285c70d550a9e76583af063a0c841538d731d6e09cc11c879b0f6e395a75ac2cf07b20bca72bce7708c639647668f21075d0a9e18e83af007e0a9c42487a1047634be13882731ce10a9e18e94570cea0c94a2182a71b0e365c6b6850728790a9e190831d28ae04dc192944305f608d41538f471e36118c6978eb50d9e395a75acebf0d9e3ad275fc6750d3e1b1c023803f0c1a181c1d7822b107e1bfc3cb87a71dbe0b3c735884b1d8e3b0c75f86490396026c91f80c89dbf1b3c7384e6b875e0f64167944e9a5f) (ReplayFast.packedGroup 6 0x176022805d200e3e9c114804b1f1a04ac6a78d53081613e40158013001e0fec1fc846d0af2058c3d3880d09b6135c30185fb0cea263c3088fef058a3f040469093056a1d5406a8c3502d6404c5a1879f0eee05440d381a303ce1f5c33e41638816003c022805d200e11b42358fa700963e34095802b0f2e1dcc6a88d5509f205440a781ad202216245a182370cba05fc809826f1fc649a4370862b0c910176022804b1f1a04ac7d3840b09f200ac006805d2026058c3b3877302a206ac7f782c50cde3f048068473175d058e047822902560fe44068755186a058c2fd872e82c70fe4047812b04521d543d382491a9e354c4c792731fde1e7c16287771f8205440a790931096069c0d1816301aa079c3eb866f0cfa40342398460849317e4327898f1f820b147f7405d8256185c4c78fef011e08a46a78d5307f20b145a18fc10f2e1e7c32787a70eaa1ddc849884b02a2053c06a81a70346058c0f387610fae19f43c982490c42017233ec67d0cfe0e32397c4d90a7a14fc397446187f21fcc406875508c2136461a848b0a7e10948014c4584e23ed261ac62f0c5a3ed402d9002986318b42124c2198420542124c64f0f4e1d543c982491095308626d880d0ee5303e40987c297eb13342cd8bf497fb06ac9334bf58b2215ec23c8cac975f512c07e8fd29687185c939498f8356498493947bf8b9606542e947ab832a16623d2c79d106e31523c5c34904d51cbe21390028d331b149e14645802e11aa1d8c03700623dc219fc2bd03360e6215bc131060a1e9493942b380760e2409482b70f5a1e9c3de8797060a17ec93942afa52e1022068c2710475024e32280f5012613e4157803f0c3a0acc19a833f1ad6355c6b7812924e61e5c3cf81210eee05440d780d11b160c1428f867f1b0d0cfe1d8861d007e13e43978db3067e04a43cf877702a20684223843f1a4a1a6476b472f807e1874939879f0eee0ec4197872f088a111c216843f1bb634346df8dcb053e0194418472f89f204a40a8814f034206bc3c58447087e1cba3c5c6a903fa1cd428f854b07a20f3c2bb856118c50ec630e803f09f207f439a83cf1b563a74939879f0f3a1ddc3f787db08121aa41d8878b035e0ea41d28ead193a147c2a5855f19211e2e6d584f90e4e07bc0fb815102a604ac755851f03aa17cc9e384638aee2e221d8ce9d1b5613e41e8872703de07dc2318151076204ac755851f03aa3ab42f985b3169d118e27c81fd07a21cd41e781af1d5a147c9fd8eab0a960eac0958c650ac2053a159c2af0126191407a82b30c3a00fc16484f9075e35ac6ab8d6d025233fa159c645055e024c27c80f5059235ac3c58d56855f024c32280f51ae60b2474f83af1b720abc094803b1d9a263c93985f90bf6118c72c838928060c1412187bf0f560aca4c7cecd1d3e36e4094803b09f21e5c3cf880d0eee05440a781af1df60cd409484f90a3e3bd433f8db0855f0ebc76f812900762d0c78382af1d9a08dc09484f90f2e1e7c09087770606054433f81af1dea147c77d42af807604a41d7898f02f5024e04982af0fd92d0e30d867904760c0c3d2c1210f2d05ee0bd8797047617ec2fb83030f4a09320bdc7a3024205ea4c7c2c31d351fb61648d72855f024c32282c9055e355a1f9c01f05810abe07a8d6b055e0b146b142af825233ec30e803f07e614541578d6d0f170ca43c58d96855f0ebc11583d1078a0f4c1ea83cf067609cc6188bf5186a08ec1c582cf05aa0abc1e1879f0eba2d0c6228057041a4d443dcc75f0fbd1e4610693728f17187401f83af0456210433c81290f3e1e743bb8837029e15dc34e472f9a863cf434cc11119f9091e098824688b7187401f9272848f19fc26d40938c8a03d404982471d990bfe71f8834848f36cc01f861d1d3a04a419f879f065e0cd412382fe867f0ebc11d82711ce50bfe28a83d3079e1ddc0a7817d088a0e14692829f1db5091e36f81a9888a3b6a049c64501ea024c6b98d6b1aae00fc30e812924e61e5c3cf81210eee0cbc19a81a9060a19d435586df088a36420d4c12901a214540a840d18712358c09483f307a60f541e783a9074a30ec607808b875e08ac1e883d5048a1d5404582c08127191407a80931b723a7c197833508c639641c48e7702520ebc1e883d504e20b3ca018b910f2e0e0409094150d55024e01f861d065e0cd4939879f0eee024c6d580d10a2a36ac1d783d107aa06a435586851d5639bc09582cf02a22ff41d48c2083531b7c2228eb281a3118c7294093807e1874939879702421e9c04985151eba0e2406882b30562180c0d2c0090609034634c83ae8127187401f872f0f7249cc09483f3075e08ac1e283d307aa0f3c3cb879f0eee1fbc0a8814f081206a40d28791074a30d4602833f05fe091c12287930eaa116c0688463012634043c54791875e0f441e983d518622ff41218791175d1ee6094861d007e0ebc1e883d307aa0e249398c3117fa1e7c1218777175e053c3c8c3810aee3172397c3af07a20f542318da507122ff434cc2cf1b4d19166fc8d5b087e111c2168e091a2637fc302c0410d3117f618287c50f210a9e10b932082f70934300830281eb0f441e980f51ab60a9c70e83250d0e0c7c19183191be637d4008801908c637a40bd8ded075e0f441ea83cf059e0f645fd8b350752303a0bdcdf508c6)) (q (ReplayFast.packedGroup 6 0x1064019845d16ea11e42928b150d96177c2f08f570af632ec2f185e10ab632d25bacb1508a210e469b8d251e192d0e2f185e50c46188471e84291e19265e9c684928eb7178c2f286230c4238cc2148ee688bb10640198b150e4a1ccc3718b7d1dda3c2c36589971c6611742ef85e30bc233ac679855d16251176311822b0d96143c30983f70af63be4268845d0cea1d6a4cbc5e30bca10a421c8ee68eb71e4c96d45b180860a64281c0630109134e2f185e51c9e10a4792445d8bbe178c2f2845d19b2333c2ae8d0a89a3178c2f08b4288332c542288d471a4a10e478c423f8bc617943118621009f39242148f18806700cc11f92df0a0616c477f847700722c5430a84ef1e96023c1fb85e30bc217943968cab195a327c4cb840909a2134c22e87eb0eaa1e4c02784190eb51cb627784fd1e9516c6281872d0a1a11e42d8472d88f213bc39685df0bc23be42bd8bf5197616bc65f450389de3cac7988eed0902140c2d8c5df0bc232b465785a1196508fe27780a903e207e42f08dd91b92074c6ea857b047e13ec5ba423f9b9237642778dd50af611e43968bf50bbe17842d88cba80672c540198dd91b92023c23c84f91a8620346cf8617006e08fc3cf87690fde02f420481b11b7a36dc29183231baa075c6d74d438f2e367c11fc617047d3436146823c83af15ec1234033962a13e4297852703ae3434046822d00663d2c7988eff07f2193c30a803908ee10243f587f1101a0c9475881310cfe136400587930a7e013c3adc61f25363c62019cb1509f214bc29381d71a1a023411680331e563bb430a8039090210243f587f1101a1d6c3018d43064a3aa26a1c5271e560fe427c85e30bca04c426c800b0a7e013c2118f0c8eb720341fc808d045a0c9475481310cfe136400587930a7e013c30f929b1e1900ce32780331df215ec3ad40338c9e11e430a803908121fac3f887f30f4200cc70888271d19343672e8e611cc6399c30a80390af634543f5880d048e0c9472a475b80661fdc3ad8247064a3a8a5bec4451629075e58a82c50a5e149c05485e303e207e42f081d7088a3be47768eff1da215ec0d88b7d0d5234325d7c5e10bca4a3a58acd5b175e350c58a852f1ac1358e6b185df0bc6337c2ae8ce29ac7177c2f18d4d8aea4f325d7cd43175e3c146a692df1bbd35365d78f05162a05f42078d4c9a87350c6adcbaf1e09353e08884ca9a8717946a785e11ac636549478f372186506c6a68d431ab63d6a6b1cb150e3a3cdc23c8f5b25ca35866ef941b02fa353262ecc5d09951d663ad87589a872c546a1817d0af6377c2928f509ab72c54295817d1bbd355e08b84ca9a9f354458a85df0bc6353a6a8c7250bbe178c39986e3246d353e2b194369a872c5439285df0bc61ccc2f086e31a8639346754d438bbe178c2f085631d4934fe032929a9a4b178c2f286fe975f2ebc2168f1e9a2b11dc2044d0d8bbe17845c1855b1709149629284f099ff14ac2e64cfb8bc217940528468975f178c2f28447084601946a64b15975e177c58a855915dd2c562f08b150bbe172c5d7871d1e6e33ec35485df0bc2342c22a8cfe9a17177c2f28d0a99f72ebc39285df0e66179467d47118e2217a267dc6e319f61154685cafb0ab62bf267dc5df0bc22c445d787250e661b8c67d4d07a6761c0a3e1c5e30bc21f0a680c03f2666102267fcb1119f7156c5894c9182b6075258acf5b0bbe2c546328b190b4e2bba632c5a10b3e2bca58acf5b0bbe17845888b150b662bb216cc0d905b1318e23c81ad16c5317610181f1283630d69708116975f17942f18af70bc22c2438e8aeb08aa3cda5a1c13909ed13c62f185e109e1204e3d0823a89df1a1427744f1827213c23e1c40125211ebe19c83028e5f35f42148d608e3b17842f284668dff019421146ed8e7e1c2a33ec6f9033e0e7a230c3ab07522b320d3d017213611dc84b416384620a8a096c06f260103563a486e880bb07a497f4049825a0174205804500963dec0958d131a2a19dc27c80490056004c00783fb02c6211c06a8f9f08d611b42bc84db102a1de4933814f035a3e8c2e1858902fe19747cb8f9304923e9433792690dc218ac7d0811b0c2203f435e8e4b1c8903560b18847008a012c7bd812b0cee13e401581a71f322ff43b9880d09b2035429f8f9d0c5a3e94124c61318a9069e02287c30f5e012c7bd812b0cee13e4015800d07f20b147c8822d0c9e212c7c982cd059e3e3c0d388150ef2053c0bf8f97049209b419c834906063e52124c61f0c5e1e3c3098fa4834f01140258f7b025613e426c80d50a7e18e47ce4163808a012c7bd812b0cee13e4015800d0eee204c93384db09b206840d685790a7a3e8c2e780d50a7e1d3c32d8f9d084618b42618672825b00ac096805d0c36102c27c8163045219dc75f884082d71ddc40986fe82c704b402e861b0cee102c27c8045009600ac00692730f2e1e74406883709b21a7429e853f0d963e1ca128f8a825b017430d802b26aa0174205804b008a04ac0988f811a22343409680070c3608a433b84f90056004c1fd83f924e61e7441b869d0d963e2c333866d26be184430f87930c3613e43ce88370d3e1a74367873d0dda187c3d18d0b1a1e1b2c7c5862f1efa3dfc138824f04a21954358871c8067023c23c803281ab13e4022800d09b214f429f84271f39) (ReplayFast.packedGroup 6 0x18a4315873a843f087c1e04b498d620d125a1c2b90cf92c1e2e2937c95eb17a49cd8494949f06542ca48cb80da108a464c1f303d6074a276c01902e213b2424c6310849211e0348204898348c42608a55096e3292260c4c1096a293a12cc25906b10a5e148829727c1210e2b2857315e9204606784b909211e963c98ce50ada2c623c9c5650ae62c1a21bc8110f261e9421e84368f2720443c98ff5086a3fda408c8430f4a204421b48438f263fc2408c7a5089e47f221bc43724191e9622187a48f5f188c12747a5889210c490e4437889e10dc8ff47938f26402c2178ffc8f27110421590008f17112421891468ec70ebc13b82731d8d01e63b180788eb70ebc13a82711a351d4e46488cb0c211cbe1068217042627b2368c9cf0aba278231ec21b04262c5a2d8d23b162e48ec2ab8cec8af71cac41e4227844e1d4a292c0a30b1611b2285c22509920472284c18503ea4bda277c18909dd13c610781b489df083c0db44db841a4d4a269c36306c22c5a268c679060510a601d9261047510661148841253a212a019c03308a234621fcd29d256105163c686d0806734940a28ed31c06112c78985e10bca18f41fc80ef02221cbc73f8033006a350c3cf876908ce506c1628f0d1dce397c23b944a87f334942258f1303ff177c2f284ca828b349470181450e5e010422292511dcd05160a281ff0c0e18f430b803307f200ec4c784f909de14046b043f98bc61784091812b09ee35820a2c1ff0c12134c1fc8d2502890fe62f185e10cee19e46b0929108510516701822909a6184c0ff8607028a18f426d84f10066106439784d1175e358478683f90f26193c1638e5e89e3380c269803b0c2639fc14487a50475136e309884318aa210c3cb8e390c2618f420c84db008608ec01f8ee70b6234443668b490d3907fe69f8e0303fe10a42bd8d11051a185c11487c31ac20fe469f81450c7a142c72f84f10e5e2ebc786864f0a12106419284d30cee1e4ca1844f183fe10a42bd8d11051a185c3e18d610c7a00cc01b84f08a1707fc214857b1a220a3430b87c31ac234fc71c8063046218f4284803308321cbc0218137013200a41fd8ee7007e08ec3cf87ef0a1613f4204450b99f63c3423784751e263c640e58041013249e2284c1ff08521f0c6b0857b1a2200ec146861709e308ec3cf8777025f04ac097445d8a161a7211fc5091a2907fe69f8e3900c61cdc10181ff0e660bec11f835704da495c22e8147058a0cba22ec63d00660b1c397423f9a7e38e466c8e0308ba38e414c80630bc6178430b803b1cfe0a2411d8797024208fc33a867f1ac213dc008808489b70a2473f445d9c7218f42d884188853178c2f28428847f0ce41a48ea702520c0a0a2cd6709b61884311814509a61b2c399863d0e4a1b8c278845d08322c14295823e88bb136c3108623028a134c36587330c7a1c9437184f108ba08fc28e8b04847f178458985df162e319411f445d89b61884311814509a61b2c27885f70c021a7442387771ac2117409586d089b7136c31086230c3e14940be87af1a3215ee6928e390532018c3c545258c4618842928d610e6618f439281450dc613c46b184d30d96178401984190e5e056c222875b0a562ebc11f8b430af6333c5c285bf19ed14962f185e10c7a100494885250f5f1884311814509a61b2c27885f70c021a74421812109b6187c0be8d191a4a38e47538cd902521eba0a2c6210c4605146b084ef0a46359a368c03b029d05166b384cd09e2136c31086230bee180430f81ff03f20cac18f832908ba2fd40a2803b02561b440a787730eea04843ce823b051e34646928e391d4e1ebc66c46d180760fec39b820302fa346469280451c723b4c118829900c64c3c4c780290e5e026492b44f18c42188c27c84f109a613bc3688d6109fa1d6a278c6210c4618f427f850f0a2e358411f84f108311b4627c86210c4618f42778d610a0213ec019823f288e1cba26dc6210c4618f436880330e5e35ac6b084db09f613f427f823f0eb6511c26944db8c4618846b58d611a2218f4368845d051a1064019872f008e17dc30085df0bc211143ad8baf168620442698d511086212440687a10476000c26d857b047e072c67f4d6b8c7a1b44292c4190a4a359e222875a88533a9c2148e268da318843118d1102fe1ccc31e87250dd21b442ef8b170bc64ef26b0c5e30bca390c2148f149aa317dc300944c9a33178c2f28d3308523462688c5e30bca3af42148e2a8e5f178c2f2872e99b30a64961445d8bc6179466c441988ba2c52019c71d006610646888d510bbe17842e54d51a5ca2c5430b852d1aa20a246a187990eae11143ad8f0b1ab71b2c31f4d51888a39ea6a1c037104d3446019841925ca2df46fe4d0b82620c12141c62300a20a0c12744f18a4213c266cc6230c42379c2148e02883300cc6e4841919b236f42178b1499b333642ef85e518b933666e78473091a177c2f185e51942329429f8dd50aa2147464f44199b8610646de8b758bc6179493684228833370c58a85e30bca112421180651a2100ce05481f103f200cc20c8dd91b92074c5ba4bf58bc6179431186211b4610a46e14b7588f2378c58a87250bbe1ccc37186cb17ea2da42d18cc088bb114421c8d111a4a370a20cc03308322dd422e84791aa1333e2ef85e3246d2fd62f08cbc88bb)))) (q (q (q (ReplayFast.packedGroup 6 0x1cc49344a83950e0d8c5414ad19f220d8c45944ed8e46088c6d784ed18d2197439586511fa6233c55f8a9111a22b845648afb15de1d1410686b10bba12bc58c9211075649e43f287df1012502c68c8ad116223f8e1db8f5a9fa736bc276857118d319743958723162e2a4c5608afd04462bc42da84b5041e235457187470bd220a441988030fce34641f08b1307464b1c0cf92c489db1c8c1118daf00f601f42bb86691fa64bd4634857313c213b2634c209058e15cc05489e118d23f8c99452ff8e7a326a97bc98b06c2252a4a4c98906c22522276c4ed22954bd62b989e2a5db11d42409078a58b0e74962839ea5cf0edc183833ea5b70ab41654d978326365c1ce52c5846a0af4186923ea53b0af40534dd58336375294dc22501c2131408e529786ae0a641ad529181420b02947d3830fbd49fe4f0857311a549e63a283e0a4ef2d6462883a9193531a664c8cf918d22e2493b874126312d2e1d38b4aa4ef4e7c67c52758272057a935c669023536be39c872b0e6e1cc432e865b24d219a49fe8f57229636bc2a642c38e560b0c1ce82c0a4cf086c1078215150d49862a6914aa49f493c22284511fc9493e8f284471fd937266e485610aee15b466f4dc99b922c142a98b0ca49718a48a55241843a031408b52378c6210826d1c1eb1b4548c615282ab06f24042761cec315dd45568a3914ba77e4f2a18ac2590629451e78693d2a28b25e425789749eaf07ac7ab512f95c208245ac50c3a136430c4f1509b8ae2426a861c55913a1426e2af89cca12f16fc2d58cbaa12744bc1679154a0231ce439587370e46404204bc097012a081281ac069084940ce5f5855917c14046960826c9cc7398c3ef4b018ab62c02803cad7080a2b6a7fcc1e926f53fbe0f983569fd715cc64c4fe3804e009498f92109fa715cc5c44fc18ae615b46714fb59f6a12ec25a8c6e9f6b32042578c769f67261c4ba84b112f113b632d865d023602f4398921109da153406e81eb02393ec600f815e9f3f15d47cf4f5383d63d4a7d3d24128093e8e1be83e89f3f15bc6424c758b5631d27ccc6f10dde31447ad8c929b170ee41878d8a949f171c5274f958aea27da7c8c8bb06d224fa440c88106d221ca7c7c73104b249c40bb88491e0a153a7c0cfb1050e434a7bec01b08493dee11882a09ed713a434947b982ca061c3dc4f5d83d6152a7adc30f26ed377e1ab835502e609a23b0cddf0ec13d5e0fd811e9ea707ec08e4f5189c2152a7a6c19307720c1c1ce4f47a8161bc41d488570e093cf633086109e770c3c1ce4a4f89ca293a79bc3b907393cae395873109c21a9c3494f25808e057a78fc30b06a93c6e2708f158a96151c0ba84249e1b10041fe85469e1705dc1ad92631e0b08d420086910c213be618583569dbf01040424ed786f61b92769d10f086244226c3c2330462361a409c81305224f62768c3a70de21a5c3824ecb81da0812722c54d1c8a151a761c57719813afe3798ebd900a346275ac59903e6153a756d31703691abe35782fe9d5712ec25a8ae69d5312c457a4ea784820a8a752c575179d3a8e14482711f653a7639f821515e93a6e74d911504e2452a74dc28904fa434a746c29504f60a1c86a4e7f886e36be6d782a4975f02d41d58bae9cd715d45254e67a75e295a731c6b1281539867308c130966306a730c4b9097e304272fc35d0555395e97381029cab05dc1ad4e53877e4d72727c5b5016a41ea726c307066939260f485949c8b05c427a4e4395c215dc64c4e3f86f20a8a71ed109050e3fda715ce2b052a0a247d04e3983e60d6a717c165169138ae88a828720151fa63a3927f0fd1389e224843d2201088e1be82229c3b00fc2044e13a4b205e2708c13f040938362168ffc9c0b067c0cb84f49c0705dc1ac4dff9ed640cc21e90349beb0df41f74df1807e08ea17ac2f50f2d37a600c80809bcf492c0814de383d6497a0eec20d0756214a0ddc18927124e820dcc1b903ba06ea6f0c4ad24bd377e3e48b489bab065c91f4dd1852609e486a4dcf80d609aa6e5c29104f23e3a6e4c55f0ad62c026e2c0610a9d370e03782689b7f3e3c13e8fa49b571d141098daa9b7b400c809842f1ff136de2b993c89b671c8c39886e89b631ac40b29276849f493c1274daf80de10926bec00f1af936ae9e7940907c13696216910e9b4707ec08b422384464a126cfc13d09ed366e39187310dc5365e18e81d09b2b01946184d8b83260e726c3c0df05c135f600b80809af308740e840bd80ca1092004c151001202f2268c12909a12b2e1188aca856f19fc15b4d6fa80e4e12331c66327fd0c5630683149adb184ca26423f807a08fa4c7c037131d35ae01d8d789acf083c9f54d63842e4c922d8c5550b6113be2d184ee9ac300dc11d4d51807608ea68ac0391a292ff601a8bfc9a7f0f3471f4d1981b24d92688c3bb268d1bce0c686f299ff085c9a64cfb84224bb212cc17304b10ec601f83b099ef0ea49f84ce5841a4d4266cc22126f1212e107934a845b08b44254841845221023f4c7470fd1333e29392c498cb0384a064c5583d207d408e46218c42188c8a24bf597ea31544b783a511fd31561d383ab11c12fd64a8898d0752238a5d7c4b3019e085c42992f50205204e9ec828505263e923f8c58308d91f3601f84f9081201fc3f8826f102518a636287cc8783) (ReplayFast.packedGroup 6 0x21c4439865113e628cc35892790fbe1e54a0586ef13ea280432d872b076e2842079c72326a603ca359c0b5263103ce07986b30aee4dca359c0f309da15dc5094505a0aa03dc7ee40f38aee03ca24ac2330595115e32d872b0e461844187839d03d2497a17bc65d0ca20b2c3338669046647d482e90fd24b6185c11480371a8647b43cb879f0f360fdc04787690f6e02ec17b82f908ae11dc06c836f10a6477c3f283fb1012484424a86750a0903ce505889f01e60d742769321264a1c8c398866924224d44333901081e713b432e8baf113e1acc0798b588d6712cc9bc40f38cba4e5c99084ed175e17749928209258a2fdc60e83b70cd2484435980f30e1e1c543a08c0d18a630e40c3816503ce1f2c3eb93a1068d1ace1bc8c1b20a903ce10486510f720f341778c531872061c378816503ce03cc3eb8835029233dc3598c8705f63cac64747b9841230346008bf9078e1ee41f04c1d8cd2417460dc0b526f12fde990865d0e560e8c1d583a90596314c334937924b6484405a8f5b20ea115464a489f89da19745d785dd16b208243988a4b14621d041d580d9113e0d745198fef1482061c378938310ae4d34a02489f89da19745d78a3101b22d6452583ab0e820f1c44f85dd264a08241f087e52422082439587311fc6079c0b2934b06f228e2310c6510596199c33482ad23ea43f416e82410c412ebe5318c1d05de320a5accc2d14f9282e3919353141528be68c8a7684a3016c1284a0b94162ebc9808a0b175e29ac32e93bd26f64bfc27692c5145e1944398821117ee31445ac8c8107920ea40c386f10bba36c4614837927061dfc9d3940118ed2fde10893bd078e0dbc1778b3917fe306c1d581870de2177442987e50fbe079c0b28bf706f24e0a5d7c4ed258a4dec5058a2f0cba1d0c9338baf279230ac1778ad9150e2b3464dc4b9269d30ae5408ab1156e16dc94984b90bd12ebe2ba937a945f197432d872b076e4f341658667046640441ae8a2f25fe4f0c61486110d623d6c187839d030a4c0453583cb0e5619441088165175e302c6498c811f32176417f4baf85de2ebc59c8c13184e03dc1d585bf037529ae64d82ef185528be1db874324ce30442ba93b90bd220a441988030fce4ccc56c88bb15ae2acc3088d191eb62b7a508cf5b0c21282e9bd865d09da19443988a6b1c9629245018a2f14f6284451f8a610e5e0dbc5058a37030e1bc42ee80d910a60de49474e4b94d64dec32e84ed0ca21cc4933857513da27c450389fb0b6e03642ad856713fe27f44fc84b11d7e4d1c20993ba94d74dec32e865b258a13b439583b7059619a41198f9514064c7c2b7830f14d63cac7254f959f2a15d44f68873140e27ec4fc93b90756184425891f31eb6173a9e6c3791fdd4dee32e84ed14f24f349b98c2d27a64f849bd884aa7c34f84177929318014f869498c52a7a713b453c9373185a16dc99093250cba196c962872b076e19a460893790c2202d47ad85cf20f54f362768a790ae62812918cd7d246128ee0ad81d8941b282c50683a914754e8616793429f4f3e9c9a152c58e464e8497a92c4a7932b0c1778ae49d7f281c4f889fb13f228044fa85a71d7d4c162e29304a5eb19a498452c58e464e8410f92c509da4f2457092f514054f2e9e5889aa79313b496287232742087c9e453cb930a0bbc49653c98aee29e251bd2ff1492298453d8a37147e084c2ee86b1074e502c3ef9278a787227449782ef130d4bfe3a292fea77b033c0668c1a985330dc1778bf694f330a453c53af808203229d3cc770b7e326a63acc7518f52ebe1778b391856304c5d78c1a94170e9c1d58a0aa74313b43338d171c7648c29cdc21304122832963c3b7073d4b1639193530cba4b1c9628c11897e12e460882ef18dd4b16963865d258a4e6c06380c10aea156c10c86510e624e9c17780cd11722b9456b8ad915ba16cc9d053a78432194439888ad15862ad455b8abb0b66033c9d0d14708264d1a9cdd2c50aea4b1c33384ed043219743a180a91a2e48c4038939b0ede20b49dc85e8a73708640818575019e033455b538d8aea21ca9c4c2ab0546018c71d52c7a58a179c27692c6a0230aac151806320214e1641c8700a64b4c94450537b897e12e4653537998f24dde1778c14a6e72d6c1778b3aa58b13b439193530ae64b129b2c3cd05de1e5461c86b3191d4d7660683a71801379e6f385e8985b30b41778c9ca58f15d49635355828613d29a9c3bd1f453fbe3958731076e0c1c7f7839ca6a3378c77c534d8b7e295a9a5c16102ca3be451c4fe38312061c7f14e3b80820202557c2ef155d28ce9a58e3b06de0da4519534b949628141b08a38a68f1cfc57a533385de085c93c8a8107562b0a992c98b05de24ca990c98905de24c298fc89b113a484298bc8bb05de22ba20cc2cf08313f8e5208fe314ed4b1e9638a04a6032b8497ac2ef157d4b1e2b88a02a58b3f4c5024c2998520bbc64c4fd395c60bbc5604fc18aee3f0275ac1390a6136be00980210191345e0068d169a1719e468544ed9b5e13b475a80c500f6197442486691ea64be275ad3fd22953aae1e182ca98d30f0c0aa81d089db4ff42764b0b8e561cc475a46218c42185ca244afb95f610545854b199d562bec2578aee89db13b432e865b06f23e3c8a544ed89da0d746d7807b20220a8c39587390e6e)) (q (ReplayFast.packedGroup 6 0x410c23b91929df308449cd4ebf8d7a3d42756c6bf1df138be1b48e2e9d4719649974a4f8dea293a6c5c6f71b15380e3628e029b8718e46e147cd82ba1f3242dc3bb10b5265e2ee89968bfb08bc2fe416b825605aa6e2c06500c249825d1c0651b890d9e5d18ea306ce31e2751c35f06da31021b3c36718653a6e894827321d139fe13b911c9cd718c43084c0b981639fc7358c789cff0db41b88ad69cd70dac5784ce3802200640424a7b94f6338a368ce610da2234a730ce611ccf233c2b189ca9cc315d42ad87529c972c945d683a5176d36fe6df91fd087248326dfc445085a4872625ce9b1895365e009801b01093536032884899bf10b4222843f2439219e43392d50a2a13f48624c9588de45da640c1f30b2931b623a907498d740a42379026985330a48114c3998724602628c47f0902461a625d0e7233609dc8924c39a1c209dc88f42678c66099a60ec2b9258d2ebe60e8bae985b155c5ef4ba3979e2edc1b18ba2974b2efc5d2836317d530ae224843124412d660098b58985343e423b90fa983b3a347518dbe97f32fe41c24c1b90a2403a608c619222d2436455890d0aba2442605ca9f179e0dbc5db4c0185163ea25ffc33717f30d2419a4baf97ee3f445d78f9297ef2fdc94490ca97ef0a3c13a912897633f441468f92975f0a3c13b8fa8889f113c226843f1f91113e7e78447230d11062208fcf233611248c34441975e11042278fc8975f3f44221918896b3009411a815f06692a0e1d28a8296a32efc59683a517612d3e819855f0ae22f7a5a3c38506363952568cad10ae22c062b98aaa95a32aa42bb8bea959b2b347f68fe508823fa2566cacd089e11248ef4acda3ca110c8fa4ac98d224d5255fcabf231e10b48c44abf887211148c14ab7956e3f442239188956f11442228fc8886b2adc21a91890856463a55bd187231a10bc8cd4a6b94d62ada541c1870f2127d654189f4956f499c8974a8386de2a0a44fc213119d134e269889f06de2b22446cab711192abe6db8fc1155d2af61b1836f158d2ade568836f1f212ac66db8ec2886b10d42209182955f2abc58b4891912215dc2b88ae09293252446948b186de0d8c4584aaf8ad62c0a53dccdf0aba2c122aacd4d0aaa2c04581411983d607ec08c4a7994f211ec23891dc94f347c423791e294d7499c109820d1521293652683a707562d3a526cc6b074a2e2a524c1430a6d28fe15c819307760e7a17bc5a705ed28de3788187140528462b689c2941702a41654a039d5a1c1a4facb4706c22a4a4f9c7830b9d227e2698c4a91233fac571488da5ee23523dcc7b9074e0eac5a847b9971a0e94636479588ee474a357ca0d14990b7624c846681e71c8c07992f505b918866cb91d489db171497442f78e820e9c37992fd28090b7639180f3043e197432d872b05ee0b749e48fd30f2a4c5c39e84ed11722acc5708ad70c22086460885b30bd220a44018d1926c62b7c22987ab09ca13a491d8ada89db1c8c10f8795019e3f4c39e93170e5619441778217115a2afc7308ab50c2216cc2f488291006124c2298455157a1eac27284e924762ae216ec2f70e4603cc10f865d0cb64b1427682110d5e0b7453c93c3277a4f2c53586110e46087c64085dd25fe1cac39883c31f32362c1658c5124b64a44310837906163be419892390d4e1a142cc85ca8c43302c1e6872b0ca230dc6d8818d19261eac2728f9e85bb15d432e80f307864b14165925b055a125417b8723043e199c60885d70d5e084432d84ed0e5619449928b59175e4e5c9bc86210c221cfc2d98d8b0bd2314c41486f10f62200c16e8d190482325471f87ab09d24d92357c2f7042219a439180f3043e197432d92c509da1cac1778e610d5e29e49e193cb14d64bfc1b7861118260f0c6c582cb17fe496c1d391ed20ba49e423c87e10e2b20e4a0246af85ee19741778e6104221c8c079821f0cb64b14276872b078612542ba8621a64a2d649bc86110b66362c600935d27ad0bde39180f3043e197432d84ed0e560bdc4fc8a0713ee280c43989f1140a27ec43885b30e7a086c25886110bd220a440193631a32114c50087ab149e13a491d89fc85ef1c8c079821f09da0bdc7358a4885ef1c8c079821f0cba4b14276872b0ca20f0c165925b05ee399c1b7857514f6295498f8d8b147e28dc1d38379237e11cc8274457912212c444642f7a58a03cc10984ed04de115c2ba83c3042619743958a7b14c24c7c17b83a71b1628fa22bc3c3092a1c8c10f865d0cb61cac328932514f22d645d78a3114ae184439f80d90b66362c9a385e91482104c41483a70f621882079c6af01e61c8c9a984570e1f2a1c1778a8088af13b49628a0b01e6115c38783a30d5e1c8c9a993c90e2a1bc432e8795019e17747e9873d0e62082c0c387b906f24e0c42b87070b7e2b5c1778ab48f734f2438a86f10cba1e542ee873d0ca2199c808835d0f72502c3588aaf15891ee69e4873d0fbe215c99987070b7e2b5a3cacab705de2b6238acacd05de2ac2387c2cb0cce0b0400b923088af197432d83b7092a199c3348457002a0fec00e80811cfd1abe391935309da03cc4f68a0713ee0eac3978a050e1e19744fd85dd0e7a27c41e6887110e6196c328873106f23fbc3088ef91f1e27d40b089ff030e1bc4357470f89da27dc32e89fb0bba281439e89f1079a) (ReplayFast.packedGroup 6 0x497c0f681750bde170c962840b1dfa399298bc74f0a89012e77e84f90822012c28793170b06145c27f8dd2833306640144efd8a26143c27f8efd0b063bda2a2c54526de506c219844d1a614cf6274934c8a8b4cf42a2534d8d7a3c5299ec44b0c5a4cf22a2c545084a02f49b24f5d9e7a12a40fd92890c2115162a281751eba137c9a6840b26df10cc21f8ee4a69b15140ba8f5d09d2137c20092c50bae106c9a68583081618444d189bf080a1fda9a6cf5d0a8a05d426f840b095a3d7420d85450a8205d426f840126f210fc9aa865d107a038468185d5155e1d24323873b20224a1a9a5c62d1c824d527aec5db0bae272c2a28401095a4d2c9b786070cc24d322a2c5db0bae12b42a289cd13963d749a5849b26de181c9a6d34d22954dbe2138e4126cb00349289355889a10fc6954f5d8a8a05d42568f5d0b3207d49aa883c9ebb12b42ed85d70a8a1cac9b2457b83e607ec2bd85988a8b05d42568af90a8a1cc4395849b27f2152a2a2c4ad15f2106c1fe81750bae3d740fd883d0a8a16249438013119e4944298856d137d15162258545267b4de4a0d844d1a9515162568af91eba15142ea81fd0cda1cea7d4c57713c13d762568af908360ff42a586bd0c22004c9289379095a2be42a586b907fa175c31589e10bae335e2bb88ce893b07d424e859895f315242a381fb0e6212a244cc5d90bae0e0e1c18cf282eb2be42ec85d719ae05d467985d90bae0e0e2bb8b1082eb175c57c85d90bb633a444c86b90a9605d40a385370bae17642568cbb25c2506c25e811914e905d6226817503b6506c68741758bae2be42ec843f089a22642ed8ce90d722c442a5817524c631249bc85371a56010c040808507060a7c64983611d71335e2ec85d727412be657c8a6f8e9e17642ed84ad25d629ba66acfa90d723d7257cc4ad11322be42a581eb26dd2dbe99e83e095f312b42fa87210e621ae42f792eb2612497c2cd81ed16de20f457c4b6f913212b4390925f03d615241fe86c10d7a499257cc5dd0bb2078c0ef871318fe2dbc52f8ca315f2335466b836f07564f0ea0093a7a6e20f82932d0f90c2132f657684bd140132d665e84bd14ed29be53784bd19692266932874f11314de622593a6913349949bc84ad080217642ea85db25d6497c0f793c30cba48ec2548899097a32d44cf93c89133175491d84010bb2176c44c8a6f2793106c30853c38bba176465184bd14bd4e9e21f8f02a6f312b40f6936ea4cb4e9c2ec85d70bb633a493285410bba334c20d89d708024de430853bda836046a9bcc5d90bae32ec2ed8ce90baa138434693bd19c2102c67984050e924de29dec5d90bae176c67484e10ad633829d3c5d90bae176c67489d70bba334c2008f3d09c24e86670939b8ada2c42932c5d70bb2177466984ad24ca175c2ec85dd270e334a9c5c83d270f038453a84bd19754e0e0fd854ea703128c252872b27014dee2c885930e564e2a995c19f26554de6681873aa6e7226c25e89a2a6cb20f4070935d94e212f465b53558bb6175c2ee865d199920962ee85d910494d4658584a29ccb197441e4e479cca391c1678e8ea69b1d248ae8672a69717742ed85d7196e333425e8c6514e14cce25e8a66a65f028c23653258e62126c2a74fb1801e3ec2315c62b26431af43084ca999521a5c653482599aa1a5c66b47f78a1e3bf22e0c45f035a1fdc41285c0a63f076c29a53178a2e375a981c5dd0bb202443278464a6031d2489b52ff8e9644da97ec01902bd4bde367927688bf17742ec845e89ab17642ed867709a9117e047845ea58b4b1421f8f08a58b506c96252f5835a170226bc5d90bb604ac26b482388be1fcc4114139827200a296ac74f0bdd4b1e0328084a58b11346a952af8cfe0c0a068c61d01a11fa610d87e88ec3049c09281290ec14a4e1e986bb0e750d1e3568731068e0904173528f814a11b237ac65f0ce618b481a92bb094e029423685e30cbe0f54971935f23a648ec35e86f50d2548be26380df0112457e0379292a2bb19043084fbba45e09b2769d15d22be10f47dd4e27a51e389c76952938c721092947cfa51f3610bc7ce52898d8215321a8c26b06a21cea941c18726864e1ca0052778c36507a91dc68d0d121cea91cc6bd0e761a342a7523188d6496c0719256a43b14742055035986218b481a806f011147c6317826aa3ab082410589f8a3a71a0c340873aa3270bc410b84b7260545fe0aa815922fd460e06c92ae9d374bc41638e9aa3031adc35a8610a2eb1d341bf9282a253085c89451378d721b8a897c21700e60bc4894d3f3020d43ee261865d0e9e19ca87cc02108d943a60548092a18b150c84ac06d084d413e35c854c9d37037c2854e7f9cfe3a6c14682812195410e31a873aa06704b41738665246d40a6a03802922fe018c173502384e20a1489b50118026006c041500f842e0f8a7bec60b1ef93fbe30390349fd70cdc1978687063139fe8ba8e7f21bd01a6213806910793f8e0f681f5018a35e4634815901b93f4e121911e9f830b649b187b590121ed27d4c74b24bd054e323814d8e9219ca001c153000605327cfc22904ea0144712ce25046d3e66095812923592c861d38b209f2b1efc6bc85d29f2306b40d890949f1f0ef49514e6b87fa39aa7adc0a528724f540144bab96462f0c1d48baa949b293493b4f51a312))) (q (q (ReplayFast.packedGroup 6 0x234127c2f50bf217dc12782b485eb08ec17a87970bfe1e9c15a42f585ea08ea250cdc301d6457a24dc195044217140ea441d8d72151a0f2c6a30c21078e908867283333f8c95b405d8c5a1082025c1e30096515425692d500b905d60ce819880bb078c20585d702ea17742ed8ccd0bb2334c02584ad09be14a4260941b25c2046402e93930f05078e0ba935526f236549b74175895a05d439081e51e1a4d3420e81e30bae1d2453441e583c605d402581e50e921aaa0f2c41d09360794533804b02ea10742ed85d7196e126c6778751191a13e45bf85bf0756299476c449b809614a425041e582ea1d3c2eb85d902ea126c0f28b110bae17641b787511925079624d857b083a05d402586950e3217640f287130bae1d4467a8541192515ee02586950e361c4c22586d28a831c7c426884f0f8e20e438183a307560e9c5c18c6724663d3417d8b491891126e0ba874f02ea17642eb874919e510763a7817483c7012c35381750e9e012c20587270e461c7c2ea8aaf0daa4de20bac04b095a05d450081e3083a1a14340849b0a8215ec2a54541809617642eb8ce10d46226224dc04b083a1a140f185d5095a151424d8af8883b12b40f18541174e107450081750096175c5378013137e137c2948af924564d5496386470e092e9e20083ff07fa4d42537d34d0c21150620e81e3140205d402585d90bae12b44ec8ce113ae147c57c841b1e7a2e9c9c5441d83c6280402585d90baa175c20e89d70a8229bc20d849b0a8a2e9a537c1e3009612b4537868515f129be25685d91402175c20e89d913ae078c79e84a903f615049448ba68a83280420e85d902ea175c670804b0d4e280420e85d70bb2275c4ec8f3d0bae107450085d9095a4e2a24fc5230a9510760f18a0102ea012c2eb84ad083a4dec9c0868509be15044df8e6b188620f220ec1e3140205d402585d50bae10740fa8201093e474c62187290d82165426f89bf174d10760f18a010096175c256841d14de1a0c5d382330462268c9b989e525e224b495b88f70b7e391a537c5d50096078c64184ad083a28040ba85d7174e29bc4df4c838d0a16540f981f7264a474a537c1e30096175426f859503e607dc99291d30e761ae40f184ad083a0ffc50085d714d31844382ccd713c1078e50085db0bae33bc0f181751402175c2ed8cdd0bb233a43828b7f14cf06540ad8a6707860752533c5d70bb608749ae47058096078c0ba8a010bae176c2ec8ce90e0a29942ed85d714ce3b62532c323065a0ca42ed85d719ba1aa467683bd191a2994533c5bf196d29966eb8ec51c2a3abc1b7836d280600ec09492ac83c705d450085d70bb633742ec8ce90096171c6778b7f03c61c161d183ab07523234630819f0df20e7418f83e883c7012c50081750bae176c66e85d919d2171c3538b7f196e33bc294859b13961a5438c81e303be1c4c256870510be1e1ca0081b714e211f42398c6524563bac3168ba694034cb45008a650b8629ba532ca0102ea176c2568a6525d6299a532c5db02ea280465580ef26652806256925f03da10740f78a01265a05d42ea84bd14d2320c4cd89990cba2992641d32d140229a425e81750bb232b2534c0ef00961764256851f0b86335465e857719692806996804b0bb212b4534851f0b8633549758a770aee2802534c1750bb21754256925f25d607ac0f78c8314d1322e2ec85db19160dbc5844ca9833e1be41ce417582ea13e420584a1a6de4d2c9bc449d8c5a39020bac49d02ea12842ec85d7270d12860ba81ed1bc112760ba81ed095a497c0ba82010baa012c25091d301c2175c2568c43093a128c1ff93731eb9127639485410939310e070820103f61754256873b18860ff420d85d726e64a1a621c54f0b1e128a250c17503f61cc4250854c94b7183c355441d8cc2106c2544175809617642eb84ad02ea310c398841d0d0a152c0f5925f273510763988f0d09f2391420e8a5b0822004c7354a5b94b63cf2621c17500961754256883d0952151420d82e894b717642eb84ad0026275c9aa92eb01010ba61ff926482eb13e402585d50bae12b432e883d09520ffc20d840b02ea151430892e304620ba42028e5b1c62296c49682cf1cf1296e2f7858319aa1aaa2a2d1d30d0a296a0bac4ad0952107420d883d07fe012c2ea85d702ea15143088a6514b71a040fe854a8a8b175c00989a327fa02049aa417587fe1a142c186110bde268a025c4ad258a05d42a2931724be07b452d8c4300963992621ca5b0a8a12b498b925f03de07ac0ba85ef0b864bac77e85d5190612f44cd89991885320e44a889318874d3453287311e7a13a42a54a65a50e4c8439d4a5b8a8a05d425693170bde170c97585dd14ca296c25e8c9e94cb1514256931724be07ac2f7859b26124bac77e85f5258a17749808629209e29946548c4319b615bc57f4c438bba078c0ef87130d2e320c5b98afd18860eac1b093c2a6034b140ba8545095a4c5c9758efd0bba0ff49d09301097a2992980c545095a4c5c92f81ef02ea17bc77e85d50d723354980858524d14e8692f81ef0bde17742ea8ca913261ae466a858509d2484439d4a6594ca1a5c531536589be14d29a6c6070c16106c7ae4efd8a8a1d3c25685450bba176c9758efd14ba12f46504efd8a8a05d425685ef0b864bac2ed8efd266632aa77ec545095a) (ReplayFast.packedGroup 6 0x2b8c10b8b1b0e822a4c96487af076e4f92426c5b710330ea4a0248058b662bc2266c74f25d21034a0793fd15e2166c2e28b0515fa28142598b13080a033c22a86ef099a2c3426784150afa201424844cd96261bbc22a84cd0ff6120a266c4551006205c68c849109261bcc2be8ac10826194456984cd263607ec2a447c395e22bf43e18b170fdb1d3c98447c38b661cfc2f48829102e1f0c7298ae28f8716cc2f382ef15821f0c1e188d511a61fb456986f31626171c55747ed8cbe28fc9a482b927561bdc339862f10d11f0e32f88d511a61f0c569931b077607b491a80c710b51f0e1d383c323e51ebe58d85bf152513be26d84ef15a62c4c3d4c3b716851e56095898f0bf6308209cc04302711d9e6428c8d0aae2b82396c3af1a2609ec6f6471d83e60e7238dc741031216ac3c846d58b3e115436a47058d7e0c2c1ad46d58bd220642c046a3877a1a8c58286d38e9a0fa61bf83e88d470ef436392a3155d188e3a883e88c2b12e442545f78dee3cea2a0c267257a19ca221c27304ea3f121facc0122390f1635d86e885fb25d44b9802885e7230c45f8028856304c4957424f849e4a54888424f88e611f4881424b85d60fd2124c72907390916709820484571ca42a741a5834a414482a846f20a506960d291c908e6471a0d2c47d0f2903ee30a8c1081eb18a46e18e0281df0f4c0b78e1101731aec1ab408b89864df202dc4971b2900b61d48c4c800b001473b83d107aa00b422182c7058235cc02d8df9006e110c1d78271046e1e5c3cf87770ed203d474f80fb017206840d88efb02420f541e894391dd20fdc7d885211dea04c404592ae817337e401b83d507a2110ca1c8ee9011e02e407780f71afa34a207dc3d507a2110ca1c8ee9011e0fdc1d183af045607bc1e983cf1b724b2c0d5812901721d541778245167d03d61e883d328820c7c18e8ef51e0e2ff46dc405b87a20f5473b802d08860b0400f82c71ae600141d183d31fd639dc1d78df904e200dc0028eb7046e1e7c3b483d907a20f5422194391dd2023c1e983cf01ea02e402d8e9f067630bc1d783d3079e0cec61d40f59bf2001475b8e7707b200dc1d7827104820f4c1e780fd1dde016c74f833b174219bc151405b87a20f4ca20832528ae3bd4783867509fe4bda016ce77075e37e4138800504820f441ea83cf005a3964a1c82c71dd20b046b983f7011e00dc07d805b1d6e0f645fd8b93046e03d415180fd0cde3bba07dc3a307a207bc1ea83cf1b724b2c0d58b3516660e9c59e405b9ae600dc73b83af04e20c7474f805b046e05ec3cb80070f46092a02dcd73006e39dc1d78271046e1e5c3d1812101f6016c19586791e0d03ee1d78271006e08dc17e8f9f1a5203d40778d7c81eb1e6c3db879f0ed20bcc1d280b880b735cc73b83af07a208040f783d517220c1400387af1e020a7c694811701ee289a016ce77075e37e413883a307a20f4c1ea82ad059602a407a80931d3e0e245f8833b1d6e0cac783861b0cf208e43cb87a70242069415840059cee0ebc76682c51cb2110c0028d2900a209ec1648d73005a0bd46fc40059cee3b3400282c5088639641d782c91ae637e4127803704e23ba411680578f4e1e5c11b40059d9a0ebc1208f01000a0a8c1648d7328c239dc16284431cb237e46a183290f2e1e7478387a7106e0ad43018327049236e2002cecd0fda39dc1d78f0104fa3b3416284431cb2015c774822d0f521e9c92a87971bf200144134057a8c202a473b83af1e0209f43118d0307a208041e281ef07a60f541e78453287e39642218b91171e2e4c6fc945d006e209c17a87970f3e1e6402d805700aa1e9c3b487571dc60ad432580fb01de047405c84ad092e08340c38997172d03ee5c98a1701f618fc5cf83630e8a398c93c424fa87e02a46fc803728c20ebc10081ef07aa39dc2218271049e016c7718d950a82125c75b8eef023a0a7c07e8a16849f39641d7844304e2093a2a0d43f08860f4c1ea8d95092e3bbc2a085f707b23b343f680fd144a0d844f845f7875e0f4c1ea83cf17e628a419d80fd01ea3a7a2a0c5411b2a08040f785f7092e1a8c14f8e77023a3adc1ec82c91d991a8e6ca849700ca08040f78edf023917de6ca873904021756263883c8a83365439c82010a8219bc41e457b8c36516411d4541875e08040f783d307aa0f3c24b943f023a110c0548bf301ea0cec74f4443875e0b3c72c43f586be090c88e41ff9f22405c0d7903881772d8465985b7195d013e0278e1680a7178c2f2805c809f013c02992e11dfd014e02985d51a8d014e02785df0bca353c221404f809e014c2bd80bb040607c4337811c817707fc2218efe809f013ca0d8d4680a7013c6a3805328363bfa029cd8f006e187411d879f0fde02ec68a8052817713e4289872d1ec1013e02780538e3a3cc2027c0531ec2186c6c7804f050e3a42027c08f07ee013c01b8229047617543cb8eff0eaa15040ed8dd880a701c46c780370452080c2ef81f10bca3a4408b80f700a63c641fa871d1e62023c2ea8eff0bee02ec23984cb1e7d17de02787670eaa150496f8dd880a72dd42ea8efe809f178c2f2805100a6013a2eac5e30bca11242188b1500ba3c62221c5e51e7e11142158443162a3c646ca8d468a8304ac09485408af72c541448e908a833ac43e18f4a807b00fc01e908885eb)) (q (ReplayFast.packedGroup 6 0x200c2188810816732144bc8889019e25d42598219171e166c38880ad130602d447285c712fa101424140ad971e166c4448219190a25e44ba84b3019e21bc1f884550e22121c24180ad0166264439f93ed0dde20a441586d51006205c41c818b1022124c2be87010c4a194c33b86190f1e105c3ae47118ff61ffc401882d0e22124a5c7c5e7190a25e4265888912ea12cc011801507fe4f6c4c18b8f11ca03247274ccd85720b2a65ec5c5171d32d64c38cb50ae2262a65ac5591957320c4bf4c858cca0ff41ff80eb095507560f981eb03a9320e35c8f0c98fb0ff41ff865d0955313632e84a2985f07a42f94b8f832a4e425a8c0eb24a51bd623b899a89430ef41bb8622808b31345a88b8f189a01142508c2f22be20f437a8086989329541788c768deb30bc64186f518761d3c38f93b300ca3b7c62a846d0b2a137c5574b8f989a01142509243168e320c0bb8087245e3a6c95b89f296a348bc0434b118e9e2b4238ac71517d615ac5ec47158ae215945ed40459a4a31346178c830dea4e3c9698d9500ca109463e81ed03f6481c15c8c850106011402180410c6a038c0fa84130ea21d3c90382b9055a4b4c33882c516ea07444f98b110e2a2e3c5c8857116a12e3e5d68bd1164a2f347258b8e962331245884c858c6a0f5461d873b09964aa42f985850a95320e096938f0dfd1bd6043874901be48bc37a903298fb4e3c42482e698df1cec2c78c4293e727cc2e94c6787523e9a626c27d010d312e24b846a989310fc6254a2b9456300c1768a44988748ec27a4a6f94de286a61dd2a10ce52efe3a792e897372e6c1778bbe97f70c1c1ad4b478c6a1b14720427d80ca365c76f8bfb04fa0ff49da8b47187610943038ad109921d3c0f14c3ba5362b425a3c06527663b7c5fd827d1b862b6c5a386ff2536452a5a3c3850d8a29945a3830728bd30860cd929c983f0e9ca024c0581c2131c08e4bfb84fa4a825e2c5b7041e4c325dccbb9204e00e48814bb9806e00fc8314b938c6a1ae47204af9888a001256dcadb1ba22be257ac5850df509f6610811527ba3084263941b099212b413e4aa1890211dc796427d8e92365437f827d0d5244da13ecd951b86104c13e8b9315422e6c2b98a9695432a845e28bc7153e2f445e680d90cb2084c3a085af15e92a865508aa90ada2f62550c747043616b45fd8573154116b62d985ad17b92e4e5c98bb917862a745df8c3b176d09f62098b1104fa30148038c1f18fa32246428c711877036432c85b31d39307e202900718f631dc63782150b5e1cfc06c865915e9301661d8c0484fb09f41758ab90ae6307a61dc405180514e62c78538984301941fe8749185e19cc3168d951c8203846104c2f8cba3532610c7491dbe365c7a9811d22ba29a40f7868d0c7930460328ede98030c6419743e9877a0fa25fdc0d90cb23aa2537cbb705de2e5238acbeb179e288410c84bf17f629bc9038bc117de1d1c2d982b90bd22ecc41583a70e292fee51084bf04322e7417780cd17822fbc9a0873f0b66194432e8af517a92406483887905de240204bc0971d952fce342833497e31b147854ba797822ecc1d38bee943f27bc2b18a1e972f0f0c0ec4b9194f247cc8ef848120b92e3e39f85b71f4d2dd69c7846a969350e41db8f5a96872d0c854851321612d0e28a851723cd2cf65e68b359d4a2a7a599d0bb0a1e42da13ecb110a2a144c13e8b3305260a2457c90870656435a599c27d21aa423c8a6832b15b509f613c827d04e22be4845832b222d2c5e3a481e2945b28b417682eb148d28b660282f114592c4e2e985cf0b0614da273c4e70ba52c4658890d104fa4422588c28904e2450a515c2f105d628aa586c1ed05cd2c16697832e95fb0efc95a4af995b6433413e90f695b70a2481140f38cbe03ca569c6a315b52b0639087310ce505ae280816a94df1d4496e45d581c219742ea4a698d72152a533c20f0b4617a2532c6c51ca922fe28f88be945316242364a27a51e4aec2344a258a7e46a250bc58908cd280627f91ae931f125c928800f08d5234e33b9276918715dc93b48bf8d0a160c27a4899819e17743f187e50efa1dc40f381830346040242dc16528b638ba0dbc187075206da0ddc5ab037521360ea944703a1201696f800485070b3c14147c38b06333a31ec5e326cd13be3038648899b2c6c2668b17109a2b8c4028a050c7a2a4c2db83ab0f8603ac57e84b9109620ac3c092c909dd1f0e2db865f24ae4c6c1568ad325062bc231ec84d15c6201450284cd1636216c4028a05099a2c5c0758afd09722134571863d1636132c3e1485b8c7a2c5c32f931b15a61bc41d38af1097e16cc9864805899a2c5c57884bb10b62a4c58d84cd162e20144268ae3113218f439f85e910521f4c10e865f01be495c15683d511aa234c98e82bb018a490456986f1071e14240c68b130bc20f0c634927b1af1226632f83a7263a2b4a42dcb1b109a2b8c1d584cd162e16dc32f80df24ae0ab439f931d1f4e2b4a427c0a91acd213642693b51409213658d84cd162e1cfc9b68ad3109e20ac41c8e53109a2a4a427d36d099a2c5c4278e531525213e10c8b1b0e7e16dc42580fd27c91ebe9af8318899b3a6c5028b1b1f1e2b8c3a0821715e2213c2668a930f5e0eac96481bb27ca2d0c589484f9f1e2c6c42784cd84421332427caf1140a) (q (ReplayFast.packedGroup 6 0x2352097c27504e23f0a042c3ff08024b44042896126562722042c20d031206d201ec3fb07fa00f40978321010a46bc21691b6810b00f409781cd0afa08fc04283a3028e0ee4304860d0ea623c4111832107f6100426c90eb209246b401b88d289b30ff426c842d209611dc4ce42238412166c2ba89cd0b8627244ea81890dde1cf45014085825e07341dc832706420ff4200854903d63c343908c830d320fec042842d23424a14446408589b23c343908c8307fa100434c801d07f600548d490ed2096468c223861d08ee22347ea87cd0446021226cc3fb07fa0ffc8d5842d236108fe190823e8773009c00a815e847f08fc1fe83ff0802157c21691b121da46cc82591b70c3a19dc96b8d14847f0fec1fe8401144a46b2097c03d0afa0e8c966812f06660d741e183b7077a23bc4e3895d02da083442987d519ed04be966857d118e15f4306802707fa0ffc200812f1386158c4dd869906324cac1dc85d0825f320c2b089ba807b15f4196832906460fec2008615007a14fc11f90eb2092428c8d080371f3204bc0bf8773101a13642fd9429050a459a11fc615085a00f61fd83fd07fe46c48d490ed214a412c8d1803d0c3a08fc955812e8c2b0fec1fe8401235a10b48d9457d880215f427e85150c2a0cb419190a68c2b15f428984fd07f610044338321237515f61fd84010afa219c19083fb080228048d6457d87f610041968323214614048d642af83f21cea0ebc03f0c3a11d415781d68a1318746f844dd8d760d52182c13107120c1492692b0899f064c1cc44b98bb6176426e43eb87d62232250c61d1a010bd601b82f489270c1c1aa83530e521c72245c7290e3e1b9a22bc3bd0c450946313825087db2b6c73f416d82da26421a8c1cd0a6d05b665a835111ca0fb42e4816c87db0d445df88e486a30fb41a893fd11110d4620083ff07da06dc4bc83512656254c056891d01b225d42df820b016a12cc0c5877f0f0a200c3b787ff1d46040c218848887db25d42df83fd130e0fb439f820f18ca31f444480cb016a12fc6f3807511750fb64c3820f0e7e25d42df80ad123a0ffc20089791f6617a4414882b100620e468c8983265620644a94351930625d42df80ad123a122c22a922d103a201c8a28d18836f0ff41ff865d0986128a0b6c97d0ada22ea056c0ad276a3a6c65a40ad815a05b47c78e5311f215cc454416d815a0d4422b816d036e0ff42008f8f07da253c4f386990aba27521f6cc8507da12844a043ed87da3e3c64d84a1128d0fb69b684a1127506de0b6936d08ae082c642801d0c120ffc2008339079605941de8f8f092606dc4ac89690bba033c25c884b10521d7c0c2818912ca166438f872b26a60fb41358b0c836f166c64281b70ae626ca0dbc18702ca0f2c10585dd019e1d7c0f3877f0fae06dc9a180a925b5124e1de89e70aea1b4c4f5416d88ae32140b680cf118905b622b816d094222ca0b6cc85091e4db40b68187116d123e2ee88c482db32140b68833118a23647c7861511a105b61e5833926da082c306801d0c120ff420087d90eca05840b6848f04d6236445b87532686153c156873105c5123e306860907fa10043a9854f0e424d4a22bc4571f1e227222bc59b091e21dc9b688850926115c10793c11149115e642845689271bc4452448fa2ea4e34450448787f610040ad853286a30d4405643e98e9a0fa2242c3fb08021aa4298441786fe4a921a8c0b3077a1d4432f936d07aa183400e860926b6188c0f481ed03e24e4404486fb06a10f263788bc481671d449a940ad8cbe32144bc888907fe10044ba80b312a64cac4c18455015a105c05a88e507763332056cc8512f202b44c380b312a60f244ba840107fe4cac4c1845500460fec00a83fd01924c6c2e48a3f03f625f4394854f12fe133c2029204882f0fec1fe83ff20da10b483143c992ea10041ff932b1306115444484b3082e12141e49074890b008c00a8bbf0191105e05480b511ca088495c40b3816626421e4c3fb07fa0ffc83690630cde10bc83c40b3816602b44c38889190a25e44ba8023002a0ffc3788bbf11ca032410580b50b7e0ea40c590770efe11543e985092722260a059c0ad130e22244ba89910166084445d40b38b360f2464289790966033c2ee83fd07fe100437880b311ca02d40c383a92506062c156877f0f0a1f4c40b875f0ede1bcc0b081031306142417185990e52153c4bf816d127e094c03b89088167166c1e48c8512f212cc06785dd07fa100465e898308aa1bcc0c6881d10421d9440381610922152424240ad911232144bc897509660ffc2008219171e166c05689832656254c4c8873f0de217a44158781107202cc4c5818b11ca171c4be86970e01062e05a81b6816702cc64289790316123c2f3888912ea12cc00e801507fa105c32384cb1212020c03b8ffc882f32144bc8b8f0b3622244ba84b30432264439f85e9105620e4414840107fe02b44c1932b12a6033c2ee8417127e32ac20083ff2656254c1e4816d0ebe15440c3897d0b8e239220bc6bb082d062e5c7859b111232144bc8975096608644c8873f0bd220a420083ff015a260c9958953019e17749a3940b0316121620a897e882f1d2437887010d2a3b5a0c5c6ad1e1902ce059873f132102ce4448c8512f225d42598b8f0b36033c10c8711016612142f48de71052) (ReplayFast.packedGroup 6 0x4cac98c896085f714040058023002a4ff4064422f8cfe0c1200ec7412251002e117800b003a1892117c559001506d622591fe81af1054751401d803a002a069c553133502b61fd83fd07fe100429f4085935a1724476403d91ea17241a2401d87fa0ffc0db93fd082e17242e1801d0ac222a446688c510e6105422a80b520d90076013801d004600542b082f2801702140058027003a008c00a82f3190615dc4d3400b87fa0214786873107fe10042a481fb095607cc394859907720f2c0f581610e42320c34c803d0b360bec056925f27fa12b40da80d3119a2314439820b0015034e04283fd080215240f580ad036a3c34390925f095a4ff401e82fb07720f2c0fd81610e62320c34c859b0412034c00583fd080215240f983ff1e1a1ca42cc8c830aee276a005c3fb07fe11545dc800a81a70ff4786873107fe10042a481fb0956320c2bb89b4801706242ec83f10016207441088070fce1d949b180cf10fa2284440856a815b00f404282fb03420ff4786873107fe10042a481fb095607cc394859907720f2c0b08c830b360fc41fd85cd09f20c8410480d313c6276c4da84b108aa2ee4005881d102e201c41493630bd224cc3a380ac81a705841fd83ff0aea27644d984551772034c25684b31ea62272069c1890bb208241e583f10016206c40e88210f92201c3b293cf26c6033c120892f25a62272005c189045e21142bf87170262508c4cb881501a6035c0054321845e0fc41fd83ff11a2235446688c5091e1d0c1078189096211545338bb91052205c3af857f01a6035c098875928450bee641823f05f615b4468856711a90bee1fe8f0d0e620ffc200854903f612ac0f987290b320ee41e581610d5a320c2cd82fb11a2235446688c5091e1d0c258845511b21bbc9fb87cb106a196445780ad06c60d1a17dc3fd0802152417d83210aea23e44e081eb03e60f0c9db432187fa3c3439883ff080215240fd84ab03e61ca42cc8c830b36278c47e89db136a136441488170de63cdc4b642239906088c2b9857713c508fe64181b5047e15dc45485c9118d08fe4e185c911f906d664181b4810b13f404289d50746166c2be89cd0b92170c478899d139206dc0c489af08aa48b441093fd0f12500444b4085810a274430686090aee1d4a042c23f11e200f42cd832102da275417d83ab07f6100435485370662051c1ae808526e20772190c57d2546273211fc5c90ab6430a01ec23f007a0c84478850189fa1724861855b09fb26ec30686090ada1d4a190c03d0642155c01e832109fa140430a855d118e00f419084fd0a0218542ae88d5007a0c842ad84fc8c2b278c4e0855b82b61aa496645018ac6156c46844fd91f2157445443218642105e2b08553118d0d162a989bc864317242b088a8807b0c842af8321047e00f484d89d509fa105c1a2899c882f0eac7c7816c868b02d41fd83fd20b210b482b4321847e00f41ff8623064227441a289bb0b8626744ea89c9082e06dc4d7845520b602d427ed3fd112d105e1d58416868b13f41a2841689fb0fec200850109fa47848d290a909fe0c948f3434587562752190c3210c4600f430a856106890c86311803d0642188431384770ca6269c35485c307f6100429b81470da6105e20b816c8da726840c489ab0dde166c10687411405194e31384fd0dea0c8227ec4010a0213f428991a7215e0c948fc45578aa2155c468450187f61004280851523c114fe902853f23f5189e1fd83fd0802478429f91da8c4708fc31189cd0c4b15844684623847e1862310c3fd0802416429f905e8c3315642bec60d0c1215cc3a9434587562362190c3fd07fe10048f4853f23dd08fe01e83fd07fe100434c8f0d0a92320c35687210e521cc40b081f303d607ec2cc84ab06420ee41a287cb0f8e1f7c11f88d513b626d42be88fd0412062469f8933015a07744f5457d99060ff4200854903f60ffc7868731095626d40f987290b32276c46a86ad02c20ee41a287cb105e13644f185c91421136610a89a713d612c49f6423f807a0ff4200854903d607cc26c857d0aea159c463823f276e22a211fc59b034208fa2bec03d09b20ff4200854903d607cc2cd88d10ade27049db823e89b33c3435683fd08021a6464187210a9207ac190816107720d143e587dd03f60ffc39884ab03e61ca42cc859b0c1a13642be86190d5617442bb88c7119a236446286f30d2e115431088b68c3317242bb88a88afb18642be85c911d11866013801d00460054179457d8ade266a26ccf0d0e420ff4200854903d61ab434c8c83064205841dc83450f8e1f7c3e581f307fe1ca42cc81fb0e6213641fe83ff0956009c00e8023002a0bcc4d08995041206242b58d3f12411366786872107fa10042a481eb24be12b4356869919060c840b083b9068a1f1c3ef87cb10121f740fd83ff0e6212ac0f987290b32166c26c88cd11b20fac46244d987fa0ffc25584010b3208242b584d90afa077430ad2a302d915f64dc8d1913bd15ae05681dd24f20e9498d897089b324dc492892b07d7115491643b987fa10046418699116615dc4a5432186ba0faa11fc22307fa10042a481fb07fe3c3439884ab03e61ca42cc86990aea23e44a389a513b226cc1048189079638bc2ec885b0f96033c06c87dd113a24bc379931d12d1088e64188d50ae223420dac56d0ad6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x238417592ef0596073e0628955097e220a0b3c0910a7e032c0d08bf502ce073c0eb81e1030e2544482896709e20bac2db87df0f620c8438b82db04860e3449c43218ad6032a0ebc53f012206845fa8167039e0c843f2885f03ae13c60658741041a33941758495120a244405493de83af25444c286f10e7e075a190c7870a7e02440d08bf502ce073c1198321130a282c6b343218f0e08d42b38ce50fc220e419089670b6e13c40a393e70dd90c863c383210acf032c1758495109e2442190c3210b6e16fc4d14501828e4f9a242c5db2731073e0d093fd039d0c8667287e110720ace3a08c1e82cf14fc04881a117ea25bc0b381870a7e263448a80cb05d608cc19082b313c90c869fe8915019614fc4c682eb20220c847e343df896626a2159c74714161e420b3c1870b360acc4a6816713ca16d44d441678a7e26340b389b7098608d411885f103d60d6c39085ee82cf08d41188a6513a6083448a80cb05d60f341ef84ad0be207ac11283531146235c1ae8cfb00e6059c44c43df8196036432c83cd046a08c49b18997101605843f3850106a50ace29f898d122a032c17582311fa5024629f80cb046a08cc11f839b0732156c375818503d2064c159898d122a25344ee88ff05d60d7c121809107be16042d489a887bf032c40e88210f661f9c8c1927d136e503c4f24091856624542ad894d070e032c121853f131a0bac11a82310466092c048911e856708d411983990326156c1c3853f019608c41ef84850ace090c2be88e305d61254304824b0123432c88c911b2562193c04882b30f5a1e9c84687bd0f2e0cac2bf912a8c13032c175823f048608c42e6d281224515fe3e0883e8afb032c29f823504660e640c983df090a156c2b38243047e0eac4c085ab059608fc4c080cb04624a042be9149224e0bb444385d512e611544bb457d8b9e4ff46d74567927a0eac46f4485920e0eac46d43df8a7e032c2b383df048612122b3c23504660e640c9839b0dd6156c11f80cb127a250c48188df05d608342d5933e87bf14fc1ef8485846a08cc1cc8193047e241c48788db0e82083424243df8a7e08fc11a823307361bac1cc819303d21c7c065856711c623cc175874106be0f7c3f088390e0e166c2d085f311ed159e0058231046608d41cc819303ea0e6c39586eb047e14fc065860f0c16159c8a0856b130225cc2e79265227a11544bb84c3107915ae175820d267d159e11f85bf0b56267a29fd29f0a7d156e11a823104660e6c1cc87291c71155e2d9890a8aa7296c5ac453f8ea2087c0e7450b82c20d4a280c35d07b913f646b857513d10e3630782350462182c532838d06f61b421c6c23504622994307860b09ba1b4219ec6f104360f2c2eb8187109616dc41487e90fa61d7c19e838c89f708d411991690712454226cc0cf2251132638f92e889270e9c807448f86d644ba065c0cb082b08c4119920687fb05f46b540cb87fa246c119841511ba083406589350e820eac1658485015224a448f823f27d22462242c233059602a40dd40cb923e0e8c1fe891b082a237410683c7046a08c4242848f092624b426489350e820edc48c818705922064285929b1ea6215c43080cb12461f4c3f385dd19ee0f843af835d067a0d4c48b4493926a0e8c1db89190de2105446e849189762f12247c48507fa246c20a88dd041a21ec05a89350e820edc98c8918890b105446e85bf12691056242892d082a121e2cd8bbe890b105448f85b3126910561e1840112320ff448d83ff10f6085c20a892d0e8e247c25f85e9105620e460f8934882f1bc499f44158016247c1fe891b0c1e182c0098bbf0b9217144938411126a24a493283a7097a10148ef91dd098611544914401846a08cc1dd84ce87ff031424a43fd87fa23744569175126215bc2ba8927274624b21fec3bd034208cc94f8daf059508fe0cf823e87f71c2c38687088333002c0cc43f58c5e0a7496140e181c250ea1f8c09b26450ee6334867123a50c1635b863a85ff0c1417f843f1c190d1e00586f722b90d1643a807711b50c8648a807711450c1617f8ff108663fd217fc43b089a111c8fe41ff83fe410217dd05d23e606b4856423f846a08cc37c83a084470834105888683af16dc38341cf9b5e12520dbc1ab0f2905b622183f48293207c3b5885881a71f3c3cc40ad88924582042c241092500f6909906908f24822013c2531c7d008e32c82fe802b4e14415400b87fa100400580151e1a152439081eb0be6088a00ac00b0c1a182430c80230ea6273400a93f5090e27442b789ba802b002c30c8023139a089c0b686090c1a1d4c1fd83ff080223c400a84f90a6214cc24289d106560cb4192836f13aa0eac8de91bf233e470c87781d72381005601188f10c1218343a9800b004e0fec00a84011376057c0a49015216e13ec85a40238016008c2428416804715842af88d4801708fc17d8559001608fc31282fa8017002c9fe8023007a0212011c023002a17240644085847e034c17d403d847e0bec2a993fd0e9e06dc00580a90046005406481a1039e071c2e48cbd26124d6c01e8085112a12b40b68455019e105410b80ad0922111c72b423f860a068411f8222860b002c011801501924ff4786872907fe10041fe854903e616642e742fb8a020bec00580a9139a275439f88f1041e166c1ff84010b9e) (ReplayFast.packedGroup 6 0xebc70c82811be5100635c80d487ff1cac33942af83ee0aba1f5c5a707d50f961d5871a871f09c4221438d8c0e4cf21c5c5e30a89034601f80d08713033c8c942c381320b0a0ebc60f03ad073e35a81ce86871d6c3964341806e20fa07dc61d01f50c860258dcc862b012c74342f380963bc216dc04b1a750b5e0258f4085ab012c70542b18096360a13ec04b1e8909460258f10844b0f2c6d8421b875228da0f0c3d713e9075e35f8314839f181c78d41b98e823b420d9ce8d17ed063e0c78c68831b0d846d5418582da432c86f827f1f25059e1948022825f0f0c011409192a2061c471408b8a2649da041c08b0b6e020a045c8f30b4223da041c5ab13ad01fe3ef87b10fca0f34066821710b20d0c0f340738e82403c6728874804701fc03980230116059c048802302ce08c41508233092a14fc30782350c16020c0978bf507360e6439481e903e60cbc1988553031a0eac47d8daf0a5a149c08885f10a963982097c4950036004c097416784620a8424a853f0036004c2ad8bf5025f031404040918a7e01cc03f80230309022e039807f0046125411892e104de14fc11a801b0c160244097808b02ce447c8bb833b08b61e5c3d1825122f2109c532818482cf0244039807f004604bc0458163092a08c415092e10a7e032c11a82ef02ce44e40c283550cde2d1c89f842b2275061645880831291059e13780cb046a0094118860b0466004c19d82cf22ae116c3cb87a302420944158915922b643141a9887f065e0cc4062852702bd022e06582310466022c870412f819608c4119909322d9022e86d82cf219d008e1ae8233092a14fc06583cd046a0de41c0808b031a1d041d581b3025e2fd445388fb11be08fc1cd839902ca1ac494088f30dd606142ec802302ce23aa097c495031a0eac1d38235080222d44b5812f066a296c2ba810512cd063605480cb129a235c4f4821302ca1d14358818d018a228c17783e50fca1dc427e856f19fe27944e284ad2761063629f80cb079a08d41198bf5047e0e6c1cc928113ba1bac0c285d9004626dc0b3c5d51b5d022e04588d70aee27a2082c74f0819022e24a8741020a06cc42987e102ce20e4381808b0e0d059e11a82330dd61bbc378839b11c222d44b5812f12c6126c2ba89668117125408281b310a61f7c3e980cb079a08d434a86fd066a059c2ec85a70b4a06e4097818d01160e3c45388fb11be05946d582d50ebd06e620088e682cf04140b3823f080223ca0d9c217042621c406288a682cf08d434a8335020a04bc11a8695066a059c47d850f0115059e11a8695066a1a5c0458577114d022e24a80a90196004c062815b0822266444985b3019a0bbc15389bf22ee11bc045412f91c222d44b5815b0ade256a082c741046612540548235041a07743f287e10f0e20e408285bf025e1c0c34a8335028e06cc0c2818707322552097c23504661bac378839b12a9041611a81b90a020fea03fc07300fe0e040414091819608d4118823322a64594167912c8107191c0b1407f8a7e262429f8577117101ce29f80cb003608cc009809100e6020c4838951092a04145fa80c5110e0bb40b3812f0712436413a807f1f6d04be11a801b0026437403f812e82cf08d4118823322320e2488d4105892a14fc483845301960b3400d8231020a0bb444385d512ee059c86782871f5a09f4418913b091a44fa0b3c0cb04660b3c13890da820b125429f8907046230e44b9866f25c232548be408380e6114c048853f019608c40eb82eb010612540628bf50baa447c8708c3904ea19bc7e3917d25c236548bb917908de12344c9408383ae024406582eb010604140e7896f114612f406582eb046213ec3379011175d04161d3810502ce2552041c01b0462004c88f90e104ea020c7e341d7812214fc06583cd059a08d41188233122a24140f0874103ae240443c911f1cea453c8b280cd042e124c16b838b0fca1f7c0f3940b02c20d04356835b1205075e24a80a90e82031448588db041a4fa20b3c4bd110504160658741074e220c066848f116901ce048853f02ce01cc08288e30a7e241c06583ff110e0bb411881d6820b14fc11882db020a2fd40f083ff03af12548088baf0cde2c1c87c85cd21ca09d47e641058a7e0b6c0108105044a45eca07846a820b14fc16d808b892a45ec94592811b5e1714045407382ce024429f807303ae0b6c08289e5074e259a082c1d703c204143a3853f17ea032c1ff81cf0b66228c06684bf091e235a0e7c9a9074e2552082c1d70a7e2fd411983ff05961d1c10d80cb015204141d381cf26ea220a082c0cb114626a4066810483c324541d3890483af14fc5fa8233120e26344c2873f05e60b2c06580c503ae0bb4443407382ce14fc0658073120e2634471898505e607841768495018a221a179c5b312e5078629f898d0e7e08cc16581d7819602a40628973110e033410c8105897e04142f4407382ce01cc47f89e5092a02a43a380cb018a26a445184bf1ac501ce29f816705b6032c118874103c21f943f087711072075c190849501520e3406280731136033410b8101223e09d487040738196009400d80210026086c2d9888b019a040403982f2871b23dc2d988e68643155c48842db81960b341758901092a031446d41e187c64bcc44f41d78e82059c0488707019608cc378890512ce)) (q (ReplayFast.packedGroup 6 0x78c083c64309b9040605786e681b31d8c14040d78312176406786db07d503262308a85074e2a1a05bc5650ada2bba057c6a509b902461e181988107370c31440738546021a028c319063619f200dc051019602bc1768023046a08c400d83bd076e0f0c4b7886d12a2238467287df0f6201cc49c824b0486059c193911b21962164895908d0c36195c32a841080e708d41188a6508a6257c45a856312d5006e02880cb015e0bb4066802307460ef41e18083003623fc47186f100e61f943b880770202041c99f847f11cd006e01183c31b5e02dc06480af00460ef41e1808300a2032c17680cd004a006c010823100260bf405a807f2532024205bc0af00460ef41e1808300a2032c17683a3016e1bc499f859b0b7e16dc0288493134619bc33685ee816f014405b8387019602bc1768231135202d4810902f048609cc1ee88d6816f008c1e18dae815f01441378023074602dc4518485076e0f0c3a080d681234084989902e80a302bc02888a28107085c10588e280a302bc06c80cb019a020c028802307460f341e183b7019225bc47f8217030e1974048831502a627a43a2900f0fca079c0c5816511ad062e0648023076e235c1b783dc81b3032c17780c980460ef44c640af810602bc06580c905de04bc0288023077a0edc4a8865d0122054c4c4873d11c6082c012801b0042004c17e85bf0d65032601183c30046006c0098875111616fc24283b70e82220c40c88610fce07741ae80811ef502be04180c9015d035e43a807311061f8441c88190b7e222a057c88b015e221c01183a307860edc43a88830b7e083420b40c98106024401183a3004a006c010801301920f0c1de83b711ce0bf44aa820b0de24cfc2cd85b725aa268a064c4bd0026494404880230746008400983c3077a0edc064903f016a314447188e1042e105a057c01b0462004c1be8f208123006c1188013015d020e43c802307860ef41db88db122a020c483890519ca1f943c3807f1215020e06582cd0121016605a8d6280a3008c1e1805900a2020c47584b311cd020e02c805101060f7c4db40838d5a016402884b700b2032c01183a312ee0bbc03987e5076e1e1c4ab899300ff082c2df818a80b3223c02884af111501460118059025e014403f8083076e259a041c0230106035c1de8023076e254206bc0230746032c17792ef0b6e16d42d18955047e2772041c0230746032c470823f076a23fc471808305de4bba03fc05111060edc0114051825e016401183a301b2014443a889b0436221c97785b71145014601183bd00fe086406580cd01b20e1c09780230746008411880d725e61f94164877108d6041c03880510c9e16c40d940d78446238a03fc05913ca016406c89b1025e23dc3568985030e032c32c85dd00460e8c03980d70e821f7c03f940a81b304bc02c80cb0046036417782b304520ef44c242b380460ef4471422980460ef406580d905de088e9a7898c81b304bc02c80cb111e226c2ee80d90436221c17588791146221c43a8187041e008c1d180cb079a08d4118884b067a20a443f83790a161d7a10dc3d70909035e01183a3019608d41188985136225143a08a65201e272c3f2880901ad02461c4890105d6221a02cc231012201648088879175e16c405bc87901960bac24240598122228c447812f10ea008c00d8231002637d4443822307ee0edc4418059015f19bc04082a480b321d40c3874104de21ac01183a3019608c444585bf05664c6410d8fa710be02dc05782cf101234fc8698ea300b204941144091825e1ab401180cb068a0bbc4bb83b712a2024406582ef11c6082c4c680cd00460e8c012801b004208c40098daf05fa16fc05a940125061dfc3c282cf10061dbc3ff90311d46040c244866f08261e2a1a2c12f068a0fde097801b0042004c2358daf010201461378023046a08c411982a5054219bc193903f224a45448b490e71f9e46447b4909d00a202341fb81290451193e06580cd120a245446d8907054e02d4485438981960b341768900868b1ab401183a30196194c177864f0e8201cc6b187e50ee2207c1a280b513260e2448546ad877a008a33cc42d20e5198e75e83ea8ca7032c118890720222ebc17685b08c9f08c48088915175e16c6337928c8aab15542d88a7a8c6301b4423462b81d200a2313c0c7018213ea312cdc3094e457a311c62d24a20034007842708da17f430492688c43186c1468d6d283a08e2000c001000e053a114c2291c4918662e185f303d61e0a30ac6312085002e0058b168c23002c5a4460d80164e5209cc00b0271079600581e48c13002c94345fd801618aa0bac00b02e9078e00581e28be3002c81445cd80163f8a2c0c00b230115fe005917e8afb002c998456f801645722b5c00b1ba9064600581908acf002c79e455b801635ba06ec00b01b9155e00586628aa7002c9d5454580164ca229fc00b2421143e00588688a03002c56544fd8016491a27dc00b249113c6005923e8053002c01444dd8016184225fc3ab03ba4cec1fd44958d1a161427b449384622ebc1378d96891f00ec246c67924ed121601183bd110d0f7601183a301960f3411a823107860ef44a6896f11fe228c77c898d14ca061c06683dd13a612143f24453846a08c41bd84dc8887110c2b88559139d110e73389e0882304a433c85fc8503) (ReplayFast.packedGroup 6 0x2ab454e83e5154d052e0a58003080a3e6203cc03100f10d8e5978b1f06c62c8a410c4fd0709207e30386aa9037206c886843b1f4120762c0856f07ba1b9a40dc44d08663e7240cd065085a41ba40bd14b0f12192235dc6bb06f61ba2409cbcd0ab22f22408c6a90815202e532915f0c5120268a5924b22be2992403d26d04c91fee5d48bc306c62fba24ac4950a6d1f760648a948fb317dc97147d78d1e0cc23eac1150222008c0c893b68f9f4a241364441888211f4237903c8f9b112c8c446a78d4e2aba3e5d4350aba2af456b455d8aba50aa3e4c17f03023dfa3e3c3890add1f0678a81fb10791ef637783568f6735f415047b183f6497417347afa78a2aa23d6c07514411e2e3c582a08f2b30249ed8c028743154c1d047918dea431a3c7c09b09551e2e31783cc827b0f741ef8536827304e4049813c8f1318b4944478187a2154c125476b8e6a07f42a6476982ae00a23b2cd0b181e508a3b1c6f707411d762c086e28eb71cd40fe92608eb311bc83b47538ab22b723a6c56b09f6081208bc1ef0402045a3a3cbaf15a10ffe38f83fe8e8701ac132473b85fa0f3239bc11302160812399c6ef049509ae033826a8d13005c344472d8e9e492a392c35906360d6a38ec0af1b35032e16680cb07aa092c17386ef0c6e09aa38dc65f059a032c1ea87490b02092a38bcf71088a3de2388c56117bd1a2600686888e1b18f436084dc8e1719e4830843920d11c26882844b221119e622286788e071c0c880843922111c0e2228da4831b295c4fc8a45031a28d2370cc370dc23262380c53b0a6e173c26f914a8dfb18247b5455d8aba0da461946f58a2a145c2889214884b118421246f38de642e47c5843121791bce3798449085e3e1a379cf85087a42ca377c6c30d7e137236bc6d70dba092a376c45108723dca370c36915c1047e0f78201023d1b6e04e80ec8dab13c406e80a68da71b448f2843923b51b46216844523d502b676986d1015a3ef2368c42f08623efa35ac5810dc91ace82e80fd01ee3fa2358c02303ea07b42bf81d08d5b09041d7838909b9193e53c864f23bd1a2600c85f08383071c0e082048caf0f741c483348cab010c19b464f94f2193a329c6a7066d0c5e18b84dc8c9f47cc23a91ec8c47008c311463186f23882311c553073d18763a48db30ce518561c483dd066117be17e826c8bcb160406a4145828a500a004c1ad00121e7a2f1c1ef04020472004c0350eee1da400445e1827605e22efd0f3226609c48b845b78c3635422d8c4fb0a9107c60f281f08b5f43d48b982712269169613c828521a5168e2b9855901922c3a2d0c39705810d1e1e88347049516760cb80288acb148c205455d86c20dbc620455182360b245664441a076461c2399184886b10d46a684408a734b849de450b8cfa2b22280c5fd228d0afe15f819b268912ce30e8e1c80d701ac0338204892706f410244858d4e13720cfc19f073e0e7492d8f05265500ce019863088c300cc30a44538066188a1dcc0330771025e0198096882f00cc63744118066310a122c03304890fde01987ae81df00cc07743eb806648e21efc03324750f7601991d2879b00cc7dd43c180664a4a1dac03307810e26019935e868b00cc9d6413d806604f219ec03326c10bf601992c0856700cc280429780661b82141c03324d10a060199258849700cc39d42058066081211fc35d052e204c5d84229841a0e949d392d0840700cc91d8d9e83f307e41018bd90aba2f5a101c569185907e65518aa50aa22aa20f8c5810dcd068e0198631084906665c3819882a3049c0d1815080a7181c344835b252e4c3a019c053087e00ca029c033085a00cc5be80530bca36543378f12809f018c14e930a806700cca0d80528067178c02981f9162a00cc39b82030bbe092c14f81f107ea38cc02782e70ac215cc6118bdf0486311a027c5e50bc6014c37f8ee70bbe013c57d41f18bbe178c1bd914a809f07e458a80530066092c14f8571009e38cc03183f5261639ec1bd84cc809f15642f1805303f22c5414f8aa51cf609c46fe40338bbe178c8a58033009e177c2f086a90b95014e1418053047e102c696405385021a5439285df0bc61ccc11f8d2d22961b8c02981f1045234ca11fc403047d0a06019804f1aaa14a4696823f885a08fa0f8c2030bbe07c42f282808507080c2ef81f10bca114421d844d162a08fc0298f1305034b846ab424b8e4a177c2f187330dce452a11fc1f9162a014c69984471dcd07e622281f8845310ec2198d3c83f310e42f185e51dce114437f8d2c836700dc93b403380660f0c0d940338066166c0f881f9192206ca111c561196d086e5e885a1179500ce01985df0bc2086c65d8cc30b4a32ba10dc21b0b5e167465f421b9966168465641b38066177c2f08199198632ec2d58b668333062c5b585a116c9062e2d185b7197d00ce0c587370e4a19cc01985e50bc2119c2ef819918ba3bb20ccc0330bca1784233818b162a177c2408d81099604442248d36831700cc2f285e108ce062c9708eed08f619bc793418b9b0219bc23f8f26806711c423c8475006619bc0cc403388ea11e42388b150bbe17940d98d771de6132c6fe8e7b022234b401982c71cb900ce0188827087a1e5c0c580328367177c2f292e118ba36120cccef325c236120c5c7a3050506262c4853882cf))) (q (q (ReplayFast.packedGroup 6 0x3161c080ba816f02dc65740bb839e09fc05d92e10dbe1b6432080c3017e0314054874927fa0054164866f0cce008c94f80e1068e13749458a4d060a0c74111811f1eae0f7c53485868447008c6ca914710d61254327822315dd12562e785210c121a4a182c0930cad09fe0e780c501761d249fe801505920b1c011929f0eba09fc18f92e10d4a1aa43398111249e29341cc8e0503e629a43d2830507561d9a0ffcbaf03f1073e05d874927fa00540e786410db21b7c33786670236178c7a980e10a7236546cb824b106a15bc048860907be173c298886b10ce2c0c2b08cdc839f02ec3a493fd002a15a4011929f0eba09fc0e780af06561aa440886730596174c263925b092a07fc2e987a5060a3d9c9278451088e0eac8349209242611e463b41ff8e92008c13f8673098e4ff49d981fe892b4ff494f92d9245e29342e983050da2478c82b81ad21510c16548856d16ed07fea088305008a07fc24a4569a7fa00543a485a30ad208c45d789108b471d246cb856986521d7224ad41116ce2d1459c8b2d10ee090c2229120873f2cec7518b72862f0c5c1ce433d80fa0f44610874c822f1f64a1c4015822e005419e80c3017e0e7c24a80230bce15468a584fb0a03452c5578ebf09ba190c23f928922be0a9219ec117018602fc054839f092a008c00a85e7053e0b0e03d8111021e0424a0d84f1158204e48a5824989f6152a08bc495073e092408d86710cde131c9358da3022e005401185e7054a457c41a914a849300541cf8495253e008c1ae829f053201ec03e82cb25a6140425684c70cd219c408681150aa20b0c1e8856b057a0cf43a6820509ba1bfc2f082490c750b0e92d82c10142179c8a58aaf0586166c0cc84df0b250b0e2b9857105862b8a2a8c495002a0e7c14f829925a614042f387d5155d1406165941b00fa01ec01183ff18aa02447a98ac10c2217542f393bf13e64c9c0cc85012416111491445018bce15cc58c44958592005424a84e7853e12c6337811a892b125408d8da3022e0e7c00a926b058a19c497882a50462388441a93be892b0e7ca0d85e7064e0f0c19487011b6d070e0e1807d0a7614dc58984e70da90e7e1c0801485871ee43f44119892a14ea00ac01501774ed41c24015a76a005401183c30746046400992511b2e183c11884ad0bce0d741938329076e02ec5d783430cd60a5c37d82c30a7621fc3f488b90ad225ea161c5d30b0a14da05dc573115500562c081190cd219bc05d839f095a1d24161929f24ce1b8c34a832b0d5220443c9887f002a1bac12590e9022d0b0e08c866f06520b0a1cfd2410786173205dc0bb0cde046205dd3b501750b460028aa1012502ee3a48119095a04449d982d124ce19a42c086e30d2a0ca43548d1f0f26092c37580150b6602ea00ac73f002a17a2168c1190222179c1e181cf05871d243ae41cf86561aa47ca8f828233038408c8d971efa046c97082fe82334ed408c80e10aa21d242588091073e046c2f38fb524ce02fc235853f0cbe1cac32886d90a723fe47ab85870a02073c2a589f3264e104c3c98691108606649a382c30f2a458c16891988b0f017417f45518e9212c4070809102320e7c36c86410236047c14b82c909ba1a3494f8f150b0d0e7e08d85391ff24b741ff8541058e0b245d7929f073e2eac2a84119823203846ca93b3096214049da85878bce15cc2c3455990ae40dc3ac44b18ab2046c08f8ff90962199c3988749105609fa258c0c501c21d241ae86730c821b6416382c90c46008c25884dd07be3c522acc0e11b2e02444388d950cce1562280c501209e030c7a945598db21904070874906ba0d1c26e84b11e2a413c0fe83de896321f425885590ae62baa258c3d7096221fc2d187e890ff15cc9dc487d8ab215cc57b48719b2e04663a4887081c31d242ea8c650cba038433981ef0c821b64141887302360464164802290e74ecc6cb860908d902ee2f393b90ad202ea17ec25325a5002e12083af04621d242a083ff1582002c17e86e50d0e377a386c70d049520be0b690df1f2e09ec866438f8cbe099a0b6c16d071e0a1c1428faa8b5f39c41388df28857506c439842b08d343c413891308147028c23445a58b5e1694417487b80d609a243cd0e1282e45da43bd41b08d63d4243ac5850b9521cea0d8d9522de10ac8b8482b9056008a070cc0518ca3044070487184fe19ca437c15502b200a2436c00f08d90ba67f684391fcd046630482e908da4a043468017023229a4213427f8cb61c7213ac3af04ea09fc1398d1284eb0ebc69082751be521ae0218ce302bd21a621f84332389216e1d782fc90b3232c6e193ef084107960f2840a8313092c20b83df03121bea041c08314c9215e905903720cd16361cc92a88337181c0cd858d0052065c954484583e6029c27e48338b662112279c33509e6219a1cac395027e0c620cec1892501066e0ce819b0df505d60ba932e8ea70e14600424f849e20cc812446f88de41e22c3c75315c111fe20d8c6488f711447e5447188fe11c423d9062838714ec29b81c30b0e173a427cbaf169d08fe11f93d89097131c404484787ba1aaa422c5bf165906d66df8cdf086606d241ac3eb25121372360c6c10c750d462e783510b9520ce1278c6a906316041a3482fa1ce44941399172905b21947e4482b8dc60ca46d9482994fe) (ReplayFast.packedGroup 6 0x1d0403ec2ef09b1013e50e82ef17310056007924480174ff40058015009e1d2435d400b802a01f4337800b02e63d5c76f8f528017013c00a800b06f602e2027c015009e002c03e82c725e2020c8a5404f809e024206fc7bd04620d4a061c5990b2e14742e9404f80160054425807d0186013c00580151ea62b041ad8dc32495036e065922320f611dc90540cb88e21562061c07d25a6140c02192f125a600541308d8700160b1419a8485155d013e02780918236131c00a800b1011013e0278015098e0242027c0c31ea6002c00a9311009e0d6c09786ee81873d4c00580150186013c532835b08861bba061c66d00fa199c61d8f53283600541e993a5280e4b4c06f826101961374341868d0c120fac2e785310aa902fe7ee828721e902466ca924a8017036c086801507a604243a48091058e4bc405f8235018613f4377807d06b21ad400586870226042c26e80ef04c61512086c01506f6036a084c749046a199c3e340db8122005411a807d0dde0c24185854509ba14fc13180db0c5a492a06dc63b00ca107c4274091802a08d404881090bca036a084c2350dde0f4c333866d0cde0e247a984dd0c5e0d6206dc091002a08d437780db06160c1c26e8109021a368c1ac86392495043603e8015021a4ecca2f810f84c20222084c235002a0c2c26e830701b60244377807d1ea6046c1ac82612766517a07ac28923ad036e16292f10122005403e80f52295024600a837b002a0d24969834b046a1bbc03e80910cde046c9d9831b17f6517a048c01506924b4c1a582350dde02445fd945f00fa4ecc3a34091802a0d2c1a482350dde1c9203ec01506f2005403e80c3017e0b240eb802309ba1bbc12d857c80fb005417e83d3012201f408481630dde043c12d84dd03ae036c756830b03d63d4c60286710cd20ee4125833110760b14422410f85fa024471f8109809e19bc7a9835306b208d437740919ef6046c6d1926b0dde19c43de835904b61ab203dc43b2389005604881150446190c00a86670cde19b4164802309ba047c11182c90046024408a92e1018602fc054807b021e04242788139022e17f41244117822e452a111c091022a045c3378f530cda19bc111914a849f0f7c2a54223955e3afc0b3821da4fe15dc2b888ce822b024400a8163022e045497880df0576155c16282ab00fa197c2f883110d4e0cc208ac091002a058c08b8115017e030c15182ab1c4204445609154822b024400a81150555073e26986e0822b024408b801502c6073c10e84c7022a04341518e2100f609b431b867104820ebc2f7914b27764aa4233833c843b3d4c5608091022e00541518e2124c1073e5578117802a024432381630bc90246048821d022e00549f181cf06c904760118316822f045c0e78ad0822f045c95e8015105e506c08e8015022e4af40488111087e169209fc13f0409087616392f0823f047c30a41cf8122045c164801500460402048c117012212c20c8c82f15a105d6165817528bd024608b866f0bc619b433380910046005440e819083530ebc13982791bd906467a98816831f21a48e4842d2399051e2d783ae81230e8c08b83f5002a4f8c337866d2836178c0a3818f0c924c1c1b383b5035206441db80910dd61fec5d2849106c5063e0a381170cde178c7a9941b0cda199c1fa801527c619040e785d51b2a06440c7801527c6045c0a383f50cde506c0e785d503220edc1e183a30202244446d8915120a12ec1e441918b4a06447da835f187e12d461e41cf8c8219bc2f181a918ca21cc5c982828323093c1428440828f045c337941b0cda199c00a814718764c1c0c881a9034a2cf20d4d3b308d506461fa85a50856177a080c6410cda04020c7c90b10260fac26e4147822e0054320866d1b2e04062c08100823b11a48b74117831e047408b92d92822051a0bac393065d045e0ba818e81c3045c070418f802a08fc08e8ad082eb047400a93e302ea4bc496982c52586181c671850300861d4a0bad411023a051e00a83ed15a1024600a821d0786063c01182cb01221734334867124824ecc1608d1f0be20fdc021832e823b005406a85e50d7208c41f6890c822f2eac1d583a5176903865988b21164503762df80c5841a02ee3a08b6e802b031405d8015053e030c05f864727fa0b240118550818b02ec2738015818a005401180bb0702037406180bf27fa154206ec0bb0702005406180bf0152031401193fd0585005605d80c500464ff41c080151b46140200ac0bb018a008c165829925a6051c070807d00f60e049fe801522962abc76180dd022e496c08e41478ad64a4208ed41b05964a7c01193fd03d6045456089f30a962e442718a4d057a13c206ec0bb07024ff4062929f002a390c1ae941b01c22abc9e88741059601ec03e829925a6452c08b925b1d8629ac038802301ba04343348671067a29341608853003e1f8c3f0877d107204740a38175035200120bac2050e1a058437581830e0e16fc548411d823a1cd40fe89f305a10476011870d07ee1bac19a8695038503767a98ac1023a152c27180dc822f008c2ea847f02ea045a070c0bb018a0e0401193fd043a06449db8aae818b0b2406280e11b4602ec9fe82a5046214020e1c7411a0e214a070c0bb27fa005407088cf07023ea2070c0c501760c9c1e1832927fa0b14a0d81c3155d)) (q (ReplayFast.packedGroup 6 0x11048c347af870204723d2c42b22951e560328e3a8f27065c71047918f2211442239208844b1cf411247919ff640142178ff28f1f299442c47538a621d4c27b477d8c620a923b4d03301ce03ac21147678176291a3b0c1ed0be51d6666185a919e903fe0f98ebe81f303fc07c427b84f609c47d041b1835e06c480e47539d6a14ea04ec09d09551d360f983548e67095401447098e12427a398c1971b851c9692d82ca8e2f2c7405a8b948e232cbc05a8a20852b0a541448f9a8e133e2407b901e8deb40e48bb847722f51b863a5875c8dbb4aec9478b508db3131c32b428fa1c646241478fc881d303a413646d58182031c01442b384820ebc15946318c62370a170c12d24c63882084c06b069e04220cbd2bb22be065c7f782e08da307d40f681d08d7738ac873919b051e3f3a35ac13706b51ace23e80b50d41194632886b3088a11447fa46b38ca24834223900a8d4f29f41d58a4a8d4315dc2af8a8e88fb15dc2af89fe84cf03242bb847c80cf370c132826700ce12aa34dc0e5095518ae20d86288bab17541ad40e581ca18aa349c06709511a462b3868e89f712a4072846c827704ec1fb41d789f6075a347c41b0d811a0e0028447088a3522335c5a30a951946226843f08963fda327c68d15e913ee2b680c8814f029c27d464595c62c6c1d58a9288e7482423990688b7b03ec30d8617242d0e6e1cd83990e3e30ba2ddc6450b7a16ec5e84645966216e4592460f8e42183a311c24124860ebc2a6872108551856909908308ee489a308c00d25f9183e39487310e19183680c8477215517f6365906a88e311c438445a38e521cc439a870c8a17142ca20459988c2137227acac917e613d2287cdbd1856480421e92168a07101408943558c1216620c8cb23016a286207fc6b301fa03fc7b740f9a07245f407c8fc68237002c00d85030bca140c15485a303221d3c005801b0bfa130c33483ef06ca0f4c37783550a1e046a2fec5030552168c0c8874f0016006c1f78ac103c63c7c1b245fb8c8a108a2f4c717088e114483445a38b46140e150800b00360404281405d80ba109c00b80e908da20f2281c1910cce19bc3a78c3b05fd043608685028bcf002c08945e387261bea2f0c3dd09b912463eb84908bbf02543c74395814a0e520e5c1cb26450da650c8a090756288a0f0c1e1167e2a1c1b48b5a8bab07ec42245cd813e081210cc63b0f01083e10c820f13d90646005801b032216962f2800b003604020c8c191054216920c8c2a1032116be070924e8b4b452c701845706c9168e2d191cb08a23f622d1c445088e3f822bec56d06db15f44f7436b8afa0dbc2b5424f8f1213742fe824e821b0db41b5810c86db27dc1b68a048b2f29fc05a88288b0f287c51043058cbe0c12248c33128a60cda03dc49100f63f622beca9d05de2a5a159c155056515ae5e082ef17390a4614282911f4115a632f81b68503138429b406980d20172076c0ed0501158e52680c90aea11f2064c0c90fba2b941d28ad488fb1ee423e45598b864aa21bad455044d034e1ba80d30475143e8af850e8aaf11447f84555846602ba2a8c00b0981151600584ca830b439c7e7828b22e505b60c2882f02da372a282cf6d0a0a45ca29cc03124ed0d6637783588a1f380c21088cb0c6a0d62281c9ef14420dbc50c45018f924242278c3930e19139e3d785730e21134e35085fb0d35131e0ae87688977498c92185470a9218dc6e74491888e10b47ed447d8922314c1d48c9c81731b741ee847c8123024405c431198b231ec1d28b6a83af075c1888c890752313a238c4452229075e18883ab074a317a06dc3b71c99032e06580db03ae11c225ac2b9063112c64108204892b329c650856315cd11f637d86d688df11f4237447f88fe419c0d7901a89231ee45ad447f836206ac85b41d7890231b209fc1f303ad04ee09d813e878b1d2c1e244758e6a1c9c372427384e61b2c7a84471a0ca11e4901446985260a1488a4371a41a0dc4912444388861f348c34443887e1106222919a81eb03d487a4137826e2922215d2f910690fd61fa91cb085a474220fc5c914750fd621c844523890fb62df80ba87d70f4c39943c9a3e641ec0d590be872b2dd41a5437188ee41f21b1c45b06c608da1b3cbc90ac22a7a1b1c0370076406a1a9c4ab06974a3c6549438869315342a38171117d0d1e0d691e2867b2a6c1d38aac862f2eec5ee83ab164d0c465a68b7b074e2d52184c0430be10c1e5b48a890aea2d9a182d3a50ab50546130815085fb2f3c168c577153d0b0e13084dc857f331463c83ab16d109fe29d85370b8613da13cc34902370e2408d4273a316465423b904484c7098c139910708f24092139c47508ee40aa131d0272206120488941438a6e0cd40a1805109ed087617882ed0439088e1de8384843b303460385631565075e0f581d082a3105426e40cb895a032a01ac03502a1014e3488052831716d40c541b7a80e18320d4c4150aad065e20a850e828f06a40a340e381c60afa0b9c68f0729058e120885a829308748aa413987961d82097c2ef0291047e01d81b6823b002c043411b8016006c26e853f0c75045e0218332822b0c2c1974113945629ba086c3711495042e93882611e090426076820481df065c08e40918a1a024205cc6f5166502462898790809f28b40278bba8107) (q (ReplayFast.packedGroup 6 0x213a0dfc4f91ed21854428861b24e61e5c090815d043a0a1c144847d1fae123c7c5415d903a11ec2684157803619c43ae8baf15a2006c0aa86710eba088c377831b06b607ac5328669058a2ebc1f586eb00d60ef41db83c307460d7426181570be601342cd840b0b86210c2af86da82ab19a4338806b003605541bc82a5066a0b2c32b84dd02c6095c1c987bd07ed055e1718f8f09860e143c786ef0c76119c2ea415582aa19c400d875d0cd201ac0ab8bff070a394c7c7870082af0cd400d875d175e2b441658f8f070a0d3492785a119b2044a0aac67100361d74334806b24a2102c0068011066a0b2c32b81550e8e2ffc25a880682ab19a43388f8f09860e141a682790b424dfc21140e98e2202d42bb8a7e814328842bb89ee812b10b4800406b80d64b84338801b0eba19a416380a109964aec04a837d06ee087c1f880670e8d025618e832701d20254060809b067e12ac3be863102132ebc2d740e9808e006c99181c502aa0acc0de80e5054a12c2050c31d064e3e3c07180c10141038e99181cb25d1028619f885880d70c9c00d86710cd20b2c3ae806b175e09bc05080e306ee4d6c8a5924303d610aa071c327070a2abc925914b0dde0fac1a78dc300de3afc07140a184de2ebc00d875d064e0b2c7c784c301d2088405092e881d32ebc261915f064e0b2c7c7826f00361d740ed831d01d217cc0f5842b070a37241f585310d1a1d4c654885881d32ebc2618f8f04de17b4050c31d064e006c1c2880b0dde0fac6e4815702ba170c18280a110f6042419f92a880d719a418e8327003603a47c786710986076c1b48379054a457c15e822102b605540ac8cd925d2104439981bf0e7601ac394860d0a8e091215ec4c3054a457c0ed8f8f00361b642f682df057a32a42e884f902ba148426385b104ba137433a924f0bd21c0c28782bf07621acc93b42df85be4a441e682c10e7615647d842df85be06a415d8255098e17441c68dc88db3006c2f981e903d610ac42c8ca90bee1d4c6e44369863a0c9c927811302b60e144058dc882270da407082b90bd22adc38b811305de0642074c671099603a4568434ba49e2adc1b480e1057215ac2b88b9a81d3006c152831d064e1b643be834b01d212ac39481fb24c11b6600d80eb03520aec12a86d9155d02763be9439013a0b02246c615091a2146429843908a2400a30ac8510c2a3e9242cc267249d214e910843b20251ed67bb9083087a41c23c7cdc30f1d0b665618aff1d461ed416c42bf857e15dc56b8a8907562bca414c43b08a248623c5ccb10aee2ba2380c701155d14e687e91f70a723fa23b2d081209a1d9484246158876443a2f1c85308f710e423d45a18712178c125427b84f63e02157c3b7057a0b2a14ac461084d0a3e14a828e807b1854976803c814302842d082ae8b171e2c15544a5a45220a48044231894a108a014c23100de00a2051c58b0145215e8ec8fdf087a473a429cfd10876463a428c45108723e72427c851109e10ec8098f8b18363e92428c43908a23ffc0248f72909f488490f90bd10a2443a174c2e908a210ec8f5482d8b8e076227ec01b09fa04241ad42439472090c51846b58b9e1824386420fa3aa083c5b3424384862882271c82d10ca3e6c1388fae852b0a5471e416f803e138c124411987a6092c08c816f0d69212e299832b0a6111be9188da108d511a6235859284d74afc13582e286e331c465980c516c10a460f5824e81c7131c3c180e30df503a60b183eb01d212aa146c72f150d07862378370830b06b40f040bf830a0a4405f40f5851a11a407a428da336439c1469172908b0bb460645b5a73e16d4662459786da165a421cb29177a03145f14833a01a41fc07b919c904f1e84413481f82c609b2077c01f01de0b02081c21102051abe41986af1661066640f945106a9062e0c5819916ce2e2c2d38b828e4b4a2c392468f84820ebc33886690d1e0fda2cec399067e167241ac9f705d627c2418c16309b9158e9a0838481f3158c07c482f870a046a17bca77149629f45208a5705ee298a36dcbe717822fbc5ea8bcf05ee2eca2dad39f171a16d467c463b849618ec30446af8b6a2fb2347c25b0429183616f86da8c17171c51d4473960a0cda237c46f08e5057e30690a881db3ec4076815e8337182c0cd418b83161aba330c6610d1d1be61bc811c8d5b08cc26e44f38016006a1e4c4f909e508d63a48830842b08d4356419f8df2067a06bc20b01ad042e0858e02814f07cc0fd80a6836306c41e4420f842a083a2e6d32f0b9a11b235fc6070d7e377a2d1c7210b451cce15d8732905728cc05a81e08eb317bc15246afa12e1d622e4c1db081617240ec43a58d5e283452183a51429205e63a8b528b57296450785ab14a50bee40b82fb16b920a621e921a9043112c2268fec894b20f42528661084d1b2e8fa86cb23ed019e9218b5100cd1346268916a903b3dfc850843d2131205e2d485bf192d204e2a385490e42378a3f4cfcf231a10f48cd42fb8b4e2d5a0d8c1b105f5156e12a855a8fc7156c13647dd853e04723ecc0111bd116f65d18dc881f716f407d910b0c2644223ebd1e3094243fa3eac2e305ce0b1c36847cd81ca12a21f9c3f306311f261ca82ca8ecf1d9c53647c79d8615c42b98af08f7b007ca2f44d995162a1c39e84d88f7300142228e928883) (ReplayFast.packedGroup 6 0x1ebc7c784c30cd219c41ae801b00ae09bc14c87d91afa11ac02683a3064e0b141e183b7240e016438685a30dd6057404b8065017a020430f92a9005602b42c280910f1603ec01e8263047a1e643ab863f0aee03744fe40ad803619ac43381f30b26166c1b880b9015a037467380c5190d03762bb827315720bbc56940b9948e1cbc3b340ad951a15dc5bc40978a8e18ec20840598fb2372409e827e809b35f43ec87af0df2006c165804d00b20ae46e4870d0b4603a410c8065273901661fb945f06120cd2026c2cb1afa1f643d78f8f0df2006c27c841f009a0c74021939d0be2018402f806528be10ac1c38ca904321ca41ce81e904061b4c15f8059012d027605a806793ee0eac50340598d66157c3b286790bf9013619a8657009a14ea02bc11d0031013629b81370b86510427884f6803300640268671077219a402b84cb058e4aec00d92e109ba0cac18f832900b20e04152877d0d56058c31b80670a66452c93084df03e61632033c51f0231016616392bb00364b8426e832b06520164033809d0d520dec35b80ad03aa02e40fc841b0a9902e65d7828f0f2602562228447012902b668b8265175e19840fc409d870a18ac8a540678652006c1bb837f021d016600d84dd00b2174c35585cb0f7e031c06081c706f61b5c35b85850e8609240ff40598d52147c09d4057803201341dc801b09ba19a433882c709864a2c2618f8f25c20c7c194805904de0de41c082a504ba095c355915f081a019c00d8157070e167401580ad0e061e4402b92b080b3130c970832b063e0ca402c86a906f6027468b81230be60e6c0f682e502110276267849b01710166970831f00360e1440583eb254e0162033c39b10b101660288ab6809b006419580dd009a0ca402c82cb0772006c26e86690996019c1bc8381054a095c7108637013a0abc0a4406780320cac02c8671077219a400d84dd01ba019c5cb832902861aa41bf811282870cac5cb83290596050c1a58385175e492c0a886308287006c1bb810fa6b607ac568914b0c462eba033c3290596132c195831f02861b4410f806706f20a9412b8e2106a5019e194832b027e043c354837b0dae1adc2e588750b12152c03381fe821f0ca4195813f0da20c7c355882d070a4a3c08793ef0c6212aa0a1c3290596132c18f85d30b9e147c3548ca902760a9412b809c82772b448a584bb175d037600c832900b20ee400d84dd0ce220442b280dd06f20a9412b8e210c6e04662a3914a81bb03741c292632295037600d935b03d619ac8a540598032006c06e8671077219a426e805901c30cac19486d1027e107c66c8221068a02e435540598652130c7c780e100b21aa41c0811385962adc927811902260ae4147806b8a06013a02cc5f303d60ca47c7831f00360164152915f085601aa02cc5f303da0e144058059156d03861948f8f063e17b407086a902471744654811983ae493a070c3291f1e0b2c195804d063e1aac27c851f0b8603841c2826f054a09748af81630c6e18340cd8547040a05e409185e9249e1c0c37982bf028a06ac35985611701038600d86ef07d64aa415c92e7072e13f206ec32900365154408856524a21724113800d0ce2130c2f981eb0cd6108c035c2e9057e01ac04bc6450ac233c45c083ab191d01ae0c686b30f6901661c2810f00a301442bb8561191e2f841758c2480a30db410e8834803301ac02c82c9066a00641bc92e10ce219a432b801b09ba0a940b181730c6e0b1c3c9825704ba0e0404b853b0a6e050c0ce8585251207ec31384ab00a2173a04bc3350a16151c6e440518bda025c0fd813b070e143c3798e27015a1e4401d83f9107d006602c806b0ce20b24334865700360cd416380dd17fe0064265875d01c1006603392bb2502099400c805081c33e3c1c240dd80b22ebc9708669058e0b8c03586710592195c00d84dd066a0374265869107922adc0708143069a0462070c04f17b215cc35140dd8ce21d745d786690cae13741ae8f8f070a036c1f592a90dd6057424d80dd01c22d0a0aacb51095607d40f681fb04561cea074c2cb066a195c1c983f281bb0c5c5e38bbb164e03745ee40bb8cc21822053c2fb102d028650d80e901750166035835d003619c4334875d02aa0e8c18d82c507860edc1de80a106f20a943c98059009a06fc6e485a30856151c0538171082d06fe09e815d106101663c9867100361d74928840b001a016426592bb0bde09b439492a92776452a02cd2510ce219a4256805882af17bc2ac826c80b3102c27c800d0f2609bc00d875d00b2095c0e5405989f209047b485ef04da1ca4375861f255218642e185f3040e185442882370f361e643db87570bc6055c0df855f0aee1a843648aeb15ba016455d41bf90a2185430d863f091a46d421d8fd6831b157c2bb86a10b7e2c3a0abc18d05f211f450983ed14f902860358155077a0edc1e182c5063619c400d875d0cd2088c0ab87310c5206fc050914a837f1cc4314801b07d61d746e4815d8a76193c29b40a1898619c433480a124a102ee50c8a230e5e02ea074ca230b7e2822050c00f08d61cc419c8f6900361d740df82fd0142185442880e9046e37fc3cb87a70242057412282cd045a20a47ba42458ad615dc1b641bf881613e4398862900360ce43ae81bf04c2072e26e867507be3da430a88511186))))) (q (q (q (ReplayFast.packedGroup 6 0x1f40a886670cde19b4045925f03da055c17392d525ca515498485f525c2002c05083a3074a036c07441518cda002c00d8283076a160432440a182ae19bc045800b2836013c96a921d10265154050848b02da161a050c6eb0cde022c96a840b0b864b94a2a866d261217d4005835d0142054432092a901b60e120a8c1570cde002ca0d80b9009e022c97092d525ca3da420584f928aa006c32484dd0d8e19d440d8151089a49dc6224157a4a20034205866d0016006c31792cf23e20dec0f84151886611347e5408ba4a20034005941b009e102c03e866f0cda199c00d808b0c5210ac30793bb23e207ac2a3807107be13042b780b915a1022e928800f001a002ca0d804f0816076c03e866f0cda199c00d84e7229619042b781e503e20f7c14b85351452313426080b906f647c203ec66f0cda07bc92f808b00fa0544a0d834309cd0546005866f0cda07bc92f82010cce00140a884a9098210b4787415180fa022c24e804e80fb002c045866f03fa199c00d876b0f12137475f80bd000a01f421f8e848117190c337866d0cce002c00d84dd02a2022c69c84471c4602f4002408b8cea506c14f80051d82382401f842d1e1e12741c58f430d9e022a0a8c00b0036190c26e866f0cda07bc92f82010cce130425480bd087e00120a5c62d00d21f04127404f8c5a19bc333800b0036137402780bd8c5a4944205800d1862109c75f81fb03fa114c41e404f8cce19b4005801b0c5a13740358dc3009e046a035c3d5017a1da41ef84ba809f18b432486df0cde113c005801b0cce08d426e866d02ae052c027806b084e017400b8a4f26460c9ca2f406b9d7e13840fe884b19aa056c35a404f9b8601ac02784e30af9052e0a8814a82af0fa432441518c5a14dc14084e500b9052e035804f000a0f7c433414386aa173a09ec511035e000a018c61b00620a2c11d413b822238ea09bc29d023904ce3c6800282471c3414a41138de20ea45e2410f8a9604260118627027d020632a808081f70a8c08e40e582661cda070c03726d2358206ec26f023a08fa06bc00b0085031633284a7251e495a05ed38f206902e613d928c815b04142a240a78e9e503c1488672814b0f3c1e98364813f1aa4a1040978c3608e43ce88370d3a506433b91b8812315846394021804218bc26e809f014a007c00b800f0cde199c33692bf0fc60f7c1f582e10f9a20ea041c5c309be18642f987291c9101c625184a903f61732033c6471b9101662de808080af3884349826c809b010c1bc804d00ae0a941638793086d015e026804315820e0471d8cfd00c2017c03281c126fa4982026c04d00861942026c04d0086110a026c043070203cc339874f009a0c9c19483c30e0101360218ac1070203cc339874f009a0a646be81b500ae4e3c5ba87d501121da426081fb13e606c4065830680af010c560838101e619cc3a7804d05960a646be83ff06fa09bc1608057063e1f249198ca9073a173c0fa80cb1cca019c26081b080af06d400d8335061e137430f80570836452a02bc0fb09821c942388aaf06c613e43cc875700ae11140f084a080af48346ad920e809b0e046e2939c808719bc01ec043007a4b84054809306561c9c1e983cf00361d741c283af04821c9c1528e3b1afa0194071875a807b010c1d78241007a506c20582a51c6900f602b80430e4e006c01e8059064e0ca41e1875d0e0100f626583af04820f4439c83d507020a946be875b007a517c16084970099015e021805700e101f61ea83cf00d501c639383d3079e006c02c83290eba0e1202ccd1f002a1a0a02bc4c300860ebc12083d107aa0a946be945f058211ac193804d865200143dc8445075e39a46ed8f631c32106479940438cde006401580430ce21ebc00d8e3b00c201943d240438032010c015801b09960ee426e87af010e0a64330914a8087006433486710056132c02183c30f5e1be400d8087007a0a649c780e90e1a452a021c01928361ebc334802b09961c0401ec08705321f6400d8327063a010c9ce87c901ca0194255402b803219c40158e3b19fa018402f81c125d100ae00c941b098619a433884ad009a0ee408e801b09ba187c19482cb055a1ebc35584f90e4a0384195831f0d2a3e3c37c807106ba09bc14c80570e1a168c36086eb0c32104c03292a901020e1c15c802b00b2147c2f98207007a0afc3eb8879014e16ac0e18090807b00f413184450c2e0d8c3cc87570c7e15dc03e847f02be0d1c82b40598a7a13e41ae801b109619ac2cd816100b20afc43c80670106025c56b809d8aee31e204bc4bf01230bbc60b4083948a12fc52c4067966e283c1778b5280b3016437a8c2902be0d8c3cb879f0f3620343bb87b70122019c05a80828123411ca11905e81070be425f8a7d0aee281a033c14b0aee020a02cc05900ce191404186a7272e040c3b687fd09121114203902d209a0adc840408396e62d6c5c28a13167611541778fc080cf15dc03e806701220eac04182d881232b945628ad915be0f2c06b408387560bbc561407d93da2a545438a8b15021cf403e4059812206ac02c8b73171a2d6c5098083167501662bb89ed00b2136454a4091834e01642bb8ef903061dec401839f016a298c5178a3080b3027438789ec80af0ca43d786ff1f1e1b4c15f870b0d6619142b08b81016a29ca026c0192836) (ReplayFast.packedGroup 6 0x2a40c74007800e0ab40008a0b0125001e1568001002a0b2a000c02100020cb400083af04820c9c1518ec708ea0292000c3af000a3a4c70c80d10f3a20dc3cf87770f2e04843d187a704e251746ed819b007234141e1817b1ec6146c01a82c51cd2023416782f5056a001c02a80010bfe180c325864d0852082412681b3044a1a7a0bdc3af1d2638641388d0504820f4c1e7869506460ca475982a31d8e04a419d830102f60c0c58f8ba117520b4c33d81ad07b63d1a0cdcd91031f0054049418d831a0084850418da83611447bf418388763de20bcc28b285105ae3cf87770006068467e41458eea1e74420413580ce2102072c13501ca116203cc079000e0512033c79d106e1e7c01d867702d6019a0b7c01102dd05ce0e28015092505c61eb836a82db1dac215416784660b0a0b0c0210ce5057e3a78890807b00f433941578b02191c1c080d482a719742a841518412082c10689f6829711342258fd080e701cc15441438286054485d41438296050c7c6844d0cde43020a5c14b28363e320a8c151088e3e320a8d41b2176050c22290c8829711448644143a83642ec337843f2181046624b928a822f160c3f882dd003e19c420840fb96161eac2558729270503e620d841c817702ec38640e99b36053206dc0210ca10286050804d8016008401e804d01b31c9c06c40a186f20084928941b001a0284391872b0e72197c3ac40a1a8365154295921d07020df41bc800b004200f427c80db07aa028415283ff1582095c8a5941b25c2151c2a5879303e607ac16286ad183a074407c8675074a2084365853881b7506c90e800b004200f41c0867315821df43a7811881b31ce433940bd8ce6197421a40b9a4e2085470140af9c421f3a04fc4ab0a890166137811d0685005600587390e4e0084339801500863a9c1d740158e721c9c010867300160054054804301b21ce43938673095a002c1d783d107a61cd41ea83cf0dc637945d98243173a2f042b580cd1ce20a9c3fd4015815e016419580151d8e3484224880480b3016400a832b284e029200ac00b002a1b7c05783af04824b7c08d401580b21c9c023832b013e4b1c3b58147002a038c5a740af80b2047204fc05906561c9c0f78275013e14bca2385f30e29027e1d782410235016602c85270a5a07bc39385f303fa1cd42a5832b013e452a02cc32b008e02bca348111075e090439a82a30c8e0162057c7390e6a011ca34800b02a60166a288058814f38ec03180fa81432b043a783ff0cbe092a04bc74f25b901f603e8bed0b4e2f3203ec59f043501c618586be80d34dac42a40678cee1172016c02d062101762b98a88805b00b45a58b52805b0eac016404f809e015e3a7925f03de0084005801b0dc2002c00d858100ae092c32d80ae80af00841ff404f8e9e497c0f781eb261217d4005801b009e19ac2d1842b243a015c2e88ebf09ba059c2cc8639010e1bec5fd882e80af13a42c28598809f00843a792dd0bea002c339865b0cba10840278051010e178a027c0210016006c0b386730c0e03cc32e84430842506c2f140218016006c333866d0cde01f4027826f0c8e190c010829b053e015c0b3867507be0e241ee8067240e01a496a85f52612497c0f487631b9213e42e180a100ba313417f92e103b63da440d82370f3a20dc038847d05ed01c603884b7097a1252038c833012e186c34f85770abe1a8457b8b091576198c5754069809e015c323914a80cf015c02786430cde199c010829b00fa19b4005801b02ce0e24162839500d20a7c32b81db05fd015e027864300fa19b4333800b0036019c005801b009e190c26e80570cce002c00d804f0c8601f4010829b0cde19b41c483dd0c7a1af403b86091e2a02f40a580a725020d443e440578cce002c00d804f0c8601f4336805700cf0f7c26e40578cce002c00d804f0c8601f433680570bc201c202bc04f0c8e19bc96a8aae8043013c321807d0cde19b4333800b0036059c1ef838907ba015c03880670c1e1bf403b814b08da00843d94071a63e14c2033c067009d015e06d80b9009e01c4321807d0cde19b4333800b00ae11ac23787b280af002c00d816707ba0e243218057054212743ec81170f99015e09693a900ad036e05c85250cce19b403e866f009e002c00d816707ba0e241ef80710c86183c12786fd08da3c540f580211afa4e3c2c540b980fa199c336866f009e002c00d816707be02e4337804f00fa199c336800b0036059c1ee838901b6076c19940db8cde013c321866700d201f4336800b0036059c1ef80db07ba0e24038864701d20b2419840e9801603a40d2914b14664c2425e882b103103a63e5818e81b7002c00d8e5307ce17d40f481428173183c0a5854681430174045c4fb08cd01c6045804f0c86191c03e866f0cda199c005801b02ce1bbc1f583df07120d5c12c860924c607aca12807124be2022045c379009d01de3078546809f01dc337800b0116002c3378077009e021c227404f808a013a045c08705fd01de337808b25aa4944007800b2836013c333866d24be07b420585c325c24b947b484f9243a204c0f594550b364c242fa807d02ae0b9c0a887290dd6028406d945f0df60e8c33a838909de0ccc363835d01d202e440d8077086649dc80140e990860d9c2b0859681b7002c00d823517f60e141b285048143)) (q (ReplayFast.packedGroup 6 0x59421d8d52828717640b48f0903b6102c0a184f91c3e055423c8f5f243a3d5426b811f101e3b843fa82c502c105960bd827d0cde3d940b28f3928363c2470f803f058e39b49818e99104e1fe20bdcd9902ca3ce4a0d8f0902d311dc0aa416582ca09f4a0d8f0900b611147b2416584fa05943378f6482cb3c8ca0d842f1e1105869818e6c82af10c47914155804e3a6209cc69902710546044833282431b349ac8d0c819704840654095812a054421d84391fed05462ab91fe829f03cc0b041478d9a15ea072c2a50c620aaa000c00101c9045e00081168177000405d41238002048a03bc00100ed0066000801880570004015414180020a5209cc00102a904ce00085a081db0004076412180021732089c001049d041e000870c8203000442340fd80020622070c0010849036600081a28067000401940b380021182058c001077102ae00083f6812300041ee408980020e22034c0010495019e3c184df1901016600081bd10de0714019403584224cda00fc00f003e01a2013c05900ce00d40108026806b016401a80ab0e3e28fc91e874f0e42197c04480910d1202cc20a83c310de0cdc197868701620c62055c00100b2197c01a808901221a240058067082a0584010939d00e6095c26e83b91abd022600080590cbe002c01a8067082a02ac04483c30afe036401e8657020d03660558059006a02241e186b1018e15a420a80b30e421d3c058cab102de0502055c0670536016432f800b0166044c01e40a586de49e201ac00b00ce03843a78059006a166c32f80a50002019c07e805901b2105401082a30556095412b87d909ba4e7434783b90665029601e829b0ec2022201ac0a501b2040401a857700b2019c1299207055a2a2456b8acf15e61d146334035820203f407084c3014a0364016803501661f2c0908a8913f22b5c45e88c1158e2b3c57383c70e8a49e40c385dd019e08a43f287e103ce04e43c3883902d2136c05580b10eaa1dcc5678af30372053a090c577020303f407084c300b203640528035016631e462b8b6914ae133465383c7030e177406781210ac232e40808c4102ca079c3f281dd1989040603380590d8a0402090c0a500ce016420a835d0aba1bbc99c41138e9e1f1a080c379267103f602c865f02c21d3c070c0b30f8d036602c865f00ce105415c931b240e07d412b85531839032632f841505724c6c90381f504ae13743c0868b074102ce03380590702000420a85810c8e1d2432f86e507ba137412b82a2814b02cc033409d8ca611ca049ce3b05950246033806b80420aaa034c55b036d019e033845700ce1d4402c865f0016008401e406780ce002c034806b0ae23122046c02125b9019e0358f8f00d2002c04682f100cd02362bb89f880d70b44034c05900d2023432f809101264e940358c31153e18a42b08bc8812702740498091176e1d040058a1b042e01a404686410e92016432f841504d60ab42aa82b90b021c6c5d68609074e2f2c98a87d30fbe0f841ae86e681230274034808d0016024c32080590cbe10540488a450e8202941358a35055a0ae41af871b147a18241d38a53262a1f4c3ef83e1042627e2052c00b00d2023404880590cbe4e940358c310c5227e42b08a5080d7105432087490cbe0f0430492bb271e1b7403581668123024c17880590cbe01a404684150ade16043a48ad702021ec4035854d01210276049800b18f629641788bd081270fa4046cbcf0016331402c8a5705e231e47c7936d1ca633042da8c5716d2083c39f808d01fa4c62046cb6918ae4d3c662406980b201a45e78cc50016295c1788c790cbe4d047c7936d1ca612b46608c5702262da2034c00b00b210542c087490cbe00f4374405980b201a4059800b00b23e3c52a8bcd05da304a034c05900d20fa40468b350aea002c55a82ed13f102360058a57179e0bb460a406980b21d447d183bd00b1019e2bb8ad680b3002c033805915ad019e0058059156a0bbc4fc405980b2019c04e405980ce15dc02c40678bce13cc0ab4059a6ee295a02ac00b0e92008400d875c80a3125c2fd4039835604cc1a0401584de04745d7400785720e640fa8068800b4f1c2318a9080030054003800500020ebc120941b00860a8201ac1511df20a3200ac015000208040f78c34802b506c0004005800a001e01080d8800b0f54005800107a219bc92881db001e0b041ea83cf000a04741a1836d0036001c00081fd0e6a38d400a85a5093e014200ac11d0686001c00283af07aa38d4a098577014a2e741678fb8800f102c0004005802a3a5c0038da7000a39c400083d103de07dc1e783291ce62134a0d8d1b02fa032200acded000e369c30d80051ce20f4c1e78517002a3a4c02c85b70f3e1e740338777106e3a24a218e6f0252506443186c71a360a7c1c240159bda001c6d3861b00760ebc13b823d0f3a019c41b8e891c52510c737400783b60002002c35d000e029400083af04820012003c00706ba5082003c35d00020ebc1e883d3079e051c003941b1a36060454c8a9d06760cf473783231ce5001e003835d00020ebc12082a10d52103a003c00106ba0ebc12080a5000b506c150400195f200141e883d50002001c01080151b2211dc79994390595001e0008007004239a400a8d9107aa0f44a1c8f331db60f3c02c8e1928ba03840d0802c802b) (ReplayFast.packedGroup 6 0xcc0228349083a1a043554033806601462a2801e8067007c0518a170bda17ac01980e0808b00142ee85db198e1014650402b8bb6175c65b840519b9007e0548004802738540158e06800b0084004804525be00bc2ec85d708161594a0d84f90a5204f4009812100a2452c931801f1eb2377470d8f4f1d9206b408f81cf000a0efc76e401f80124b7c22884391a1e34c44c7801e80a30114004837525be506c009802f004204f4205852909f21594047805124c6024c2288d451a1e061469140939eb237740c28ec8811f0114004837525be506c009802f004204f4205852909f215942ec85db25d2024c46487210a96050c6758c8b1d91004e0178045004204f4004840b0a524b7c00981472836023c090c2db08a20b5a047c00906ea102c29484f92836159496f8051063e023c39087290be607a40f58549131e0ca4090813b073a00ac1338db4811f002429484f90a8e263c1948121027600ac6878dd3011e36b2028c5db0286352c7ac8ddd0876318c78e80511e69050e22884391a1e34c4028801e802704f48a5804524a2004c2d18142828f0ca40ec4143827a011400492510026003c20585290aca17642eb854b0a8e07cc1c1859508d2106c304413d808a2044004413b8bb2371c76a8e07023e3ca2090c5d91c2a375c76c811f1e9103f638f8066808b0bcc3378f0301fa0bcc00480b10016006c26e8e790cde3c0c21c8ee5008a18e408cc66f0016010c1514117892e01940aa40f788723c0a06cccad0ada2bb205dcb6d194202d452e40938b8a065411081d2811f1764123843b101e37043fa898f1b8e11e422f405fa5be3b92017c009005e356402f92df1ae9018633f8131097100be030808f09f200242918d890256135c40a8779283634240178e2c811f102c030cd7500bf0ac433781168093018402f8172807f111c2168d4b1a62125c31680a301b100de2ec85d7083a0e0a015c08f0bba176423c88230bb2175c23c92f4803f17642eb8d351a8a11e42e040098286007c004802b012600dc4c79251001e11ac2368013081600fca0d800b026a130c33785db0bae29c407b8d310872352a01fc093283634244c78d7b087a19bc6c940378056050c00f941b03b6102c27c80371ab235746848d7f10821e5c3cf87f3101a1ddc98184d51aca3624162851d1ae236340be813c806f00ac0a18009081613e40ed941b006e34d46e3803f1c0d00de01581430012102c9288027283611e401b80491a8214746a2403781ee009c23c81db081613e405d81190a3a375c01b8e148233374c01b8e0e8177023c2ee85d909aa205440787790f421fd498184650bf202ec6ce82871ac102ee5fe88411bee0b146f540938562102c0ed941b09f20c8416d82d5007f03dc01bc61b050e05f403c402b8056024c015844505e500ae01b866f017600ac2228ec8805700dc08c8009004e11dc240866f007e050c0908f591e6a386c0158797101a13547a7858308ce125c2168f1c8243111401bc66f023202ec01f800902863c0c75c8613052637ec01b86210c02048209cc42d1e2d04663378118826b168c9dd4119803e35d408bc4451b2503f62288d2a81c7120406bc4451eb102ee06b82f301531114049c02105ad012e08380bb0b1218242c28639027100fe0a1851305e6035c0048143003e144c04980271aea13e475c804b1d9e0f6401f80b51bf60a14015879b0f6e0be201fc1430a2637ec0a1801f0012144c75c84f91aea024c0258ecf07b20a14015879d0fa21f6c01f83ad0d2e0e1c1b9833901523bdca208330815313fc0a1404b85e6009c2cd804b0e321c4c1d182c51bf6396c01b828500561e5c3f993031dd6120c08b87ff0cde3bdc42e8f030cee1c1c0a340938286144c3fb403f87b20eca015c61b050a3582004c01f028635a418a8def001200ac747847909023a0473c941b131e347473e843d0cde3a52015c315005639e433784451d29002630d803700123a3c0158e7908b60c543cb879f0fe61fbc22f84091d0213e428381171d1500ae30d81db243a063409a8e8a801300ac73c840b03b613e46d48009108100ae28c9416803f0b1c0a180930cde007c7288e9525c237bc73c803f107e1e5c3f993031d0204642178e7c803f0b1c049801f0a8a4aec97080270ce219bc334800b0152077c38985db0bae0b24015867d01c629c46308cef18464fa41778b7f1ca63232071c00b0036041c2d180bb0c1218e42ef80e301fa031c2d884eb0b1e1a6a07eca4d275e493a071c5df00164d6c72981eb03da1164991854f01fa12aa015c00b0bb2175c53a8c2705de0bb4649935317c9007e04992e10ce219bc334800b0036050c2ee85d90bb6130c16492a30056297c6658c7f25fe041c17782f1104a30645e98cc9003e0324071815c80570b2404984c3004e19c416380a90bba077c38985db0cfa13b40158b6d18b64fa4668402b8016116468b92a30ce219bc04192ff027633f4792815700560aaa0abcbf9066d04ee970866f001604ec015811a81274b8417982c700160b2401082d7085e112412882db00ca024a0a1c1431b320b1c7368e1f04fa050c6cc8e9925c23c240b28d53050e10c42848f230f2e04643f993031e7105562a28a170bd603820a1c1431e7205946a981551e12055c0b28d5304fa312c24b8017186211247b2415582863ce413e898f1e46))) (q (q (ReplayFast.packedGroup 6 0x18241ab81fb006e0aaa00fc0490ce20d74023800b00424e2400d83c302320aac00f8d7d00c621bc0ba404b809219c41ae8047001600849c4801325761eec9c782c50c160954155810101010126009804b0092452a028c12d005d012e023802100261d3c9d8814f081602f2024c35d008e002c01083ff003601240c98a3f07760e7415182ab00c60c4c9ce84dd0212096c057404980160d74023802127123aac023835d001600849c48013058a0a8c1558063273a35f436882c1013a06a2023c04700270d740094047823a0d7402380490236002c00d83c325c2076c09f835880930d7457e8047009201c46e1811d0042002c00d83c309ba18cc361804b0ce201a404a92e124a2076c00781748097002c0868c0b097a0d7406e811d00361fa40f1817102bd01261ae804704be0984005801b0786012c15d886f0091012e32f800b0036495c0fd8ead09b9012608a84dc808f0d7457e836480832a242bb805d16d22d9c010800b141e01245af84b7151201d40678b6b00822a24013874122520d74023404995121d2ca07865d03d643ec473856102262d8a023c361078a2d02020cf8f16a500fe2d98be4807b1bb40c19072806f35f4a0d846d013e06d2019c00b071e0e143a8803c805f00840058072800300043ef402d8c12165427484dc805715ac17888448053058c13440238016006c29f401f85460aac031881e800300043af40098042007c004861c803f002402a87490016006c36f86a503c5004e005801b0b490026005801b00861692002c02101d100060028001002600ba002c44500110006002804100164d5c00080090a2a00ac0028251002634c408884451e3a04dc71b801f1cfa38040b580d0803f00ac00484451e3a004c698800102fe1f7475d4013888e0026015800500124b847724009803e002469582f30c0a0012004c01f08a23c0c33782f2800300140168013005a001400080c1000a026404d804700123ec4014852f064a0cb477b8eeb1cb63a841178ece8003002401192df0012001402380291dee0c941958ea100023ae2014c52724e900061798033000a011c098867f00c220543e28303067600040148e30804700cc00281c900460162019c02b00be0022016c02b000a00b46e080370f2a00b40194037805a0c8400281110067111c687402d888e1114005802d005f00846a5402d80564e740328251000a49bc9d78049273900ae216802101ee007e970800480274b846dd4005802610b40024013800a004c00f802d005617b4222803f022e008478e402d802600b400f8005005e111421684471bba370402d8d0e805f001401080d70056007c33892e90066001401785d90bb612040d68b6116ca01145b14033805a00dc0024013805a00140198013006f14542868dd6802700bc019808f006e117c3f987eb005a001425980131b3900ce01580330b8600b4002802f006e11dc013804b0a2a36a2025c02f000a11dc015801f0bba130c64f4037803e020c0024033805e0014051802b003e17742ec84c3194500ae00285d90bae00cc04985d90bae00cc67085d90bae00cc002802f19761204015801f0bb2175c2ee803319a6125c2ed8ce9000a002409c851f006d00ae019802b0bb2175c65d85cf011d00ce2ee85d7009632942ed8cb713460024028841b090a00ac2e9803280a300cc015800900a2147c2e9405180ee17742eb804b194a176c65b8b0b095607ec827805080ef175c02585dd194a176c65b8033003e160c24b841d00a3175c761404b80a200cc015801f005e176c2eb80b5001613cc03b804b14e1028e23b8021088a3cd2028c0330056007c00280090bba176c2eb8b6716fe2dc447b8a91080a2ddc28f85771712107453480f9092e1d32025c65d0ce219bc02540338056007c002802f0bae028c019805116cd028e00f802f001600142eb8a5500a31204222866f1eb100ce01780b5004e014401780b5006501de2ee85d716e2329405a8a6080a306b47474033804e00b46d4402b805a2e5c00480510056172c28f85d70bb2176c67489d70012007c05884dd083601da015c00900a2007c00285c70056002c338865d004204040218400805b007c0168545015200b401980b7011e002400287bf0ba6028c00f802b039a008c05d8355083603ea05dc1cd0046066435c86850b0a159c3388068816f00b42eb80b70153028c01680330012176c2eb852d0a4e023c2c885930e5207cc3c18cb6814700b401980090bb2175c051852d011e32ea051c5d90bae00b467080050127101465d402d803e130c0198009005a14b404785dd0bb6024c0228ca0812700cc004802d0a5a023c2ee85d91945023e002802f08ee1204797402d8066007c002802f005a11dc041c4450cde3cd2016c01f0bba00b42628ae70ada327a016c083000a0024223808f065a17141958325254a32a4016408f80664bec113808f005b0024308802d065a4e74693408f89924c12041c5d901b10116041872101f900ce019801f001219c402285270016008400d808f0cd601dc0f584970be61512047c005005e176c2eb808f01c632da047c00b003e00bc2ee85db09864ba405d4045803e002402284990cde19c4279810106561792022d25b065a0b2a019c01f0066130c004852d000a00ac00f8033092e126400487c30a5a0d2420e8721020100ce004852d0f86) (ReplayFast.packedGroup 6 0x9601280210066007e00f92630059009608e86710cd2002c00d80010b4601140838e030236102c0ed802b004a0e440554033800200ba00fc543004218e4000801f005b000415182c50f2500ae000833300560ef40158039283600841d1800b00361a542018001006608fc016801908161694256803f00060fec1e1885f10c220043f38489000e00d40c84039805600ec01c80010cde506c019823f07862cc201dc02b001600040d0803b007219bca0d82c5006608fc0cb8aad14462f0c5cf82ef0a0100ee01c800b28aa4b84000866f28360064019823f14462ab401d885702fe1c2201cc021005900ce000806a805b506c000806b000900ae000832e805319c426e80b102a1007601081b4800300cc0168029003a00840058381008600ac56080c7018200043a7814880034c240004033805a0074010800b22be00ac3ca82a4805b002c021802100564b840da802b00161e54015801d00420b1c95d80e4805700740268029005605645cb80a1081500ae015801c80530074014941b009900a6016801d0042002c02183ff06f20a94014874f012e207a016c01d001a00ae928804c8053007401082a50016010c00d802b005218c48af812d0836023491e80eb094e06a4236804d005a03fc205402b803a02842e94029803a0134928800f08160284010800b00862b041ff83812296498403381f3009211b402340018a8a15440a78000804701940a0401d8016010c00bc021000b2b0400280d5000a047411f803915a100161ff800b0036007402887230cba196c00280e1002e008c38e83848047002c72983bd1a2e0b2a002c01d00a2197c014811d0046054c000802700820012011c01d1f1e015c1c2401d86f60074011872d0ce500160da80050949008e1bd801d023a002c32e865f005206d400c80050082012c252401d8016006c019801d09ba0c2c3828a6521290076019801506f60ffc0114017806600541ff801706f6013c928800d003a008e58880b2803b2fc42134017858e0b141ff800b00a2197432f865b0046212491b80ef001a005c03692510582362c0cf85f7061e07a4795935b005613d42e8838519aa130400e4051829a158a027c2c7058a0474019811b002a002c00d837b009e2c440f1404f86161c143e48a6503f601b411840339b86490c398812d0c4a0aec0b38a2709d212ea002c40b15821474a2a8547000a013c5a74029802a00a42a08749006500a61bd80151b860ffc925874f0052003492881b4808f030c2e7818b00a901166e19243025a042c93140418076166c01f8bbf008d00fe01d859b008200fc0ad80450d524d94273404595a20106243803b808a1abc01d8b310b4e0104595403b808a16fc2d4803b17d101162dd8b270b7e2f7201dc6af0076010653f85790ac2010201dc5bf0d5e15e401d8561155901065948045165500ee5f4804517c500d610980a4804b00940b7402b8c2203b200ec1b101960102003c9ef016a29fa001cb0117d63e3c0058a21179e12f4003800b144200ac555800317822c045f5803b165e2fbc0038b9d001628840158035174e0e8c0668aab09861eb45ea801d0cb20d741b28085025d00d60058a21019a2fbc3a08aab042e0f8c3f2877100a212b401a405196021fb45f5400796022fac01d8b2f15562f3c0058007023a1eb40828bdb081610141e18fe480772f040d08bef179e016401d8051155500ee2df800b03421c443a083e5150600ea02ccbef179e002c0d0871117820eac3a08a21173a12f46b1400792260e8c5d380071a220c3407386d50d6101460058a210056197c5f78bc1165e0eac10687410f5a009c25e80b500a22ecc3d481bb17cd014605a807f0de21dfc3c287d30ede4cd4081403b97661ea45f34031804e2afa00cc0310cde506c01d800b003201aa01dc03103b619bca0d80270016010c11f8501153d00e602792d48063009c000941b0042052a000c0030042466c02d8001233a017484e90e70c2e00c401d84f90a46465c095831f01ea50a2001c00300ba42740be8050806300848cd803922d200c400184f9023a439c010919b00ba42747e786bb07f900ee010919b00b611442078fce800700848cd8003007311447e74003800600c6207805a8007000c010805d213a3f3c0be8001233a016c2919197025613e4137919b285a439a001d41b00b50006000802108810006a0d805d213a00e48b9817f0d9e439c30d803b0a2e3a0c7e780bf00f200c40bc80d30f3e1e740938125042e4b843bb8837207e000c26980f10002339201cc05d213a439c02f826f0b6e1e7c3bb941b1f9e00e4431917d0252016202fc05f22d20c6c8be80510073017484e90e70a2e05f49708039207d017e873805d213a04a40a2805d213a218c028405d83b6016e010844280b30c6c8b44055a012114491440458b860112028c11d1f9d012e25e84af14c615dc4fd40498aa249444368c4c807f01f45e5803f17d1011e2d68bed0b722f6200fcf0501bd004e024804706ba0084005801b00264e2433886690b4601a401b801f0786032435881a90122124201bce0304b602e2009c021008e0d74155803706ba011c00580212712012400983c30232107c031939d08e500de1ae804700a2008401b8e5f28362afa01bc047002603cc1ae805100920084005801b0ce21514025801f07d61bbc039825b042a)) (q (ReplayFast.packedGroup 4 0x4e74014825b2712004c415870a802300040358006801f0004005801b0b4a000c00284c3001a2abc8a5813508da003c6be925100f5001e005808700060014261866f0016006c000823f0b4a2b42002c02100060034626865d011612a40f6800b003600040da840b281e169409a914a80070044006800b00360004035801525c2102c00c80210b4a00f4002823f000602b42bb8006802b004400680db0cde0252008c0110cde506c0068031002219bca0d800d00020fd4008811d0002002c00d85a50cd219bc151800d2836005438580630a8a0fbc9ce802904b6004c4154015802219bc000800b014d0046a0d801d001b0084000800d05460034000800b0042457c87d801b0c721374096806f00222b041ff801505564e7400b8e2101d60314274854b021e07cc2ca86530ba5005e99c817700a6498a008c00d0002002c00d80150cd219c4017863900de04b426e8123006e024437b8490801b047400b86710cd2000402280150016006c08d92e124a2076c205802b05960034007801101121ab40918635072604cca2f80ab26fe1da200ac021002a00140108033003e04b200ac021004a0054000812d05450056012867100420004016812d0dfe008c00a90fb25662d3a016c0250042002c00d8001058a1cc42d2811b24a2003421190fb2295) (q (ReplayFast.packedGroup 1 0x1433880030cba003425581fb0986002c00d816d2295000600180050022506c006866f157e009c000800b0036169400780070ce219749a9811900c6) (ReplayFast.packedGroup 0 0x10012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31571 : (runProg 6 (evenMask 217) (s31571,get4 s31571 0) p31571).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h36 h44 h76 h82 h86 h88 h90 h100 h102 h108 h118 h120
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u117 := (R u120 (R u118 (R u86 Z2783 86) 118) 120)
  have u114 := (R u120 (R u118 (R u86 Z2792 86) 118) 120)
  have u126 := (R u120 (R u118 (R u86 Z2794 86) 118) 120)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31571 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3677,Z6853,(R u1 Z3 1)⟩,⟨(R u79 Z754 79),(R Z4746 u76 76),Z7740,(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5452,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2515 49),(R Z6199 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z4000,Z7024,(R (R Z189 u76 76) u100 100)⟩,⟨Z979,(R Z4906 u76 76),Z979,Z979⟩,⟨Z1942,Z5728,Z1942,Z1942⟩,⟨(R u113 Z2940 113),(R Z6371 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z374,Z4194,(R Z7248 u82 82),Z374⟩,⟨(R Z1256 u26 26),(R Z5036 u76 76),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u44 Z2140 44),Z5895,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R Z3198 u54 54),Z6558,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u44 Z585 44),Z4534,(R Z7519 u88 88),(R u44 Z585 44)⟩,⟨(R u90 Z1435 90),Z5181,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2319,Z6072,Z2319,Z2319⟩,⟨Z3452,Z6735,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3741,(R (R Z6903 u82 82) u88 88),(R u65 Z29 65)⟩,⟨(R u79 Z788 79),Z4782,Z7795,(R u79 Z788 79)⟩,⟨(R Z1812 u100 100),(R Z5493 u126 126),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2597 49),Z6234,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z237 65),Z4044,(R Z7092 u88 88),(R u65 Z237 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4929 u76 76),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2022,(R Z5790 u102 102),Z2022,Z2022⟩,⟨(R Z2991 u26 26),Z6411,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4336 u102 102),(R Z7310 u88 88),(R Z405 u88 88)⟩,⟨(R u90 Z1320 90),Z5061,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2169,Z5982,Z2169,Z2169⟩,⟨(R u127 Z3249 127),Z6598,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z671,(R Z4604 u102 102),Z7568,Z671⟩,⟨Z1499,Z5236,Z1499,Z1499⟩,⟨Z2351,Z6106,Z2351,Z2351⟩,⟨Z3496,(R Z6757 u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,(R Z6955 u88 88),(R u65 Z62 65)⟩,⟨Z917,Z4847,Z917,Z917⟩,⟨(R u36 Z1830 36),(R Z5623 u102 102),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u120 Z2678 120),Z6270,(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z4087 u76 76) u102 102),Z7157,(R u86 Z281 86)⟩,⟨(R Z1075 u117 117),(R Z4964 u76 76),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u36 Z2048 36),(R Z5812 u102 102),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u127 Z3061 127),Z6466,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4440,Z7349,(R u65 Z450 65)⟩,⟨Z1357,(R Z5118 u102 102),Z1357,Z1357⟩,⟨Z2229,Z6007,Z2229,Z2229⟩,⟨(R u63 Z3268 63),Z6643,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z706,Z4660,Z7637,Z706⟩,⟨(R u86 Z1540 86),Z5266,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2370,Z6135,Z2370,Z2370⟩,⟨Z3559,Z6792,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3879,Z6992,(R u65 Z116 65)⟩,⟨Z961,Z4879,Z961,Z961⟩,⟨Z1894,Z5694,Z1894,Z1894⟩,⟨(R u127 Z2849 127),Z6320,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4142,(R (R Z7204 u82 82) u88 88),(R u79 Z335 79)⟩,⟨(R Z1176 u88 88),(R Z5008 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2112,Z5843,Z2112,Z2112⟩,⟨Z3115,Z6531,Z3115,Z3115⟩⟩,⟨⟨Z512,Z4492,Z7458,Z512⟩,⟨Z1400,(R Z5158 u102 102),Z1400,Z1400⟩,⟨(R u44 (R u36 Z2251 36) 44),Z6040,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨Z3343,Z6700,Z3343,Z3343⟩⟩,⟨⟨(R u15 Z732 15),Z4714,Z7691,(R u15 Z732 15)⟩,⟨Z1629,Z5301,Z1629,Z1629⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6166,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3615,Z6826,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3686,Z6865,(R u1 Z12 1)⟩,⟨(R u15 Z759 15),Z4751,Z7745,(R u15 Z759 15)⟩,⟨Z1737,Z5459,Z1737,Z1737⟩,⟨(R u113 Z2532 113),(R Z6206 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4008,(R Z7040 u82 82),(R (R Z193 u76 76) u100 100)⟩,⟨Z983,(R (R Z4912 u76 76) u102 102),Z983,Z983⟩,⟨(R Z1950 u54 54),(R Z5737 u126 126),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u113 Z2952 113),(R Z6378 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z380,Z4212,(R Z7254 u82 82),Z380⟩,⟨(R u90 Z1264 90),(R Z5042 u76 76),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2145,Z5955,Z2145,Z2145⟩,⟨(R Z3202 u54 54),Z6567,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u15 Z622 15),Z4546,(R Z7528 u88 88),(R u15 Z622 15)⟩,⟨Z1452,Z5188,Z1452,Z1452⟩,⟨Z2329,Z6079,Z2329,Z2329⟩,⟨Z3458,Z6744,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3758,(R Z6910 u82 82),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4802,Z7827,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1817,Z5504,Z1817,Z1817⟩,⟨(R u113 Z2621 113),Z6246,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z247,(R Z4052 u76 76),Z7118,Z247⟩,⟨(R Z1021 u88 88),(R Z4933 u76 76),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2028,(R (R Z5795 u102 102) u126 126),Z2028,Z2028⟩,⟨(R u90 Z3007 90),Z6420,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u1 Z414 1),Z4350,(R Z7317 u88 88),(R u1 Z414 1)⟩,⟨(R u90 Z1327 90),Z5067,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2179,Z5990,Z2179,Z2179⟩,⟨(R u127 Z3253 127),Z6607,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z683,(R (R Z4618 u102 102) u126 126),Z7588,Z683⟩,⟨Z1510,(R Z5246 u126 126),Z1510,Z1510⟩,⟨Z2357,(R Z6115 u88 88),Z2357,Z2357⟩,⟨Z3519,(R Z6765 u88 88),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3849,Z6961,(R u65 Z68 65)⟩,⟨Z936,Z4855,Z936,Z936⟩,⟨(R u36 Z1834 36),Z5643,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R (R Z2697 u100 100) u114 114),Z6280,(R (R Z2697 u100 100) u114 114),(R (R Z2697 u100 100) u114 114)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4098 u76 76),Z7171,(R Z295 u102 102)⟩,⟨(R u118 (R u86 Z1122 86) 118),(R Z4987 u76 76),(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨(R u120 Z2076 120),Z5818,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u44 Z3083 44),Z6483,(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨Z472,Z4462,Z7373,Z472⟩,⟨Z1369,Z5127,Z1369,Z1369⟩,⟨(R Z2237 u108 108),Z6018,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 (R u120 Z3295 120) 127),Z6659,(R u127 (R u120 Z3295 120) 127),(R u127 (R u120 Z3295 120) 127)⟩⟩,⟨⟨Z714,Z4676,Z7645,Z714⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5279 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2387,Z6140,Z2387,Z2387⟩,⟨Z3575,(R Z6796 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3886,Z6998,(R u65 Z127 65)⟩,⟨Z966,Z4884,Z966,Z966⟩,⟨(R Z1919 u102 102),Z5703,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u120 (R u118 Z2888 118) 120),Z6338,(R u120 (R u118 Z2888 118) 120),(R u120 (R u118 Z2888 118) 120)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4156 u102 102),(R (R Z7212 u82 82) u88 88),(R u79 Z344 79)⟩,⟨Z1181,(R (R Z5022 u76 76) u102 102),Z1181,Z1181⟩,⟨Z2121,Z5853,Z2121,Z2121⟩,⟨(R Z3122 u108 108),Z6538,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z529 15),Z4500,(R Z7494 u88 88),(R u15 Z529 15)⟩,⟨Z1404,(R Z5163 u102 102),Z1404,Z1404⟩,⟨(R u44 Z2255 44),(R Z6047 u88 88),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3378,(R Z6714 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z742 79),(R Z4730 u126 126),Z7697,(R u79 Z742 79)⟩,⟨(R Z1654 u88 88),(R Z5306 u126 126),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2478,(R Z6174 u82 82),Z2478,Z2478⟩,⟨Z3620,Z6832,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3703,Z6880,(R u65 Z21 65)⟩,⟨(R u15 Z763 15),Z4764,Z7758,(R u15 Z763 15)⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z5473 u102 102),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R (R (R u113 Z2540 113) u114 114) u117 117),(R Z6212 u82 82),(R (R (R u113 Z2540 113) u114 114) u117 117),(R (R (R u113 Z2540 113) u114 114) u117 117)⟩⟩,⟨⟨(R u1 Z213 1),Z4020,Z7070,(R u1 Z213 1)⟩,⟨Z987,(R Z4917 u76 76),Z987,Z987⟩,⟨Z1999,(R Z5742 u126 126),Z1999,Z1999⟩,⟨(R u113 Z2958 113),(R Z6388 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z392,Z4238,(R Z7265 u82 82),Z392⟩,⟨(R u90 Z1271 90),(R Z5047 u76 76),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u44 Z2149 44),Z5960,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u63 Z3234 63),Z6575,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4552 u126 126),(R Z7539 u88 88),(R u79 Z646 79)⟩,⟨Z1480,Z5210,Z1480,Z1480⟩,⟨Z2342,Z6090,Z2342,Z2342⟩,⟨Z3464,(R Z6749 u82 82),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,Z6925,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4811,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1822 36),Z5591,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2632 113),Z6255,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z258,(R Z4070 u76 76),Z7127,Z258⟩,⟨(R Z1044 u22 22),(R Z4954 u76 76),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2032,(R Z5800 u102 102),Z2032,Z2032⟩,⟨(R u63 Z3025 63),Z6436,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4362,Z7333,(R u1 Z426 1)⟩,⟨(R u90 (R Z1336 u82 82) 90),(R Z5072 u126 126),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨(R Z2183 u108 108),Z5995,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3257 127),Z6616,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z691,Z4634,Z7597,Z691⟩,⟨(R (R Z1525 u22 22) u26 26),Z5254,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2361,Z6122,Z2361,Z2361⟩,⟨Z3536,Z6772,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3861,Z6972,(R u1 Z91 1)⟩,⟨Z941,(R Z4870 u102 102),Z941,Z941⟩,⟨(R u44 (R u36 Z1838 36) 44),Z5659,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨Z2806,(R Z6295 u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z314 15),(R Z4108 u76 76),(R Z7178 u82 82),(R u15 Z314 15)⟩,⟨Z1132,(R Z4998 u76 76),Z1132,Z1132⟩,⟨Z2095,(R Z5827 u126 126),Z2095,Z2095⟩,⟨(R u44 Z3091 44),Z6496,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R Z484 u26 26),Z4470,(R Z7404 u88 88),(R Z484 u26 26)⟩,⟨Z1376,Z5136,Z1376,Z1376⟩,⟨(R u44 Z2243 44),Z6026,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 (R u120 Z3299 120) 127),Z6664,(R u127 (R u120 Z3299 120) 127),(R u127 (R u120 Z3299 120) 127)⟩⟩,⟨⟨Z718,Z4688,Z7657,Z718⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5284 u102 102) u126 126),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2399 u102 102) u126 126),Z6146,(R (R Z2399 u102 102) u126 126),(R (R Z2399 u102 102) u126 126)⟩,⟨Z3585,(R Z6803 u88 88),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z141,(R Z3974 u76 76),Z7005,Z141⟩,⟨Z971,Z4890,Z971,Z971⟩,⟨Z1926,(R Z5718 u102 102),Z1926,Z1926⟩,⟨(R u120 (R u118 Z2899 118) 120),(R Z6354 u88 88),(R u120 (R u118 Z2899 118) 120),(R u120 (R u118 Z2899 118) 120)⟩⟩,⟨⟨Z354,Z4168,(R Z7228 u82 82),Z354⟩,⟨Z1199,(R (R Z5027 u76 76) u102 102),Z1199,Z1199⟩,⟨Z2131,(R Z5862 u126 126),Z2131,Z2131⟩,⟨(R u63 Z3128 63),Z6543,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4512 u126 126),(R Z7503 u88 88),(R u79 Z551 79)⟩,⟨Z1414,Z5168,Z1414,Z1414⟩,⟨(R u44 (R u36 Z2259 36) 44),Z6059,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨Z3397,Z6721,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z746 79),(R Z4736 u76 76),Z7708,(R u79 Z746 79)⟩,⟨Z1659,Z5431,Z1659,Z1659⟩,⟨(R Z2502 u108 108),(R Z6182 u82 82),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3641,Z6839,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,Z6890,(R u65 Z25 65)⟩,⟨(R u15 Z767 15),Z4773,Z7773,(R u15 Z767 15)⟩,⟨Z1783,Z5483,Z1783,Z1783⟩,⟨(R u49 Z2549 49),(R Z6222 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4030,(R Z7086 u88 88),(R u65 Z226 65)⟩,⟨Z1004,(R Z4924 u76 76),Z1004,Z1004⟩,⟨Z2006,Z5748,Z2006,Z2006⟩,⟨(R Z2987 u26 26),(R Z6399 u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z401,Z4322,(R Z7293 u88 88),Z401⟩,⟨Z1287,(R (R Z5053 u76 76) u126 126),Z1287,Z1287⟩,⟨Z2153,Z5968,Z2153,Z2153⟩,⟨(R u63 Z3239 63),Z6588,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4594 u102 102),(R Z7548 u88 88),(R u79 Z657 79)⟩,⟨Z1494,Z5215,Z1494,Z1494⟩,⟨Z2347,Z6099,Z2347,Z2347⟩,⟨Z3489,(R Z6753 u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3773,(R Z6948 u88 88),(R u1 Z42 1)⟩,⟨(R (R Z886 u22 22) u26 26),Z4836,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5606,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u113 Z2636 113),Z6260,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4078 u76 76),Z7134,(R Z268 u22 22)⟩,⟨(R u86 Z1051 86),(R Z4959 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2039,(R Z5805 u102 102),Z2039,Z2039⟩,⟨(R u127 Z3050 127),Z6455,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4422,Z7343,(R u65 Z441 65)⟩,⟨Z1341,Z5098,Z1341,Z1341⟩,⟨Z2187,Z6002,Z2187,Z2187⟩,⟨(R u127 Z3261 127),Z6627,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z696,(R Z4648 u126 126),Z7612,Z696⟩,⟨(R u90 Z1532 90),Z5260,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2365,Z6130,Z2365,Z2365⟩,⟨Z3551,Z6781,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3874,Z6983,(R u1 Z103 1)⟩,⟨Z951,(R (R Z4875 u102 102) u126 126),Z951,Z951⟩,⟨Z1880,(R (R Z5679 u102 102) u126 126),Z1880,Z1880⟩,⟨(R u63 Z2826 63),Z6310,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4120 u76 76) u126 126),(R (R Z7188 u82 82) u88 88),(R u15 Z320 15)⟩,⟨Z1153,(R Z5004 u76 76),Z1153,Z1153⟩,⟨Z2107,Z5833,Z2107,Z2107⟩,⟨Z3106,Z6519,Z3106,Z3106⟩⟩,⟨⟨(R u90 Z502 90),Z4484,Z7435,(R u90 Z502 90)⟩,⟨Z1392,Z5144,Z1392,Z1392⟩,⟨(R u44 (R u36 Z2247 36) 44),Z6031,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨Z3323,Z6691,Z3323,Z3323⟩⟩,⟨⟨Z722,Z4696,Z7682,Z722⟩,⟨Z1617,Z5294,Z1617,Z1617⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6156,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3596,Z6819,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z162,Z3982,Z7013,Z162⟩,⟨Z975,Z4899,Z975,Z975⟩,⟨Z1933,(R Z5723 u102 102),Z1933,Z1933⟩,⟨(R u49 Z2921 49),(R Z6363 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z366,Z4176,(R Z7238 u82 82),Z366⟩,⟨(R (R Z1208 u22 22) u56 56),(R Z5031 u76 76),(R (R Z1208 u22 22) u56 56),(R (R Z1208 u22 22) u56 56)⟩,⟨Z2136,(R Z5871 u126 126),Z2136,Z2136⟩,⟨(R u127 Z3166 127),Z6548,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4524,(R Z7513 u88 88),(R Z562 u76 76)⟩,⟨(R u90 Z1422 90),Z5176,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2295,Z6066,Z2295,Z2295⟩,⟨Z3420,Z6728,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4742 u76 76) u102 102),Z7722,(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5441,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2510 49),(R Z6194 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3670,Z6847,Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3680,Z6855,(R u1 Z5 1)⟩,⟨(R u79 Z755 79),(R Z4747 u76 76),Z7741,(R u79 Z755 79)⟩,⟨Z1712,(R Z5455 u102 102),Z1712,Z1712⟩,⟨(R u49 Z2518 49),(R Z6200 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R Z190 u100 100),Z4002,Z7031,(R Z190 u100 100)⟩,⟨Z980,(R Z4908 u76 76),Z980,Z980⟩,⟨(R Z1945 u54 54),Z5730,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u113 Z2943 113),(R Z6373 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z375,Z4202,(R Z7249 u82 82),Z375⟩,⟨(R Z1259 u26 26),(R Z5038 u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2141,Z5915,Z2141,Z2141⟩,⟨(R Z3199 u54 54),Z6559,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z586,Z4536,(R Z7522 u88 88),Z586⟩,⟨Z1438,Z5183,Z1438,Z1438⟩,⟨Z2326,Z6075,Z2326,Z2326⟩,⟨Z3454,Z6737,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3742,(R Z6906 u82 82),(R u65 Z30 65)⟩,⟨(R u79 Z792 79),(R Z4783 u126 126),Z7799,(R u79 Z792 79)⟩,⟨(R Z1813 u100 100),Z5495,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2598 49),(R Z6238 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4046 u126 126),Z7097,(R u65 Z238 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4930 u76 76),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2024,(R Z5791 u102 102),Z2024,Z2024⟩,⟨Z2994,Z6412,Z2994,Z2994⟩⟩,⟨⟨Z406,Z4338,(R Z7312 u88 88),Z406⟩,⟨(R u90 Z1321 90),Z5062,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2170,Z5983,Z2170,Z2170⟩,⟨(R u127 Z3250 127),Z6599,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z676,(R Z4606 u102 102),Z7569,Z676⟩,⟨Z1500,(R Z5238 u102 102),Z1500,Z1500⟩,⟨Z2352,Z6108,Z2352,Z2352⟩,⟨Z3498,(R Z6760 u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3842,(R Z6956 u88 88),(R u65 Z63 65)⟩,⟨Z922,(R Z4848 u126 126),Z922,Z922⟩,⟨(R u36 Z1831 36),Z5630,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u120 Z2680 120),Z6272,(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨(R u86 Z285 86),(R (R Z4088 u76 76) u102 102),Z7159,(R u86 Z285 86)⟩,⟨(R u86 Z1110 86),(R (R Z4965 u76 76) u126 126),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u120 Z2064 120),(R (R Z5813 u102 102) u126 126),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u127 Z3062 127),Z6478,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4450,Z7359,(R u65 Z452 65)⟩,⟨Z1361,Z5120,Z1361,Z1361⟩,⟨Z2230,Z6014,Z2230,Z2230⟩,⟨(R u63 Z3270 63),Z6650,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z707,Z4668,Z7639,Z707⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z5267 u126 126),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨Z2375,Z6136,Z2375,Z2375⟩,⟨Z3560,(R Z6793 u88 88),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3880,Z6993,(R u65 Z117 65)⟩,⟨Z963,Z4881,Z963,Z963⟩,⟨Z1896,Z5696,Z1896,Z1896⟩,⟨(R u127 Z2850 127),Z6328,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4146,(R (R Z7205 u82 82) u88 88),(R u79 Z340 79)⟩,⟨(R Z1177 u88 88),(R Z5010 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2113,Z5848,Z2113,Z2113⟩,⟨(R Z3118 u108 108),Z6534,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z517 15),Z4494,Z7470,(R u15 Z517 15)⟩,⟨Z1401,(R Z5159 u102 102),Z1401,Z1401⟩,⟨(R u44 Z2252 44),Z6042,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3352,Z6706,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z734 15),Z4716,Z7693,(R u15 Z734 15)⟩,⟨Z1630,(R Z5302 u126 126),Z1630,Z1630⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6168,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3616,Z6828,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3688,Z6866,(R u1 Z18 1)⟩,⟨(R u15 Z760 15),Z4756,Z7750,(R u15 Z760 15)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),Z5460,(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨(R u113 Z2533 113),(R Z6207 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z194,(R Z4014 u102 102),(R Z7050 u82 82),Z194⟩,⟨Z984,(R Z4913 u76 76),Z984,Z984⟩,⟨Z1977,Z5738,Z1977,Z1977⟩,⟨(R u113 Z2953 113),(R Z6379 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z383,(R Z4218 u102 102),(R Z7256 u82 82),Z383⟩,⟨(R u90 Z1265 90),(R Z5043 u76 76),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2146,Z5957,Z2146,Z2146⟩,⟨(R Z3203 u54 54),Z6568,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u15 Z631 15),Z4548,(R Z7530 u88 88),(R u15 Z631 15)⟩,⟨Z1464,(R Z5189 u126 126),Z1464,Z1464⟩,⟨Z2330,Z6086,Z2330,Z2330⟩,⟨Z3460,Z6745,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z35,Z3759,(R Z6913 u82 82),Z35⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4804 u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1819 36),(R Z5505 u126 126),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2622 113),Z6248,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z249,(R Z4054 u76 76),Z7120,Z249⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4935 u76 76),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2029,(R Z5796 u102 102),Z2029,Z2029⟩,⟨(R (R Z3012 u114 114) u126 126),Z6426,(R (R Z3012 u114 114) u126 126),(R (R Z3012 u114 114) u126 126)⟩⟩,⟨⟨(R u1 Z415 1),Z4352,(R Z7319 u88 88),(R u1 Z415 1)⟩,⟨(R u90 Z1330 90),Z5068,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2180,Z5991,Z2180,Z2180⟩,⟨(R u127 Z3254 127),Z6608,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z688,(R (R Z4620 u102 102) u126 126),Z7589,Z688⟩,⟨Z1516,Z5247,Z1516,Z1516⟩,⟨Z2358,Z6118,Z2358,Z2358⟩,⟨Z3521,Z6767,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,Z6962,(R u65 Z70 65)⟩,⟨Z938,Z4857,Z938,Z938⟩,⟨(R u44 (R u36 Z1835 36) 44),Z5648,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u49 Z2713 49),Z6282,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z300,(R Z4100 u76 76),(R (R Z7174 u82 82) u88 88),Z300⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z4989 u76 76),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R (R Z2078 u100 100) u102 102),Z5823,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u44 Z3085 44),Z6490,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R Z480 u26 26),Z4464,Z7380,(R Z480 u26 26)⟩,⟨Z1370,(R Z5129 u102 102),Z1370,Z1370⟩,⟨(R Z2238 u108 108),Z6019,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3296 127),Z6660,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z715,Z4678,Z7649,Z715⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5280 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2395 u102 102) u126 126),Z6142,(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨Z3578,(R Z6797 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3895,Z7000,(R u65 Z128 65)⟩,⟨Z967,Z4885,Z967,Z967⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z5704 u126 126),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u120 Z2891 120),Z6346,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u79 Z346 79),Z4158,(R Z7217 u82 82),(R u79 Z346 79)⟩,⟨Z1187,(R (R Z5023 u76 76) u102 102),Z1187,Z1187⟩,⟨Z2122,Z5855,Z2122,Z2122⟩,⟨Z3124,Z6539,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z530 15),Z4506,(R Z7498 u88 88),(R u15 Z530 15)⟩,⟨Z1411,(R (R Z5164 u102 102) u126 126),Z1411,Z1411⟩,⟨(R u44 (R u36 Z2256 36) 44),Z6050,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨Z3392,Z6716,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z743 79),(R Z4732 u126 126),Z7702,(R u79 Z743 79)⟩,⟨Z1655,Z5308,Z1655,Z1655⟩,⟨Z2494,(R Z6175 u82 82),Z2494,Z2494⟩,⟨Z3632,Z6835,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3704,Z6882,(R u65 Z22 65)⟩,⟨(R u15 Z764 15),Z4766,Z7763,(R u15 Z764 15)⟩,⟨Z1765,(R Z5477 u102 102),Z1765,Z1765⟩,⟨(R u49 Z2543 49),(R Z6218 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z218,Z4022,(R Z7083 u88 88),Z218⟩,⟨Z988,(R Z4919 u76 76),Z988,Z988⟩,⟨Z2001,Z5743,Z2001,Z2001⟩,⟨Z2961,(R Z6390 u88 88),Z2961,Z2961⟩⟩,⟨⟨Z394,Z4246,(R Z7268 u82 82),Z394⟩,⟨Z1274,(R Z5049 u76 76),Z1274,Z1274⟩,⟨(R u44 Z2150 44),(R Z5962 u82 82),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u63 Z3235 63),Z6576,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4590 u102 102),(R Z7543 u88 88),(R u79 Z647 79)⟩,⟨Z1491,Z5211,Z1491,Z1491⟩,⟨Z2343,Z6091,Z2343,Z2343⟩,⟨Z3465,(R (R Z6750 u82 82) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3764,Z6937,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4827,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z5599 u102 102),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u113 Z2633 113),Z6256,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z260,(R Z4072 u76 76),Z7128,Z260⟩,⟨(R Z1045 u22 22),(R Z4955 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2034,(R (R Z5801 u102 102) u126 126),Z2034,Z2034⟩,⟨(R u63 Z3037 63),Z6438,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4364,Z7334,(R u65 Z434 65)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z5090,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R Z2184 u108 108),Z5996,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3258 127),Z6618,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z692,Z4636,Z7599,Z692⟩,⟨(R (R Z1526 u22 22) u26 26),Z5256,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2362,Z6126,Z2362,Z2362⟩,⟨Z3540,Z6776,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3866,Z6974,(R u1 Z92 1)⟩,⟨Z948,(R Z4871 u102 102),Z948,Z948⟩,⟨Z1871,Z5661,Z1871,Z1871⟩,⟨(R u63 Z2820 63),Z6298,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4114 u76 76),(R Z7181 u82 82),(R u15 Z315 15)⟩,⟨Z1136,(R Z5000 u76 76),Z1136,Z1136⟩,⟨Z2096,Z5828,Z2096,Z2096⟩,⟨Z3093,Z6500,Z3093,Z3093⟩⟩,⟨⟨(R Z485 u26 26),Z4472,Z7412,(R Z485 u26 26)⟩,⟨Z1388,(R Z5139 u102 102),Z1388,Z1388⟩,⟨(R u44 (R u36 Z2244 36) 44),Z6027,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R u127 Z3300 127),Z6670,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z719,(R Z4690 u126 126),Z7660,Z719⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5287,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2400 u102 102) u126 126),Z6147,(R (R Z2400 u102 102) u126 126),(R (R Z2400 u102 102) u126 126)⟩,⟨Z3589,(R Z6805 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z158,(R Z3976 u76 76),Z7006,Z158⟩,⟨Z972,Z4892,Z972,Z972⟩,⟨Z1928,(R Z5719 u102 102),Z1928,Z1928⟩,⟨(R u120 (R Z2910 u88 88) 120),(R Z6358 u88 88),(R u120 (R Z2910 u88 88) 120),(R u120 (R Z2910 u88 88) 120)⟩⟩,⟨⟨Z356,Z4170,(R Z7229 u82 82),Z356⟩,⟨(R Z1203 u22 22),(R (R (R Z5028 u76 76) u102 102) u126 126),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2133,Z5864,Z2133,Z2133⟩,⟨(R u63 Z3140 63),Z6544,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4518 u102 102),(R Z7505 u88 88),(R u79 Z555 79)⟩,⟨(R Z1416 u26 26),Z5170,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u44 (R u36 Z2260 36) 44),Z6062,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨Z3412,Z6722,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z747 79),(R Z4738 u76 76),Z7714,(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5432,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2503 u108 108),(R Z6186 u82 82),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3661,Z6840,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3737,Z6891,(R u65 Z26 65)⟩,⟨(R u15 Z768 15),(R Z4775 u102 102),Z7778,(R u15 Z768 15)⟩,⟨Z1808,Z5484,Z1808,Z1808⟩,⟨(R u49 Z2550 49),(R Z6223 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4034,(R Z7087 u88 88),(R u65 Z227 65)⟩,⟨Z1005,(R Z4925 u76 76),Z1005,Z1005⟩,⟨Z2015,(R Z5749 u126 126),Z2015,Z2015⟩,⟨(R Z2988 u26 26),Z6402,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R Z402 u88 88),Z4326,(R Z7307 u88 88),(R Z402 u88 88)⟩,⟨(R u90 Z1315 90),(R (R Z5056 u76 76) u126 126),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2156,(R Z5974 u88 88),Z2156,Z2156⟩,⟨(R u63 Z3242 63),Z6590,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4596 u102 102),(R Z7549 u88 88),(R u79 Z658 79)⟩,⟨Z1495,Z5218,Z1495,Z1495⟩,⟨Z2348,(R Z6102 u82 82),Z2348,Z2348⟩,⟨Z3491,(R Z6754 u82 82),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3774,(R Z6949 u88 88),(R u1 Z43 1)⟩,⟨(R Z887 u22 22),Z4838,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z5607 u126 126),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨Z2645,Z6262,Z2645,Z2645⟩⟩,⟨⟨(R Z270 u22 22),(R Z4080 u76 76),Z7136,(R Z270 u22 22)⟩,⟨(R u86 Z1052 86),(R Z4960 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u36 Z2041 36),(R Z5807 u102 102),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u127 Z3051 127),Z6459,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4424,Z7344,(R u65 Z446 65)⟩,⟨Z1343,Z5100,Z1343,Z1343⟩,⟨(R Z2188 u108 108),Z6003,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3263 127),Z6630,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z697,Z4652,Z7622,Z697⟩,⟨(R u86 Z1534 86),Z5261,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2366,Z6131,Z2366,Z2366⟩,⟨Z3553,Z6783,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3875,Z6984,(R u1 Z104 1)⟩,⟨Z952,Z4876,Z952,Z952⟩,⟨Z1881,Z5681,Z1881,Z1881⟩,⟨(R u127 (R u120 Z2837 120) 127),Z6311,(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4122,(R Z7191 u82 82),(R u79 Z328 79)⟩,⟨Z1154,(R Z5005 u76 76),Z1154,Z1154⟩,⟨Z2108,(R Z5837 u126 126),Z2108,Z2108⟩,⟨Z3108,Z6522,Z3108,Z3108⟩⟩,⟨⟨(R u90 Z504 90),Z4486,Z7438,(R u90 Z504 90)⟩,⟨Z1393,Z5146,Z1393,Z1393⟩,⟨(R u44 Z2248 44),(R Z6034 u82 82),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3324,Z6692,Z3324,Z3324⟩⟩,⟨⟨Z723,Z4704,Z7688,Z723⟩,⟨Z1624,Z5296,Z1624,Z1624⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6158,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3602,Z6820,Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z173,Z3990,Z7018,Z173⟩,⟨Z976,(R Z4900 u126 126),Z976,Z976⟩,⟨Z1935,(R (R Z5724 u102 102) u126 126),Z1935,Z1935⟩,⟨(R u49 Z2927 49),(R Z6364 u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z367,Z4182,(R Z7240 u82 82),Z367⟩,⟨Z1235,(R Z5032 u76 76),Z1235,Z1235⟩,⟨(R u44 Z2137 44),Z5879,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R (R Z3175 u117 117) u126 126),Z6554,(R (R Z3175 u117 117) u126 126),(R (R Z3175 u117 117) u126 126)⟩⟩,⟨⟨Z579,Z4526,(R Z7514 u88 88),Z579⟩,⟨(R u90 Z1424 90),(R Z5177 u126 126),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2300,Z6067,Z2300,Z2300⟩,⟨Z3432,(R Z6731 u82 82),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z751 79),(R Z4743 u76 76),Z7733,(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5443,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2511 49),(R Z6195 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3671,Z6848,Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3682,Z6860,(R u1 Z6 1)⟩,⟨(R u79 Z757 79),(R Z4749 u76 76),Z7742,(R u79 Z757 79)⟩,⟨(R u36 Z1723 36),Z5457,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u49 Z2524 49),(R Z6202 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z4004,Z7035,(R (R Z191 u76 76) u100 100)⟩,⟨Z981,(R Z4909 u76 76),Z981,Z981⟩,⟨Z1946,Z5734,Z1946,Z1946⟩,⟨(R u113 Z2946 113),(R Z6374 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z377,Z4206,(R Z7250 u82 82),Z377⟩,⟨(R Z1260 u26 26),(R Z5040 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2143,Z5943,Z2143,Z2143⟩,⟨Z3200,Z6560,Z3200,Z3200⟩⟩,⟨⟨Z618,Z4538,(R Z7523 u88 88),Z618⟩,⟨(R Z1445 u76 76),Z5185,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2327,Z6076,Z2327,Z2327⟩,⟨Z3455,Z6738,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3746,(R Z6907 u82 82),(R u65 Z31 65)⟩,⟨(R u79 Z793 79),Z4800,Z7800,(R u79 Z793 79)⟩,⟨(R Z1814 u100 100),Z5497,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2606 49),Z6242,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4048 u126 126),Z7098,(R u65 Z239 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4931 u76 76),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2025,(R Z5792 u102 102),Z2025,Z2025⟩,⟨(R u90 Z2995 90),Z6414,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u1 Z408 1),Z4340,(R Z7313 u88 88),(R u1 Z408 1)⟩,⟨(R u90 Z1324 90),(R Z5064 u102 102),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2171,Z5986,Z2171,Z2171⟩,⟨(R u127 Z3251 127),Z6600,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z677,(R Z4608 u102 102),Z7578,Z677⟩,⟨Z1503,Z5243,Z1503,Z1503⟩,⟨Z2354,Z6110,Z2354,Z2354⟩,⟨Z3500,(R Z6761 u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3847,(R Z6958 u88 88),(R u65 Z65 65)⟩,⟨Z934,(R Z4850 u102 102),Z934,Z934⟩,⟨(R u44 (R u36 Z1832 36) 44),(R Z5637 u126 126),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨Z2682,Z6278,Z2682,Z2682⟩⟩,⟨⟨(R u86 Z287 86),(R Z4092 u76 76),Z7162,(R u86 Z287 86)⟩,⟨(R u118 (R u86 Z1111 86) 118),(R Z4980 u76 76),(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨Z2065,(R (R Z5816 u102 102) u126 126),Z2065,Z2065⟩,⟨(R u127 Z3063 127),Z6479,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z455,Z4454,Z7363,Z455⟩,⟨Z1364,Z5123,Z1364,Z1364⟩,⟨Z2235,Z6015,Z2235,Z2235⟩,⟨(R u63 Z3271 63),Z6651,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z708,(R Z4670 u126 126),Z7643,Z708⟩,⟨Z1553,(R Z5277 u102 102),Z1553,Z1553⟩,⟨Z2378,Z6138,Z2378,Z2378⟩,⟨Z3561,(R Z6794 u88 88),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3881,Z6994,(R u65 Z118 65)⟩,⟨Z964,(R Z4882 u126 126),Z964,Z964⟩,⟨Z1897,(R Z5697 u126 126),Z1897,Z1897⟩,⟨(R u127 Z2852 127),Z6335,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4148,(R (R Z7207 u82 82) u88 88),(R u79 Z341 79)⟩,⟨(R Z1179 u88 88),(R (R Z5011 u76 76) u126 126),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2115,(R Z5849 u126 126),Z2115,Z2115⟩,⟨Z3119,Z6535,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z518 15),Z4496,(R Z7490 u88 88),(R u15 Z518 15)⟩,⟨Z1402,(R Z5160 u102 102),Z1402,Z1402⟩,⟨(R u44 (R u36 Z2253 36) 44),Z6043,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨Z3366,Z6707,Z3366,Z3366⟩⟩,⟨⟨(R u15 Z737 15),(R Z4718 u126 126),Z7694,(R u15 Z737 15)⟩,⟨Z1631,Z5303,Z1631,Z1631⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6170 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3618,Z6829,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3697,Z6868,(R u65 Z19 65)⟩,⟨(R u15 Z761 15),Z4757,Z7751,(R u15 Z761 15)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),Z5462,(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨(R u113 Z2537 113),(R Z6210 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4016 u102 102),(R Z7054 u88 88),(R u1 Z200 1)⟩,⟨Z985,(R Z4914 u76 76),Z985,Z985⟩,⟨Z1978,Z5739,Z1978,Z1978⟩,⟨(R u113 Z2955 113),(R Z6380 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z386,Z4230,(R Z7258 u82 82),Z386⟩,⟨(R u90 Z1267 90),(R Z5045 u76 76),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u44 Z2147 44),Z5958,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u63 Z3232 63),Z6572,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4550 u126 126),(R Z7532 u88 88),(R u15 Z634 15)⟩,⟨Z1470,(R Z5192 u126 126),Z1470,Z1470⟩,⟨Z2331,Z6087,Z2331,Z2331⟩,⟨Z3462,Z6747,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3761,(R Z6914 u82 82),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4806,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u44 (R u36 Z1820 36) 44),(R Z5508 u126 126),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u113 Z2623 113),Z6250,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z251,(R Z4062 u76 76),Z7121,Z251⟩,⟨Z1023,(R (R Z4936 u76 76) u126 126),Z1023,Z1023⟩,⟨Z2030,(R Z5797 u102 102),Z2030,Z2030⟩,⟨Z3018,Z6434,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z421 1),Z4354,Z7321,(R u1 Z421 1)⟩,⟨(R u90 Z1333 90),Z5069,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2181,Z5992,Z2181,Z2181⟩,⟨(R u127 Z3255 127),Z6614,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z689,Z4624,Z7591,Z689⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5249 u102 102),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨Z2359,Z6119,Z2359,Z2359⟩,⟨Z3522,Z6768,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3858,Z6968,(R Z87 u82 82)⟩,⟨Z939,(R Z4858 u126 126),Z939,Z939⟩,⟨(R u44 (R u36 Z1836 36) 44),(R Z5654 u102 102),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u49 Z2718 49),Z6290,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4104 u76 76),(R Z7176 u82 82),(R u15 Z308 15)⟩,⟨Z1129,(R Z4991 u76 76),Z1129,Z1129⟩,⟨Z2083,Z5824,Z2083,Z2083⟩,⟨Z3086,Z6494,Z3086,Z3086⟩⟩,⟨⟨(R Z482 u26 26),(R Z4466 u126 126),Z7396,(R Z482 u26 26)⟩,⟨Z1371,Z5131,Z1371,Z1371⟩,⟨(R Z2240 u108 108),Z6020,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3297 127),Z6662,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z716,Z4680,Z7653,Z716⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5281 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2396 u102 102),Z6143,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3579,(R Z6798 u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3927,Z7001,(R u65 Z129 65)⟩,⟨Z969,(R Z4888 u126 126),Z969,Z969⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z5707 u126 126),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u120 (R u118 Z2896 118) 120),Z6347,(R u120 (R u118 Z2896 118) 120),(R u120 (R u118 Z2896 118) 120)⟩⟩,⟨⟨Z349,Z4160,(R Z7218 u82 82),Z349⟩,⟨Z1188,(R (R Z5024 u76 76) u102 102),Z1188,Z1188⟩,⟨Z2125,Z5858,Z2125,Z2125⟩,⟨(R u63 Z3126 63),Z6540,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4508,(R Z7501 u88 88),(R u15 Z531 15)⟩,⟨Z1412,Z5166,Z1412,Z1412⟩,⟨(R u44 (R u36 Z2257 36) 44),Z6054,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨Z3393,Z6719,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z744 79),(R Z4733 u76 76),Z7705,(R u79 Z744 79)⟩,⟨(R Z1656 u88 88),(R Z5309 u126 126),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2495,(R (R Z6178 u82 82) u88 88),Z2495,Z2495⟩,⟨Z3637,Z6836,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3706,(R Z6884 u82 82),(R u65 Z23 65)⟩,⟨(R u15 Z765 15),(R Z4767 u126 126),Z7765,(R u15 Z765 15)⟩,⟨(R u36 Z1770 36),(R Z5479 u102 102),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2544 49),(R Z6219 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4024,(R Z7084 u88 88),(R u65 Z221 65)⟩,⟨Z989,(R (R Z4920 u76 76) u126 126),Z989,Z989⟩,⟨Z2002,Z5745,Z2002,Z2002⟩,⟨Z2965,(R Z6391 u88 88),Z2965,Z2965⟩⟩,⟨⟨Z397,(R Z4250 u126 126),(R Z7275 u82 82),Z397⟩,⟨Z1277,(R (R Z5050 u76 76) u126 126),Z1277,Z1277⟩,⟨(R u44 Z2151 44),(R Z5964 u82 82),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u63 Z3236 63),Z6580,(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4592 u102 102),(R Z7545 u88 88),(R u79 Z648 79)⟩,⟨Z1492,(R Z5213 u102 102),Z1492,Z1492⟩,⟨Z2344,Z6092,Z2344,Z2344⟩,⟨Z3467,(R Z6751 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3765,Z6943,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4829 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1824 36),Z5601,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2634 113),Z6258,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z262,(R Z4074 u76 76),Z7131,Z262⟩,⟨(R Z1046 u22 22),(R (R Z4957 u76 76) u102 102),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u36 Z2035 36),(R Z5802 u102 102),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u127 Z3045 127),Z6450,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4366 u126 126),Z7336,(R u65 Z437 65)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z5091,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R Z2185 u108 108),Z5999,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3259 127),Z6619,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z694,Z4644,Z7602,Z694⟩,⟨(R u86 Z1528 86),(R Z5257 u126 126),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2363,Z6127,Z2363,Z2363⟩,⟨Z3542,Z6778,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3868,Z6975,(R u1 Z100 1)⟩,⟨Z949,(R Z4872 u102 102),Z949,Z949⟩,⟨Z1873,(R Z5662 u126 126),Z1873,Z1873⟩,⟨(R u63 Z2821 63),Z6300,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4116 u76 76),(R Z7185 u82 82),(R u15 Z317 15)⟩,⟨Z1141,(R (R Z5001 u76 76) u126 126),Z1141,Z1141⟩,⟨Z2104,Z5830,Z2104,Z2104⟩,⟨Z3099,Z6503,Z3099,Z3099⟩⟩,⟨⟨(R u90 Z491 90),(R Z4478 u102 102),Z7423,(R u90 Z491 90)⟩,⟨Z1389,Z5141,Z1389,Z1389⟩,⟨(R u44 Z2245 44),Z6028,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3317,Z6671,Z3317,Z3317⟩⟩,⟨⟨Z720,(R Z4692 u126 126),Z7666,Z720⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5290,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2401,Z6148,Z2401,Z2401⟩,⟨Z3591,Z6809,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3978,Z7009,(R u36 Z159 36)⟩,⟨Z973,Z4894,Z973,Z973⟩,⟨Z1929,(R Z5720 u102 102),Z1929,Z1929⟩,⟨Z2912,(R Z6359 u88 88),Z2912,Z2912⟩⟩,⟨⟨Z359,Z4172,(R Z7231 u82 82),Z359⟩,⟨(R (R Z1204 u22 22) u56 56),(R Z5029 u76 76),(R (R Z1204 u22 22) u56 56),(R (R Z1204 u22 22) u56 56)⟩,⟨Z2134,(R Z5865 u126 126),Z2134,Z2134⟩,⟨(R u127 Z3162 127),Z6546,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4520 u102 102),(R Z7509 u88 88),(R u79 Z556 79)⟩,⟨(R Z1420 u26 26),Z5173,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u44 Z2261 44),Z6063,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3417,Z6723,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z748 79),(R Z4739 u76 76),Z7715,(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5436,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2505 u108 108),(R Z6190 u82 82),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3665,Z6841,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3738,Z6894,(R u65 Z27 65)⟩,⟨(R u79 Z786 79),Z4777,Z7779,(R u79 Z786 79)⟩,⟨Z1809,Z5486,Z1809,Z1809⟩,⟨(R u49 Z2551 49),(R Z6230 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4036,(R Z7088 u88 88),(R u65 Z232 65)⟩,⟨Z1006,(R Z4926 u76 76),Z1006,Z1006⟩,⟨Z2016,(R Z5752 u126 126),Z2016,Z2016⟩,⟨(R Z2989 u26 26),Z6406,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z403 u88 88),Z4328,(R Z7308 u88 88),(R Z403 u88 88)⟩,⟨(R u90 Z1317 90),Z5058,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2167,(R Z5975 u88 88),Z2167,Z2167⟩,⟨(R u63 Z3247 63),Z6591,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4600 u102 102),(R Z7551 u88 88),(R u79 Z659 79)⟩,⟨Z1496,Z5220,Z1496,Z1496⟩,⟨Z2349,(R Z6103 u82 82),Z2349,Z2349⟩,⟨Z3493,(R Z6755 u82 82),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3794,(R Z6951 u88 88),(R u1 Z44 1)⟩,⟨(R Z888 u26 26),(R Z4840 u102 102),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u36 Z1828 36),(R Z5617 u102 102),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2647,Z6264,Z2647,Z2647⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4085 u76 76) u102 102),Z7142,(R Z272 u22 22)⟩,⟨(R u86 Z1057 86),(R Z4961 u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u36 Z2043 36),(R Z5809 u102 102),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u127 Z3056 127),Z6460,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4426,Z7345,(R u65 Z447 65)⟩,⟨Z1344,(R Z5101 u126 126),Z1344,Z1344⟩,⟨Z2189,Z6004,Z2189,Z2189⟩,⟨(R u63 Z3265 63),Z6638,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z702,Z4656,Z7633,Z702⟩,⟨(R u90 (R u86 Z1537 86) 90),Z5262,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨Z2367,Z6132,Z2367,Z2367⟩,⟨Z3555,Z6784,Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z113,Z3877,Z6985,Z113⟩,⟨Z953,Z4877,Z953,Z953⟩,⟨Z1885,Z5691,Z1885,Z1885⟩,⟨(R u127 (R u120 Z2840 120) 127),Z6312,(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4130,(R (R Z7202 u82 82) u88 88),(R u79 Z331 79)⟩,⟨Z1155,(R Z5006 u76 76),Z1155,Z1155⟩,⟨Z2109,Z5839,Z2109,Z2109⟩,⟨Z3110,Z6523,Z3110,Z3110⟩⟩,⟨⟨(R u90 Z505 90),Z4488,Z7444,(R u90 Z505 90)⟩,⟨Z1394,(R Z5147 u126 126),Z1394,Z1394⟩,⟨(R u44 Z2249 44),(R Z6035 u82 82),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3325,Z6698,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z726 15),(R Z4706 u126 126),Z7689,(R u15 Z726 15)⟩,⟨Z1627,(R Z5297 u126 126),Z1627,Z1627⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6159,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3613,Z6822,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z179,Z3992,Z7019,Z179⟩,⟨Z977,(R Z4903 u126 126),Z977,Z977⟩,⟨Z1937,Z5725,Z1937,Z1937⟩,⟨(R u49 Z2929 49),(R Z6367 u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z369,Z4184,(R Z7241 u82 82),Z369⟩,⟨Z1247,(R Z5034 u76 76),Z1247,Z1247⟩,⟨(R u44 Z2138 44),Z5883,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3183,Z6555,Z3183,Z3183⟩⟩,⟨⟨(R u44 Z580 44),Z4528,(R Z7515 u88 88),(R u44 Z580 44)⟩,⟨(R u90 Z1431 90),Z5178,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2316,Z6068,Z2316,Z2316⟩,⟨Z3434,Z6732,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z752 79),(R Z4744 u76 76),Z7734,(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5447,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2512 49),(R Z6196 u82 82),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3672,Z6849,Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3684,Z6862,(R u1 Z9 1)⟩,⟨Z758,(R (R Z4750 u76 76) u126 126),Z7744,Z758⟩,⟨(R u36 Z1724 36),Z5458,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u113 Z2531 113),(R Z6203 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z4006,(R Z7037 u82 82),(R (R Z192 u76 76) u100 100)⟩,⟨Z982,(R Z4910 u76 76),Z982,Z982⟩,⟨(R Z1948 u54 54),Z5736,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u113 Z2947 113),(R Z6375 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z378,Z4210,(R Z7253 u82 82),Z378⟩,⟨(R u90 Z1262 90),(R (R Z5041 u76 76) u126 126),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2144,Z5954,Z2144,Z2144⟩,⟨(R Z3201 u54 54),Z6566,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u15 Z621 15),Z4540,(R Z7524 u88 88),(R u15 Z621 15)⟩,⟨Z1447,(R Z5186 u126 126),Z1447,Z1447⟩,⟨Z2328,Z6078,Z2328,Z2328⟩,⟨Z3456,Z6739,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,(R Z6909 u82 82),(R u65 Z32 65)⟩,⟨(R u79 Z794 79),Z4801,Z7812,(R u79 Z794 79)⟩,⟨(R Z1815 u100 100),Z5499,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2610 49),Z6244,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z244,(R Z4050 u76 76),Z7101,Z244⟩,⟨(R Z1020 u82 82),(R Z4932 u76 76),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2027,(R Z5794 u102 102),Z2027,Z2027⟩,⟨(R u90 Z3001 90),Z6416,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u1 Z411 1),Z4342,(R Z7316 u88 88),(R u1 Z411 1)⟩,⟨(R u90 Z1326 90),Z5066,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2172,Z5987,Z2172,Z2172⟩,⟨(R u127 Z3252 127),Z6604,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z682,(R Z4616 u102 102),Z7582,Z682⟩,⟨Z1504,Z5245,Z1504,Z1504⟩,⟨Z2356,(R Z6114 u88 88),Z2356,Z2356⟩,⟨Z3517,(R Z6763 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3848,Z6960,(R u65 Z66 65)⟩,⟨Z935,Z4852,Z935,Z935⟩,⟨(R u44 (R u36 Z1833 36) 44),Z5639,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u120 Z2691 120),Z6279,(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4096 u76 76),Z7169,(R u86 Z290 86)⟩,⟨(R u118 (R u86 Z1112 86) 118),(R (R Z4982 u76 76) u102 102),(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨(R u120 Z2066 120),Z5817,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨Z3071,Z6482,Z3071,Z3071⟩⟩,⟨⟨Z459,Z4456,Z7367,Z459⟩,⟨Z1366,Z5125,Z1366,Z1366⟩,⟨(R Z2236 u108 108),Z6016,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3274 63),Z6658,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z712,(R Z4672 u126 126),Z7644,Z712⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5278 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2381,Z6139,Z2381,Z2381⟩,⟨Z3572,(R Z6795 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3885,Z6997,(R u65 Z126 65)⟩,⟨Z965,Z4883,Z965,Z965⟩,⟨(R (R Z1918 u102 102) u117 117),Z5698,(R (R Z1918 u102 102) u117 117),(R (R Z1918 u102 102) u117 117)⟩,⟨(R u120 (R u118 Z2886 118) 120),Z6336,(R u120 (R u118 Z2886 118) 120),(R u120 (R u118 Z2886 118) 120)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4154 u102 102),(R (R Z7208 u82 82) u88 88),(R u79 Z343 79)⟩,⟨(R Z1180 u88 88),(R (R Z5021 u76 76) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2116,(R Z5852 u126 126),Z2116,Z2116⟩,⟨(R Z3120 u108 108),Z6536,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z519 15),Z4498,(R Z7491 u88 88),(R u15 Z519 15)⟩,⟨Z1403,(R Z5161 u102 102),Z1403,Z1403⟩,⟨(R u44 Z2254 44),(R Z6046 u88 88),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3372,Z6713,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z741 15),(R Z4720 u126 126),Z7696,(R u15 Z741 15)⟩,⟨(R Z1653 u88 88),Z5305,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2454,(R Z6172 u82 82),Z2454,Z2454⟩,⟨Z3619,Z6830,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3701,Z6871,(R u65 Z20 65)⟩,⟨(R u15 Z762 15),(R Z4759 u102 102),Z7753,(R u15 Z762 15)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5463 u126 126),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u113 Z2538 113),(R Z6211 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4018,Z7065,(R u1 Z201 1)⟩,⟨Z986,(R Z4915 u76 76),Z986,Z986⟩,⟨Z1989,Z5741,Z1989,Z1989⟩,⟨(R u113 Z2956 113),(R Z6387 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z390,Z4234,(R Z7262 u82 82),Z390⟩,⟨(R u90 Z1268 90),(R (R Z5046 u76 76) u126 126),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u44 Z2148 44),Z5959,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u63 Z3233 63),Z6574,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4551 u126 126),(R Z7536 u88 88),(R u79 Z645 79)⟩,⟨Z1471,Z5209,Z1471,Z1471⟩,⟨Z2338,Z6088,Z2338,Z2338⟩,⟨Z3463,(R Z6748 u82 82),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3762,(R Z6918 u88 88),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4809,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1821 36),Z5587,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2624 113),Z6254,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z256,(R Z4064 u76 76),Z7122,Z256⟩,⟨Z1037,(R Z4953 u76 76),Z1037,Z1037⟩,⟨(R u36 Z2031 36),(R Z5798 u102 102),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u63 Z3024 63),Z6435,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4356,Z7332,(R u1 Z424 1)⟩,⟨(R u90 (R Z1335 u82 82) 90),Z5071,(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2182,Z5994,Z2182,Z2182⟩,⟨(R u127 Z3256 127),Z6615,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z690,Z4628,Z7596,Z690⟩,⟨(R (R Z1522 u22 22) u26 26),Z5251,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2360,Z6120,Z2360,Z2360⟩,⟨Z3524,Z6769,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z88,Z3859,Z6971,Z88⟩,⟨Z940,(R Z4868 u102 102),Z940,Z940⟩,⟨(R u36 Z1837 36),Z5656,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u49 Z2719 49),Z6292,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4106 u76 76),(R Z7177 u82 82),(R u15 Z309 15)⟩,⟨Z1130,(R (R Z4993 u76 76) u102 102),Z1130,Z1130⟩,⟨Z2084,Z5826,Z2084,Z2084⟩,⟨(R u44 Z3087 44),Z6495,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4468 u126 126),(R Z7400 u88 88),(R Z483 u26 26)⟩,⟨Z1375,Z5134,Z1375,Z1375⟩,⟨Z2241,Z6025,Z2241,Z2241⟩,⟨(R u127 (R u120 Z3298 120) 127),Z6663,(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩,⟨⟨Z717,Z4686,Z7656,Z717⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5283 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2398 u102 102) u126 126),Z6144,(R (R Z2398 u102 102) u126 126),(R (R Z2398 u102 102) u126 126)⟩,⟨Z3582,(R Z6799 u88 88),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3930,Z7002,(R u65 Z130 65)⟩,⟨Z970,Z4889,Z970,Z970⟩,⟨Z1925,(R Z5717 u102 102),Z1925,Z1925⟩,⟨(R u120 (R u118 Z2897 118) 120),(R Z6350 u88 88),(R u120 (R u118 Z2897 118) 120),(R u120 (R u118 Z2897 118) 120)⟩⟩,⟨⟨Z353,Z4164,(R Z7227 u82 82),Z353⟩,⟨Z1190,(R (R Z5025 u76 76) u102 102),Z1190,Z1190⟩,⟨Z2130,(R Z5859 u126 126),Z2130,Z2130⟩,⟨(R u63 Z3127 63),Z6542,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4510 u126 126),(R Z7502 u88 88),(R u79 Z550 79)⟩,⟨Z1413,Z5167,Z1413,Z1413⟩,⟨(R u44 Z2258 44),Z6058,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3395,Z6720,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z745 79),(R Z4734 u76 76),Z7706,(R u79 Z745 79)⟩,⟨(R Z1657 u88 88),(R Z5312 u126 126),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2501 u108 108),(R (R Z6179 u82 82) u88 88),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3639,Z6838,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R Z6887 u88 88),(R u65 Z24 65)⟩,⟨(R u15 Z766 15),Z4769,Z7767,(R u15 Z766 15)⟩,⟨(R u36 Z1772 36),(R (R Z5480 u102 102) u126 126),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u49 Z2545 49),(R Z6220 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u65 Z225 65),Z4028,(R Z7085 u88 88),(R u65 Z225 65)⟩,⟨Z990,(R Z4922 u76 76),Z990,Z990⟩,⟨Z2004,(R Z5746 u126 126),Z2004,Z2004⟩,⟨Z2977,(R Z6398 u88 88),Z2977,Z2977⟩⟩,⟨⟨(R Z400 u88 88),Z4318,(R Z7291 u82 82),(R Z400 u88 88)⟩,⟨Z1280,(R Z5052 u76 76),Z1280,Z1280⟩,⟨(R u44 Z2152 44),Z5966,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u63 Z3238 63),Z6587,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4593 u102 102),(R Z7546 u88 88),(R u79 Z656 79)⟩,⟨Z1493,Z5214,Z1493,Z1493⟩,⟨Z2345,Z6098,Z2345,Z2345⟩,⟨Z3488,(R Z6752 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3771,(R Z6947 u88 88),(R u1 Z41 1)⟩,⟨(R (R Z885 u22 22) u26 26),Z4834,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u36 Z1825 36),Z5604,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2635 113),Z6259,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z265,(R Z4076 u76 76),Z7133,Z265⟩,⟨(R Z1048 u22 22),(R Z4958 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u36 Z2037 36),(R Z5803 u102 102),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u127 Z3049 127),Z6454,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4368 u126 126),Z7340,(R u65 Z440 65)⟩,⟨(R u90 (R Z1340 u82 82) 90),(R Z5093 u102 102),(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨(R Z2186 u108 108),Z6000,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3260 127),Z6620,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z695,(R Z4646 u126 126),Z7604,Z695⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z5259 u102 102),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2364,Z6128,Z2364,Z2364⟩,⟨Z3547,(R Z6779 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3873,Z6982,(R u1 Z102 1)⟩,⟨Z950,(R Z4874 u102 102),Z950,Z950⟩,⟨Z1874,(R Z5678 u102 102),Z1874,Z1874⟩,⟨(R u63 Z2824 63),Z6302,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4118 u76 76) u126 126),(R Z7187 u82 82),(R u15 Z318 15)⟩,⟨Z1142,(R (R Z5003 u76 76) u102 102),Z1142,Z1142⟩,⟨Z2105,(R Z5831 u126 126),Z2105,Z2105⟩,⟨Z3101,Z6506,Z3101,Z3101⟩⟩,⟨⟨(R u90 Z495 90),Z4482,Z7434,(R u90 Z495 90)⟩,⟨Z1390,Z5143,Z1390,Z1390⟩,⟨(R u44 Z2246 44),Z6030,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3320,Z6672,Z3320,Z3320⟩⟩,⟨⟨Z721,Z4694,Z7670,Z721⟩,⟨Z1606,Z5292,Z1606,Z1606⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6155,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3595,Z6815,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3980,Z7012,(R u36 Z160 36)⟩,⟨Z974,Z4896,Z974,Z974⟩,⟨Z1931,(R Z5721 u102 102),Z1931,Z1931⟩,⟨(R u49 Z2920 49),(R Z6362 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z365,Z4174,(R Z7235 u82 82),Z365⟩,⟨(R (R Z1205 u22 22) u56 56),(R Z5030 u76 76),(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,⟨Z2135,(R Z5868 u126 126),Z2135,Z2135⟩,⟨(R u127 Z3163 127),Z6547,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4522,(R Z7512 u88 88),(R u79 Z557 79)⟩,⟨(R u90 Z1421 90),Z5174,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u44 (R u36 Z2262 36) 44),Z6064,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨Z3418,Z6727,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z749 79),(R Z4740 u76 76),Z7717,(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5439,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2509 49),(R Z6191 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3666,Z6845,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3739,Z6897,(R u65 Z28 65)⟩,⟨(R u79 Z787 79),Z4778,Z7784,(R u79 Z787 79)⟩,⟨Z1811,Z5490,Z1811,Z1811⟩,⟨Z2594,(R Z6231 u82 82),Z2594,Z2594⟩⟩,⟨⟨(R u65 Z233 65),Z4042,(R Z7091 u88 88),(R u65 Z233 65)⟩,⟨Z1016,(R (R Z4928 u76 76) u102 102),Z1016,Z1016⟩,⟨Z2019,(R Z5789 u102 102),Z2019,Z2019⟩,⟨(R Z2990 u26 26),Z6410,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4334 u102 102),(R Z7309 u88 88),(R Z404 u88 88)⟩,⟨(R u90 Z1318 90),Z5060,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2168,Z5978,Z2168,Z2168⟩,⟨(R u127 Z3248 127),Z6592,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4602 u102 102),Z7567,(R u79 Z660 79)⟩,⟨Z1497,(R Z5221 u126 126),Z1497,Z1497⟩,⟨Z2350,(R Z6104 u82 82),Z2350,Z2350⟩,⟨Z3495,(R Z6756 u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,(R Z6952 u88 88),(R u1 Z45 1)⟩,⟨(R (R Z889 u22 22) u26 26),Z4845,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u44 (R u36 Z1829 36) 44),(R Z5621 u102 102),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R Z2669 u56 56),Z6266,(R Z2669 u56 56),(R Z2669 u56 56)⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z4086 u76 76) u102 102),Z7154,(R u86 Z276 86)⟩,⟨Z1063,(R Z4962 u76 76),Z1063,Z1063⟩,⟨Z2045,(R (R Z5810 u102 102) u126 126),Z2045,Z2045⟩,⟨(R u127 Z3057 127),Z6462,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4428,Z7346,(R u65 Z449 65)⟩,⟨Z1355,Z5116,Z1355,Z1355⟩,⟨(R u44 Z2191 44),Z6006,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3267 63),Z6640,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z704,Z4658,Z7635,Z704⟩,⟨(R u90 Z1538 90),Z5264,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2368,Z6134,Z2368,Z2368⟩,⟨Z3557,Z6790,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3878,Z6986,(R u65 Z115 65)⟩,⟨Z960,Z4878,Z960,Z960⟩,⟨Z1893,(R Z5692 u126 126),Z1893,Z1893⟩,⟨(R u127 (R u120 Z2841 120) 127),Z6316,(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4138,(R (R Z7203 u82 82) u88 88),(R u79 Z334 79)⟩,⟨Z1167,(R Z5007 u76 76),Z1167,Z1167⟩,⟨Z2110,Z5841,Z2110,Z2110⟩,⟨Z3112,Z6530,Z3112,Z3112⟩⟩,⟨⟨(R Z507 u76 76),Z4490,Z7450,(R Z507 u76 76)⟩,⟨Z1399,(R Z5157 u102 102),Z1399,Z1399⟩,⟨(R u44 (R u36 Z2250 36) 44),Z6038,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨Z3327,Z6699,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z730 15),(R Z4708 u126 126),Z7690,(R u15 Z730 15)⟩,⟨Z1628,Z5299,Z1628,Z1628⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6160,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3614,Z6825,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3998,Z7021,(R Z188 u76 76)⟩,⟨Z978,(R Z4904 u76 76),Z978,Z978⟩,⟨Z1939,Z5727,Z1939,Z1939⟩,⟨(R u49 Z2932 49),(R Z6368 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z372,(R Z4186 u126 126),(R Z7244 u82 82),Z372⟩,⟨Z1248,(R (R Z5035 u76 76) u126 126),Z1248,Z1248⟩,⟨(R u44 Z2139 44),Z5891,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3196,Z6556,Z3196,Z3196⟩⟩,⟨⟨(R u44 Z581 44),Z4532,(R Z7518 u88 88),(R u44 Z581 44)⟩,⟨(R u90 Z1433 90),Z5179,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2317,Z6071,Z2317,Z2317⟩,⟨Z3451,(R Z6734 u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z753 79),(R Z4745 u76 76),Z7738,(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5450,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2514 49),(R Z6198 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3675,Z6850,Z3675,Z3675⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31571 ok31571)
