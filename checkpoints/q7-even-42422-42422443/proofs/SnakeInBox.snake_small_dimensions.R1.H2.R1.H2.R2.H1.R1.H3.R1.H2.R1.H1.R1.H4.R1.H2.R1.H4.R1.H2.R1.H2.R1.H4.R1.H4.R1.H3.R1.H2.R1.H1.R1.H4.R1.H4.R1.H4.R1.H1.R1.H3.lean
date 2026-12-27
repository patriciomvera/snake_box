import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1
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
private def s25583 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116558433779736) (lf 57349) (lf 57349)) (node (lf 101166412513444) (lf 105014366863396) (lf 101166412513444) (lf 101166412513444)) (node (lf 9224371956933029675162) (lf 7748299120674179547148) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249018097) (lf 9003074058645175894072) (lf 17249018097) (lf 17249018097))) (node (node (lf 1171471) (lf 100067235512366) (lf 1171471) (lf 1171471)) (node (lf 1089971177395601554) (lf 122610311200816) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 7315693637) (lf 6272631656766815633428) (lf 7315693637) (lf 7315693637)) (lf 3211577)) (node (node (lf 14429642887) (lf 1008922873085821012) (lf 14429642887) (lf 14429642887)) (node (lf 1564847) (lf 120952655151174) (lf 1564847) (lf 1564847)) (node (lf 16175194287) (lf 909817289648767012) (lf 16175194287) (lf 16175194287)) (lf 3482023)) (node (node (lf 1319057) (lf 1004403881369075724) (lf 1319057) (lf 1319057)) (node (lf 133605361361107) (lf 990873288056143880) (lf 133605361361107) (lf 133605361361107)) (node (lf 9150697582724241866934) (lf 1098976173398310960) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 13826023502))) (node (node (node (lf 1089541) (lf 1116985074618040360) (lf 1089541) (lf 1089541)) (node (lf 1053937981793255562) (lf 90166933577764) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14832853205) (lf 747674510937079820) (lf 14832853205) (lf 14832853205)) (node (lf 3244301) (lf 1099008059235991620) (lf 3244301) (lf 3244301))) (node (node (lf 10035244966473436872716) (lf 12214288438) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 1351829) (lf 1099000916571226162) (lf 1351829) (lf 1351829)) (node (lf 135255904018598) (lf 945837291111579668) (lf 135255904018598) (lf 135255904018598)) (lf 3342663)) (node (node (lf 10404369013426299748362) (lf 105014366601224) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 6107553867) (lf 1062960569982378058) (lf 6107553867) (lf 6107553867)) (node (lf 16175194349) (lf 90166933356580) (lf 16175194349) (lf 16175194349)) (lf 3391869)) (node (node (lf 10773348923200854310916) (lf 122604942589964) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 64327672045637) (lf 828753594659684360) (lf 64327672045637) (lf 64327672045637)) (node (lf 17249018041) (lf 129749620408368) (lf 17249018041) (lf 17249018041)) (lf 7822104113566684741648))) (node (node (node (lf 2617319431) (lf 9150539916047970631720) (lf 2617319431) (lf 2617319431)) (node (lf 61026184060967) (lf 105014501376038) (lf 61026184060967) (lf 61026184060967)) (node (lf 12987084341976450695200) (lf 801717706465624076) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3522847)) (node (node (lf 12013756563) (lf 16643981370) (lf 12013756563) (lf 12013756563)) (node (lf 135801968320663) (lf 1062954527768805432) (lf 135801968320663) (lf 135801968320663)) (node (lf 16846266603) (lf 945837291111743508) (lf 16846266603) (lf 16846266603)) (lf 3408215)) (node (node (lf 1810593) (lf 6375915528) (lf 1810593) (lf 1810593)) (node (lf 7315628107) (lf 120959097700444) (lf 7315628107) (lf 7315628107)) (node (lf 16846315731) (lf 801731996492890150) (lf 16846315731) (lf 16846315731)) (lf 13087408144)) (node (node (lf 127005338443943) (lf 801722103908155412) (lf 127005338443943) (lf 127005338443943)) (node (lf 1761367) (lf 945853783786012680) (lf 1761367) (lf 1761367)) (node (lf 14020088513050675347548) (lf 828760194950823986) (lf 14020088513050675347548) (lf 14020088513050675347548)) (lf 7822239221555506102288))) (node (node (node (lf 9597722763) (lf 116553870164012) (lf 9597722763) (lf 9597722763)) (node (lf 26941189333009) (lf 1099000916034355242) (lf 26941189333009) (lf 26941189333009)) (node (lf 1876131) (lf 1062926485121695756) (lf 1876131) (lf 1876131)) (lf 3359023)) (node (node (lf 10268876933) (lf 123159932829786) (lf 10268876933) (lf 10268876933)) (node (lf 101717107875993) (lf 12818645060) (lf 101717107875993) (lf 101717107875993)) (node (lf 7584194605) (lf 747687701318516772) (lf 7584194605) (lf 7584194605)) (lf 3539297)) (node (node (lf 1826977) (lf 129757338238984) (lf 1826977) (lf 1826977)) (node (lf 1843407) (lf 666609712007053320) (lf 1843407) (lf 1843407)) (node (lf 16443547861) (lf 7453313361573549899818) (lf 16443547861) (lf 16443547861)) (lf 1116985077504344104)) (node (node (lf 26940786663433) (lf 1004423673115541524) (lf 26940786663433) (lf 26940786663433)) (node (lf 1843353) (lf 990902974870536200) (lf 1843353) (lf 1843353)) (node (lf 2056439) (lf 101159767932984) (lf 2056439) (lf 2056439)) (lf 756688303235072024)))) (node (node (node (node (lf 155655) (lf 131951596797976) (lf 155655) (lf 155655)) (node (lf 12349415590) (lf 90166329393188) (lf 12349415590) (lf 12349415590)) (node (lf 53332555817045) (lf 9002677717688710758412) (lf 53332555817045) (lf 53332555817045)) (node (lf 3187075) (lf 990902974870536260) (lf 3187075) (lf 3187075))) (node (node (lf 5301723143) (lf 113261375242286) (lf 5301723143) (lf 5301723143)) (node (lf 1466533) (lf 134153237332016) (lf 1466533) (lf 1466533)) (node (lf 6778560549) (lf 7748371182666264117268) (lf 6778560549) (lf 6778560549)) (lf 3473723)) (node (node (lf 13745439023113) (lf 1008923972597448790) (lf 13745439023113) (lf 13745439023113)) (node (lf 680003) (lf 129755190755398) (lf 680003) (lf 680003)) (node (lf 16040714415) (lf 1098968476816900132) (lf 16040714415) (lf 16040714415)) (lf 3195253)) (node (node (lf 303139) (lf 105012756267020) (lf 303139) (lf 303139)) (node (lf 8929206034056162730178) (lf 765702099425329160) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 66528306077753) (lf 945857082320945200) (lf 66528306077753) (lf 66528306077753)) (lf 14362632278))) (node (node (node (lf 4630585349) (lf 7600842277067709333544) (lf 4630585349) (lf 4630585349)) (node (lf 24741897609229) (lf 1099000915631702052) (lf 24741897609229) (lf 24741897609229)) (node (lf 794719) (lf 8707628891700623392780) (lf 794719) (lf 794719)) (node (lf 3522833) (lf 1099008059235991622) (lf 3522833) (lf 3522833))) (node (node (lf 87970662170764) (lf 117659958689846) (lf 87970662170764) (lf 87970662170764)) (node (lf 1098979476094877844) (lf 105015709057080) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 66528037642281) (lf 1098959680723877908) (lf 66528037642281) (lf 66528037642281)) (lf 3490125)) (node (node (lf 14698111123) (lf 105014769303560) (lf 14698111123) (lf 14698111123)) (node (lf 58829174300683) (lf 1099000918181838922) (lf 58829174300683) (lf 58829174300683)) (node (lf 8255348851) (lf 1098968476817080356) (lf 8255348851) (lf 8255348851)) (lf 3506557)) (node (node (lf 1026913085091496068) (lf 1098955282677751820) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12544308438262509879316) (lf 93463052107784) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8389615723) (lf 1062960569982206000) (lf 8389615723) (lf 8389615723)) (lf 8264898028930557345808))) (node (node (node (lf 11208417415) (lf 819750793317302316) (lf 11208417415) (lf 11208417415)) (node (lf 96218744414351) (lf 105014769352746) (lf 96218744414351) (lf 96218744414351)) (node (lf 2105569) (lf 828739301948194828) (lf 2105569) (lf 2105569)) (lf 3309861)) (node (node (lf 1220629) (lf 123159127523406) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 12818366532) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16040943787) (lf 1098959680724041748) (lf 16040943787) (lf 16040943787)) (lf 3539287)) (node (node (lf 1810573) (lf 122609103093768) (lf 1810573) (lf 1810573)) (node (lf 6241689613) (lf 1062970465587028060) (lf 6241689613) (lf 6241689613)) (node (lf 2007157) (lf 7453313359374526644262) (lf 2007157) (lf 2007157)) (lf 92369915838504)) (node (node (lf 127005875364007) (lf 105013293121556) (lf 127005875364007) (lf 127005875364007)) (node (lf 14430134423) (lf 1098976173398310920) (lf 14430134423) (lf 14430134423)) (node (lf 1056879) (lf 945853783786160178) (lf 1056879) (lf 1056879)) (lf 119856431841296))) (node (node (node (lf 11476787339) (lf 14630469676) (lf 11476787339) (lf 11476787339)) (node (lf 62125695672361) (lf 12818350128) (lf 62125695672361) (lf 62125695672361)) (node (lf 1990891) (lf 8117477196528920117260) (lf 1990891) (lf 1990891)) (lf 3211569)) (node (node (lf 1237015) (lf 131956428636256) (lf 1237015) (lf 1237015)) (node (lf 16711622809) (lf 129749620613188) (lf 16711622809) (lf 16711622809)) (node (lf 16108069098) (lf 765702099828031524) (lf 16108069098) (lf 16108069098)) (lf 3309923)) (node (node (lf 1826971) (lf 860268902083624972) (lf 1826971) (lf 1826971)) (node (lf 1843345) (lf 801717702841434120) (lf 1843345) (lf 1843345)) (node (lf 8121147495) (lf 1062942977796112426) (lf 8121147495) (lf 8121147495)) (lf 360483)) (node (node (lf 57727112241161) (lf 1062954525352886292) (lf 57727112241161) (lf 57727112241161)) (node (lf 51133398278219) (lf 120953259130888) (lf 51133398278219) (lf 51133398278219)) (node (lf 2023647) (lf 101162049634360) (lf 2023647) (lf 2023647)) (lf 8855193843688383250456)))) (node (node (node (node (lf 1204357) (lf 8265123213309972791320) (lf 1204357) (lf 1204357)) (node (lf 32438613270539) (lf 1004413778584485924) (lf 32438613270539) (lf 32438613270539)) (node (lf 68725718605909) (lf 738667309266403340) (lf 68725718605909) (lf 68725718605909)) (node (lf 3293443) (lf 990907372917112900) (lf 3293443) (lf 3293443))) (node (node (lf 11745239183) (lf 123156980039726) (lf 11745239183) (lf 11745239183)) (node (lf 16443138213) (lf 105015306403890) (lf 16443138213) (lf 16443138213)) (node (lf 134156258156708) (lf 9002749779680795328532) (lf 134156258156708) (lf 134156258156708)) (lf 3195205)) (node (node (lf 10268893333) (lf 14965850175) (lf 10268893333) (lf 10268893333)) (node (lf 11953940565910645915652) (lf 134155384815686) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129856913457) (lf 8117369123332002562084) (lf 62129856913457) (lf 62129856913457)) (lf 3375481)) (node (node (lf 1351843) (lf 1004413776973873164) (lf 1351843) (lf 1351843)) (node (lf 8929206034056095482002) (lf 90164651393032) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710259417144) (lf 1098979471933243440) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 16107462768))) (node (node (node (lf 2483200005) (lf 113260972589096) (lf 2483200005) (lf 2483200005)) (node (lf 59926672416805) (lf 860288695038050342) (lf 59926672416805) (lf 59926672416805)) (node (lf 1843423) (lf 76970511958028) (lf 1843423) (lf 1843423)) (node (lf 3293461) (lf 9003074068540780544074) (lf 3293461) (lf 3293461))) (node (node (lf 3422773267) (lf 136351656640566) (lf 3422773267) (lf 3422773267)) (node (lf 93696104730989123407855638) (lf 1004413779926663224) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 13282196226605860044840) (lf 7453313349478921994260) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3490127)) (node (node (lf 14832328853) (lf 122607492284424) (lf 14832328853) (lf 14832328853)) (node (lf 1053962173398212802) (lf 115455701016658) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8255332403) (lf 9002920925262728740900) (lf 8255332403) (lf 8255332403)) (lf 3441023)) (node (node (lf 56628540153895) (lf 1004392886789505044) (lf 56628540153895) (lf 56628540153895)) (node (lf 134705007206611) (lf 4563795976) (lf 134705007206611) (lf 134705007206611)) (node (lf 16846315739) (lf 1098993765584617520) (lf 16846315739) (lf 16846315739)) (lf 9664036880))) (node (node (node (lf 9740061028098481635332) (lf 1008901980485435436) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 855780147877691534) (lf 93464864260138) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 942181) (lf 828739304229896204) (lf 942181) (lf 942181)) (lf 3260711)) (node (node (lf 1243039678052057092) (lf 119860995244116) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 66524279136297) (lf 111057050353732) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224444023324234301610) (lf 8117513229723985657876) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3178845)) (node (node (lf 221199) (lf 120959097602056) (lf 221199) (lf 221199)) (node (lf 1495254456089477132) (lf 1099000919389798492) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 66528306045013) (lf 828755793683021866) (lf 66528306045013) (lf 66528306045013)) (lf 11274838056)) (node (node (lf 8486322021408760414342) (lf 81370236370964) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1843415) (lf 101162049536008) (lf 1843415) (lf 1843415)) (node (lf 1007711) (lf 1098976173398474802) (lf 1007711) (lf 1007711)) (lf 9664692240))) (node (node (node (lf 13624500363) (lf 1015852) (lf 13624500363) (lf 13624500363)) (node (lf 11216124826914795126824) (lf 14965850160) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1990819) (lf 945832894541742092) (lf 1990819) (lf 1990819)) (lf 3277107)) (node (node (lf 5838921751) (lf 16107143280) (lf 5838921751) (lf 5838921751)) (node (lf 11585104751532957909034) (lf 134155384815684) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7584211051) (lf 8117333094534983532580) (lf 7584211051) (lf 7584211051)) (lf 3260777)) (node (node (lf 1564815) (lf 1004392886252634124) (lf 1564815) (lf 1564815)) (node (lf 50033618231379) (lf 76972793364488) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130803) (lf 1098971775352242218) (lf 16712130803) (lf 16712130803)) (lf 131952334995500)) (node (node (lf 31338833158153) (lf 1099000914557960212) (lf 31338833158153) (lf 31338833158153)) (node (lf 104576584825608357357895706) (lf 134148204068872) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445859000902036996286) (lf 8117477220718175928376) (lf 9445859000902036996286) (lf 9445859000902036996286)) (lf 1080947480969183256)))) (node (node (node (node (lf 1204363) (lf 927833887449907240) (lf 1204363) (lf 1204363)) (node (lf 129204361715851) (lf 990896932388569124) (lf 129204361715851) (lf 129204361715851)) (node (lf 8389402717) (lf 8707601870102859120652) (lf 8389402717) (lf 8389402717)) (node (lf 3227913) (lf 1062970465587003460) (lf 3227913) (lf 3227913))) (node (node (lf 13892968591) (lf 8855392014166615818286) (lf 13892968591) (lf 13892968591)) (node (lf 2007225) (lf 990889780932476978) (lf 2007225) (lf 2007225)) (node (lf 7047274535) (lf 801722100888240148) (lf 7047274535) (lf 7047274535)) (lf 3162439)) (node (node (lf 12416458905) (lf 122604941836296) (lf 12416458905) (lf 12416458905)) (node (lf 12027664488512300269574) (lf 1004423676739420234) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13577312605488510992432) (lf 90164651655204) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3506553)) (node (node (lf 1351717) (lf 990868890211549196) (lf 1351717) (lf 1351717)) (node (lf 51132995624981) (lf 90166933094408) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130745) (lf 120952453627952) (lf 16712130745) (lf 16712130745)) (lf 1335420))) (node (node (node (lf 11074117765) (lf 131952670539816) (lf 11074117765) (lf 11074117765)) (node (lf 11068532857727317475340) (lf 909832139229970470) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1843297) (lf 76972793659404) (lf 1843297) (lf 1843297)) (node (lf 3490073) (lf 1062970465587101788) (lf 3490073) (lf 3490073))) (node (node (lf 12013707411) (lf 14227767354) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 990893079467360312) (lf 135802102669479) (lf 135802102669479)) (node (lf 7315742763) (lf 8707691946493453205524) (lf 7315742763) (lf 7315742763)) (lf 3293523)) (node (node (lf 1319061) (lf 12818350088) (lf 1319061) (lf 1319061)) (node (lf 8634058124478159274122) (lf 1062972121699680338) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443662547) (lf 1062939679261524004) (lf 16443662547) (lf 16443662547)) (lf 79169333854224)) (node (node (lf 88859811084653856798556166) (lf 105013292957716) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14832803989) (lf 129749620228104) (lf 14832803989) (lf 14832803989)) (node (lf 114852675792889672658419804) (lf 129749620686896) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 1116971880478507024))) (node (node (node (lf 2885787659) (lf 927841584031383596) (lf 2885787659) (lf 2885787659)) (node (lf 8781505959233624260750) (lf 990896932791222314) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1892581) (lf 909804095509397516) (lf 1892581) (lf 1892581)) (lf 3326251)) (node (node (lf 1220755) (lf 14228095060) (lf 1220755) (lf 1220755)) (node (lf 1405189058262794264) (lf 122609640030276) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 8389501035) (lf 9003001981259928535060) (lf 8389501035) (lf 8389501035)) (lf 3440993)) (node (node (lf 1319067) (lf 6980100104) (lf 1319067) (lf 1319067)) (node (lf 12322920488879339913230) (lf 134153237332072) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16712114419) (lf 1062942977795948586) (lf 16712114419) (lf 16712114419)) (lf 963862690173468712)) (node (node (lf 31338833174565) (lf 945860935041040404) (lf 31338833174565) (lf 31338833174565)) (node (lf 16711950549) (lf 120952453627912) (lf 16711950549) (lf 16711950549)) (node (lf 2105591) (lf 9003001997752602951730) (lf 2105591) (lf 2105591)) (lf 9150539902853831098384))) (node (node (node (lf 9887652990688889487364) (lf 1117009263874179116) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11289920813158002606098) (lf 115455096930352) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 7852597349) (lf 9003001976861882023948) (lf 7852597349) (lf 7852597349)) (lf 3408183)) (node (node (lf 14429659287) (lf 8265123242996786741326) (lf 14429659287) (lf 14429659287)) (node (lf 516155) (lf 115461539381318) (lf 516155) (lf 516155)) (node (lf 7449731119) (lf 801730896981262372) (lf 7449731119) (lf 7449731119)) (lf 3375473)) (node (node (lf 2214797329) (lf 122604942131212) (lf 2214797329) (lf 2214797329)) (node (lf 102158438002440724053245970) (lf 81367081844744) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880279) (lf 945853783786012720) (lf 16577880279) (lf 16577880279)) (lf 13087719478)) (node (node (lf 57728186064937) (lf 860285396368900132) (lf 57728186064937) (lf 57728186064937)) (node (lf 138003542139083) (lf 6789068428839538032652) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658067553) (lf 8707854095871248138296) (lf 8658067553) (lf 8658067553)) (lf 100065759117336))))) (node (node (node (node (node (lf 155653) (lf 117657945423896) (lf 155653) (lf 155653)) (node (lf 101166412513444) (lf 90166329376804) (lf 101166412513444) (lf 101166412513444)) (node (lf 9224371956933029609626) (lf 8117234002149041668108) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17248952545) (lf 120952453644356) (lf 17248952545) (lf 17248952545))) (node (node (lf 3154255887) (lf 7822239238048180518958) (lf 3154255887) (lf 3154255887)) (node (lf 1515699) (lf 12818645040) (lf 1515699) (lf 1515699)) (node (lf 7315693605) (lf 738671705970737172) (lf 7315693605) (lf 7315693605)) (lf 3277113)) (node (node (lf 14429905047) (lf 1080980467123880020) (lf 14429905047) (lf 14429905047)) (node (lf 565315) (lf 122610311200838) (lf 565315) (lf 565315)) (node (lf 16040943823) (lf 990882084149395492) (lf 16040943823) (lf 16040943823)) (lf 3506545)) (node (node (lf 1843361) (lf 105012756250636) (lf 1843361) (lf 1843361)) (node (lf 120410819158163) (lf 1062930883167813640) (lf 120410819158163) (lf 120410819158163)) (node (lf 2039929) (lf 101159633616944) (lf 2039929) (lf 2039929)) (lf 14227767331))) (node (node (node (lf 872488965) (lf 92367298592808) (lf 872488965) (lf 872488965)) (node (lf 26941055131685) (lf 1062954526426628132) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101305045) (lf 8707610877302113878028) (lf 15101305045) (lf 15101305045)) (node (lf 3375377) (lf 1062970465587003462) (lf 3375377) (lf 3375377))) (node (node (lf 10035244966473436872712) (lf 954863182198292534) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 2007205) (lf 105015709040696) (lf 2007205) (lf 2007205)) (node (lf 66528037642343) (lf 990873288056373268) (lf 66528037642343) (lf 66528037642343)) (lf 3244363)) (node (node (lf 1269907) (lf 90166329114632) (lf 1269907) (lf 1269907)) (node (lf 7181295691) (lf 1062972121162809418) (lf 7181295691) (lf 7181295691)) (node (lf 17248952557) (lf 1062939679261229092) (lf 17248952557) (lf 17248952557)) (lf 3416479)) (node (node (lf 11342749829) (lf 1062926485121916940) (lf 11342749829) (lf 11342749829)) (node (lf 51132995510293) (lf 91266444738568) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153058410315284664) (lf 134148203790384) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 756683905188560912))) (node (node (node (lf 4764803079) (lf 8855419032465845207080) (lf 4764803079) (lf 4764803079)) (node (lf 91277957943850287122169870) (lf 1062954526560845862) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1585337444088922144) (lf 8707664920497642422284) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3178789)) (node (node (lf 14161240211) (lf 1080980466318344250) (lf 14161240211) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 1062950674377728056) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15906726091) (lf 990873288056537108) (lf 15906726091) (lf 15906726091)) (lf 3424599)) (node (node (lf 1220749) (lf 14965850120) (lf 1220749) (lf 1220749)) (node (lf 6241738765) (lf 120953259155548) (lf 6241738765) (lf 6241738765)) (node (lf 16846315699) (lf 828753594659766310) (lf 16846315699) (lf 16846315699)) (lf 89620398571544)) (node (node (lf 100616656707719) (lf 1004400583371014164) (lf 100616656707719) (lf 100616656707719)) (node (lf 12618104422856248672278) (lf 990889780730806280) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 14020102025498824900700) (lf 9002839868166017318962) (lf 14020102025498824900700) (lf 14020102025498824900700)) (lf 9664151568))) (node (node (node (lf 10403029131) (lf 13825065004) (lf 10403029131) (lf 10403029131)) (node (lf 62125695688745) (lf 105015306240048) (lf 62125695688745) (lf 62125695688745)) (node (lf 1925351) (lf 1098955282677530636) (lf 1925351) (lf 1925351)) (lf 3457327)) (node (node (lf 14295441557) (lf 131956025983066) (lf 14295441557) (lf 14295441557)) (node (lf 136901614297257) (lf 6980100164) (lf 136901614297257) (lf 136901614297257)) (node (lf 8389500973) (lf 6789149506826970382372) (lf 8389500973) (lf 8389500973)) (lf 3162467)) (node (node (lf 1269911) (lf 134153237331976) (lf 1269911) (lf 1269911)) (node (lf 1974479) (lf 738667307118723080) (lf 1974479) (lf 1974479)) (node (lf 1117027414004498644) (lf 8707691958588081111082) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 92369916493864)) (node (node (lf 57727649128487) (lf 105013293416468) (lf 57727649128487) (lf 57727649128487)) (node (lf 2039961) (lf 1062960569982205960) (lf 2039961) (lf 2039961)) (node (lf 2056431) (lf 909828284765208632) (lf 2056431) (lf 2056431)) (lf 6420223625954293252120)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136349643374616) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12349415588) (lf 122606552924196) (lf 12349415588) (lf 12349415588)) (node (lf 6510321755) (lf 6272631652368769122316) (lf 6510321755) (lf 6510321755)) (node (lf 3195139) (lf 111057654333508) (lf 3195139) (lf 3195139))) (node (node (lf 5301985295) (lf 116559910174766) (lf 5301985295) (lf 5301985295)) (node (lf 1466517) (lf 134148203995184) (lf 1466517) (lf 1466517)) (node (lf 16443613413) (lf 8117306064141126238228) (lf 16443613413) (lf 16443613413)) (lf 3350935)) (node (node (lf 31337759285257) (lf 8855446081551400173658) (lf 31337759285257) (lf 31337759285257)) (node (lf 1663171) (lf 129749620613190) (lf 1663171) (lf 1663171)) (node (lf 8855513644349823500462) (lf 801730898189238308) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3277173)) (node (node (lf 319523) (lf 76972189859852) (lf 319523) (lf 319523)) (node (lf 8043744303020015894674) (lf 90163174998024) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13872528070710259515496) (lf 990893079265738800) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 14631329882))) (node (node (node (lf 1409392645) (lf 8855220874082240544808) (lf 1409392645) (lf 1409392645)) (node (lf 59926403964965) (lf 860280998456541222) (lf 59926403964965) (lf 59926403964965)) (node (lf 778331) (lf 801717702841729036) (lf 778331) (lf 778331)) (node (lf 3178773) (lf 990902975675990090) (lf 3178773) (lf 3178773))) (node (node (lf 1204243) (lf 119858981978166) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 101161445670968) (lf 1499191) (lf 1499191)) (node (lf 108807751488355205487820840) (lf 9002812830075578630164) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3359055)) (node (node (lf 14698111115) (lf 12818186248) (lf 14698111115) (lf 14698111115)) (node (lf 99740291233317385788735498) (lf 990907373118521426) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7852679251) (lf 8117477209723059650596) (lf 7852679251) (lf 7852679251)) (lf 3359103)) (node (node (lf 1368103) (lf 1099000914021089292) (lf 1368103) (lf 1368103)) (node (lf 14832804051) (lf 1062942977795899400) (lf 14832804051) (lf 14832804051)) (node (lf 8389615707) (lf 1098989367538040880) (lf 8389615707) (lf 8389615707)) (lf 8855193839290336739344))) (node (node (node (lf 13745036271621) (lf 95661404307500) (lf 13745036271621) (lf 13745036271621)) (node (lf 131403384971431) (lf 860285396771553322) (lf 131403384971431) (lf 131403384971431)) (node (lf 1843361) (lf 7453313345080875483148) (lf 1843361) (lf 1843361)) (lf 3326245)) (node (node (lf 1243006692703223812) (lf 131955220676686) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 9076653868811560468630) (lf 6375915588) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16846250187) (lf 1098959680724058132) (lf 16846250187) (lf 16846250187)) (lf 3359067)) (node (node (lf 990879889287708812) (lf 115461539381256) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 7315431437) (lf 1062972122370768988) (lf 7315431437) (lf 7315431437)) (node (lf 66528306159701) (lf 828753597881057318) (lf 66528306159701) (lf 66528306159701)) (lf 92369915953192)) (node (node (lf 6715398561535624495238) (lf 81370236354580) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 16577650839) (lf 101159633616904) (lf 16577650839) (lf 16577650839)) (node (lf 1056863) (lf 990889780730953778) (lf 1056863) (lf 1056863)) (lf 123154966773776))) (node (node (node (lf 13624270987) (lf 15033172012) (lf 13624270987) (lf 13624270987)) (node (lf 62125695672337) (lf 6375899184) (lf 62125695672337) (lf 62125695672337)) (node (lf 1925315) (lf 909804097522712588) (lf 1925315) (lf 1925315)) (lf 3326257)) (node (node (lf 3691192343) (lf 136354475212896) (lf 3691192343) (lf 3691192343)) (node (lf 1116994424628641944) (lf 129757338239044) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 15906717924) (lf 6567806592340562624548) (lf 15906717924) (lf 15906717924)) (lf 3342691)) (node (node (lf 1237135) (lf 666609717040283660) (lf 1237135) (lf 1237135)) (node (lf 1974417) (lf 828739301008310280) (lf 1974417) (lf 1974417)) (node (lf 8121147479) (lf 1062942977796128810) (lf 8121147479) (lf 8121147479)) (lf 1335340)) (node (node (lf 31339370061861) (lf 1062930883168428052) (lf 31339370061861) (lf 31339370061861)) (node (lf 50033349713947) (lf 1062970465587003400) (lf 50033349713947) (lf 50033349713947)) (node (lf 2023615) (lf 1062950674377506872) (lf 2023615) (lf 2023615)) (lf 9150341748868272947224)))) (node (node (node (node (lf 1335429) (lf 1080947481775046680) (lf 1335429) (lf 1335429)) (node (lf 58827831877675) (lf 945860936114782244) (lf 58827831877675) (lf 58827831877675)) (node (lf 8389369947) (lf 7453223273088327909388) (lf 8389369947) (lf 8389369947)) (node (lf 3318163) (lf 115455700910148) (lf 3318163) (lf 3318163))) (node (node (lf 13892722831) (lf 131953073193006) (lf 13892722831) (lf 13892722831)) (node (lf 16443138197) (lf 122607492448306) (lf 16443138197) (lf 16443138197)) (node (lf 1892455) (lf 765693303735009300) (lf 1892455) (lf 1892455)) (lf 3260741)) (node (node (lf 12416393367) (lf 134153237332063) (lf 12416393367) (lf 12416393367)) (node (lf 56630687948871) (lf 945866978798223434) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129722695729) (lf 9002812838871671652388) (lf 62129722695729) (lf 62129722695729)) (lf 3408249)) (node (node (lf 1368227) (lf 945860934504169484) (lf 1368227) (lf 1368227)) (node (lf 1744981) (lf 909817289648668680) (lf 1744981) (lf 1744981)) (node (lf 13872528070710125199416) (lf 4698177584) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 16107724912))) (node (node (node (lf 4630683653) (lf 116559507521576) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416781) (lf 105014501081126) (lf 59926672416781) (lf 59926672416781)) (node (lf 1827035) (lf 909804095509233676) (lf 1827035) (lf 1827035)) (node (lf 3326229) (lf 9003002015344788996178) (lf 3326229) (lf 3326229))) (node (node (lf 5570453523) (lf 12214829110) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407757334) (lf 945860937456959544) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 13282196226605860028456) (lf 7748461254658811691028) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3162451)) (node (node (lf 1269901) (lf 105015708942344) (lf 1269901) (lf 1269901)) (node (lf 981897982089117834) (lf 122609640210514) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7718199347) (lf 8117513238520078680100) (lf 7718199347) (lf 7718199347)) (lf 3473791)) (node (node (lf 30239724199943) (lf 860278798225293332) (lf 30239724199943) (lf 30239724199943)) (node (lf 121510330785941) (lf 111055640854536) (lf 121510330785941) (lf 121510330785941)) (node (lf 16846250203) (lf 120953259130928) (lf 16846250203) (lf 16846250203)) (lf 963849490866208784))) (node (node (node (lf 9740061028098951421958) (lf 1080959575597105196) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1071961176664260774) (lf 122606955561002) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 876647) (lf 8707691942095406694412) (lf 876647) (lf 876647)) (lf 3309863)) (node (node (lf 1243039678253408260) (lf 123159530176596) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 66524279136281) (lf 122609103093828) (lf 66524279136281) (lf 66524279136281)) (node (lf 1941613) (lf 9002956945263654748180) (lf 1941613) (lf 1941613)) (lf 3318163)) (node (node (lf 188431) (lf 120952655151112) (lf 188431) (lf 188431)) (node (lf 1695823) (lf 129755190755432) (lf 1695823) (lf 1695823)) (node (lf 13724936103172250681444) (lf 93463052156970) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 13087604776)) (node (node (lf 8486322024707295297670) (lf 122605479182356) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 2040023) (lf 1062950674377408520) (lf 2040023) (lf 2040023)) (node (lf 909407) (lf 9002920932959310135346) (lf 909407) (lf 909407)) (lf 8265069165716397735952))) (node (node (node (lf 7453250302387237781643) (lf 1008919572671741996) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91882494582086001678942224) (lf 111057050353712) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8929278100447367282850) (lf 9002956940865608237068) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309875)) (node (node (lf 10268893331) (lf 16644014200) (lf 10268893331) (lf 10268893331)) (node (lf 11585104751532957909018) (lf 111063492804678) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7584211047) (lf 765702103586127908) (lf 7584211047) (lf 7584211047)) (lf 3309929)) (node (node (lf 1826959) (lf 860278797688422412) (lf 1826959) (lf 1826959)) (node (lf 63227757764691) (lf 1062926485121237000) (lf 63227757764691) (lf 63227757764691)) (node (lf 16712130791) (lf 9003074050948594499626) (lf 16712130791) (lf 16712130791)) (lf 11678277678)) (node (node (lf 57728185999397) (lf 860278799299035172) (lf 57728185999397) (lf 57728185999397)) (node (lf 121510733439179) (lf 1099008059235991560) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105473) (lf 909828286778523704) (lf 2105473) (lf 2105473)) (lf 83571205570584)))) (node (node (node (node (lf 1335435) (lf 963862685005742120) (lf 1335435) (lf 1335435)) (node (lf 95668988559498) (lf 990882084351082532) (lf 95668988559498) (lf 95668988559498)) (node (lf 8389369941) (lf 9002749775282748817420) (lf 8389369941) (lf 8389369941)) (node (lf 3260681) (lf 1098999263142838340) (lf 3260681) (lf 3260681))) (node (node (lf 7600842263877932630150) (lf 8265123225404600696878) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12416491669) (lf 1004423675128807474) (lf 12416491669) (lf 12416491669)) (node (lf 6912794663) (lf 828743699055116308) (lf 6912794663) (lf 6912794663)) (lf 3211591)) (node (node (lf 828750302635278484) (lf 105013292728328) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12027736546106338197510) (lf 111063493050442) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13577380161132323242032) (lf 909817289648930852) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3187075)) (node (node (lf 10773348923201055662114) (lf 1004423672578670604) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 64327135158341) (lf 1062939679260966920) (lf 64327135158341) (lf 64327135158341)) (node (lf 17249018101) (lf 6979878960) (lf 17249018101) (lf 17249018101)) (lf 1597564))) (node (node (node (lf 11074183301) (lf 136350717116456) (lf 11074183301) (lf 11074183301)) (node (lf 11068532859376786243596) (lf 945860936248999974) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1585337444088922204) (lf 1062926485121531916) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3195163) (lf 1098999263142936668) (lf 3195163) (lf 3195163))) (node (node (lf 14161191059) (lf 14362001466) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669463) (lf 1004423675531460664) (lf 135802102669463) (lf 135802102669463)) (node (lf 8255266891) (lf 9002839851673342902292) (lf 8255266891) (lf 8255266891)) (lf 3342675)) (node (node (lf 14832378005) (lf 6375899144) (lf 14832378005) (lf 14832378005)) (node (lf 6241738821) (lf 1098993770618060882) (lf 6241738821) (lf 6241738821)) (node (lf 16443662515) (lf 1098968476817358884) (lf 16443662515) (lf 16443662515)) (lf 9663963152)) (node (node (lf 88859811120682653817520134) (lf 81370236190740) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16443416725) (lf 134148203610120) (lf 16443416725) (lf 16443416725)) (node (lf 14020102025499227619436) (lf 134148204068912) (lf 14020102025499227619436) (lf 14020102025499227619436)) (lf 95667175669776))) (node (node (node (lf 5033271307) (lf 954863182198259756) (lf 5033271307) (lf 5033271307)) (node (lf 26941189365801) (lf 1004423674591936554) (lf 26941189365801) (lf 26941189365801)) (node (lf 1925349) (lf 945832893065232396) (lf 1925349) (lf 1925349)) (lf 3391789)) (node (node (lf 10268876933) (lf 123159664394326) (lf 10268876933) (lf 10268876933)) (node (lf 12416639145) (lf 120959097602116) (lf 12416639145) (lf 12416639145)) (node (lf 7584194661) (lf 1062930883168501780) (lf 7584194661) (lf 7584194661)) (lf 3473761)) (node (node (lf 1319063) (lf 14966128648) (lf 1319063) (lf 1319063)) (node (lf 16040714443) (lf 134155384815720) (lf 16040714443) (lf 16040714443)) (node (lf 16443662549) (lf 1098971775351783466) (lf 16443662549) (lf 16443662549)) (lf 981877088682983464)) (node (node (lf 22542605918217) (lf 1004418175557320724) (lf 22542605918217) (lf 22542605918217)) (node (lf 2040021) (lf 6979878920) (lf 2040021) (lf 2040021)) (node (lf 2105583) (lf 1062947375842918450) (lf 2105583) (lf 2105583)) (lf 954842294161932304))) (node (node (node (lf 9731940491) (lf 116556554731564) (lf 9731940491) (lf 9731940491)) (node (lf 11289920815357025861650) (lf 122609640030256) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 7047258181) (lf 1062926485121990668) (lf 7047258181) (lf 7047258181)) (lf 3424567)) (node (node (lf 12282159251) (lf 9150593980134220103758) (lf 12282159251) (lf 12282159251)) (node (lf 516151) (lf 115455096930374) (lf 516151) (lf 516151)) (node (lf 16175194347) (lf 828752495148138532) (lf 16175194347) (lf 16175194347)) (lf 3408241)) (node (node (lf 6509830169) (lf 860285394758287372) (lf 6509830169) (lf 6509830169)) (node (lf 102158438020455122562727954) (lf 828743699054886920) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880247) (lf 990889780730806320) (lf 16577880247) (lf 16577880247)) (lf 1335354)) (node (node (lf 57727649128457) (lf 1004400584444756004) (lf 57727649128457) (lf 57727649128457)) (node (lf 121510733373595) (lf 666609715228344332) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658034801) (lf 9003002001051137835064) (lf 8658034801) (lf 8658034801)) (lf 9150404799263056248856))))) (node (node (node (node (node (lf 286725) (lf 119856968712216) (lf 286725) (lf 286725)) (node (lf 11342758052) (lf 122606552907812) (lf 11342758052) (lf 11342758052)) (node (lf 9224371956382669815962) (lf 666609717644263436) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141303889133792) (lf 6979895364) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 5301739535) (lf 11677417518) (lf 5301739535) (lf 5301739535)) (node (lf 12416606373) (lf 6980100144) (lf 12416606373) (lf 12416606373)) (node (lf 7852564549) (lf 738671707312914452) (lf 7852564549) (lf 7852564549)) (lf 3359035)) (node (node (lf 7896026202252887867526) (lf 8265123247394833252438) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 581699) (lf 12818645062) (lf 581699) (lf 581699)) (node (lf 16040943791) (lf 90166933192740) (lf 16040943791) (lf 16040943791)) (lf 3539313)) (node (node (lf 10805780625) (lf 76972189843468) (lf 10805780625) (lf 10805780625)) (node (lf 133605361377491) (lf 1098959680723648520) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528440393833) (lf 101159767834672) (lf 66528440393833) (lf 66528440393833)) (lf 14227767363))) (node (node (node (lf 1409359877) (lf 6715398561528040243240) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131661) (lf 1062939679261450276) (lf 26941055131661) (lf 26941055131661)) (node (lf 123160135155924) (lf 765688905688498188) (lf 123160135155924) (lf 123160135155924)) (node (lf 3408145) (lf 1098999263142838342) (lf 3408145) (lf 3408145))) (node (node (lf 9731956877) (lf 113261912113206) (lf 9731956877) (lf 9731956877)) (node (lf 2007189) (lf 101161445654584) (lf 2007189) (lf 2007189)) (node (lf 66527500754985) (lf 81370840170516) (lf 66527500754985) (lf 66527500754985)) (lf 3375437)) (node (node (lf 1269899) (lf 122606552645640) (lf 1269899) (lf 1269899)) (node (lf 5302214667) (lf 1098989372571549770) (lf 5302214667) (lf 5302214667)) (node (lf 140753663541484) (lf 1098968476817063972) (lf 140753663541484) (lf 140753663541484)) (lf 3441021)) (node (node (lf 15369314469) (lf 1062972117002059788) (lf 15369314469) (lf 15369314469)) (node (lf 64327672045589) (lf 1062940778772611080) (lf 64327672045589) (lf 64327672045589)) (node (lf 2056315) (lf 990902974870536240) (lf 2056315) (lf 2056315)) (lf 6420223621556246741008))) (node (node (node (lf 4765048839) (lf 8855446054063609479208) (lf 4765048839) (lf 4765048839)) (node (lf 91277957943850287122137102) (lf 1098983323579875366) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1843421) (lf 9002812825677532119052) (lf 1843421) (lf 1843421)) (lf 3195173)) (node (node (lf 14161436819) (lf 1080983764853276730) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651925158) (lf 1098983324787834936) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15906726059) (lf 81370840334356) (lf 15906726059) (lf 15906726059)) (lf 3473751)) (node (node (lf 14832279693) (lf 111063492804616) (lf 14832279693) (lf 14832279693)) (node (lf 7315480589) (lf 122610311299164) (lf 7315480589) (lf 7315480589)) (node (lf 16309182643) (lf 91266444820518) (lf 16309182643) (lf 16309182643)) (lf 107212584615960)) (node (node (lf 127005875314855) (lf 860288693830090772) (lf 127005875314855) (lf 127005875314855)) (node (lf 12618104422856248573974) (lf 97863514603528) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1056891) (lf 97861233049650) (lf 1056891) (lf 1056891)) (lf 113259361976336))) (node (node (node (lf 11476770955) (lf 14227767340) (lf 11476770955) (lf 11476770955)) (node (lf 62125695688721) (lf 105015708942384) (lf 62125695688721) (lf 62125695688721)) (node (lf 1990887) (lf 1062926485121712140) (lf 1990887) (lf 1990887)) (lf 3506479)) (node (node (lf 1220741) (lf 136354072559706) (lf 1220741) (lf 1220741)) (node (lf 12416524441) (lf 14966128708) (lf 12416524441) (lf 12416524441)) (node (lf 131957302051044) (lf 747687702660694052) (lf 131957302051044) (lf 131957302051044)) (lf 3195235)) (node (node (lf 1269903) (lf 134148203995144) (lf 1269903) (lf 1269903)) (node (lf 1695889) (lf 747674506507681800) (lf 1695889) (lf 1695889)) (node (lf 2023543) (lf 93463186538538) (lf 2023543) (lf 2023543)) (lf 95668450738220)) (node (node (lf 31338833174537) (lf 81370840555540) (lf 31338833174537) (lf 31338833174537)) (node (lf 1117015867253227672) (lf 1098989367538040840) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2056383) (lf 945857082321043512) (lf 2056383) (lf 2056383)) (lf 6715371531134182948888)))) (node (node (node (node (lf 1106053) (lf 10201563160) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 909832139095752740) (lf 1400875) (lf 1400875)) (node (lf 68725987057755) (lf 738667307924226060) (lf 68725987057755) (lf 68725987057755)) (node (lf 3219847) (lf 1062960569982206020) (lf 3219847) (lf 3219847))) (node (node (lf 9731956875) (lf 117659421818926) (lf 9731956875) (lf 9731956875)) (node (lf 2007219) (lf 105015306387506) (lf 2007219) (lf 2007219)) (node (lf 15906676901) (lf 738671709728833556) (lf 15906676901) (lf 15906676901)) (lf 3547567)) (node (node (lf 10330428900450345598996) (lf 9150593986731289870426) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1728707) (lf 129757338239046) (lf 1728707) (lf 1728707)) (node (lf 1974385) (lf 801730898323456036) (lf 1974385) (lf 1974385)) (lf 3309941)) (node (node (lf 352291) (lf 122604942311436) (lf 352291) (lf 352291)) (node (lf 8929188018558074372242) (lf 828752495148040200) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13872528070710259515448) (lf 101162049536048) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 15033720928))) (node (node (node (lf 2483134469) (lf 100066832859176) (lf 2483134469) (lf 2483134469)) (node (lf 59926403964941) (lf 105014500917286) (lf 59926403964941) (lf 59926403964941)) (node (lf 778327) (lf 828739301008605196) (lf 778327) (lf 778327)) (node (lf 3195157) (lf 8707854105766852788298) (lf 3195157) (lf 3195157))) (node (node (lf 3422724115) (lf 123157516910646) (lf 3422724115) (lf 3422724115)) (node (lf 31339772796967) (lf 122607895101496) (lf 31339772796967) (lf 31339772796967)) (node (lf 13282160193960349040680) (lf 828743699860488212) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3408207)) (node (node (lf 10403094669) (lf 14965669896) (lf 10403094669) (lf 10403094669)) (node (lf 129207314800843) (lf 1004423677276291154) (lf 129207314800843) (lf 129207314800843)) (node (lf 7852679219) (lf 909817291662245924) (lf 7852679219) (lf 7852679219)) (lf 3383707)) (node (node (lf 30239724216359) (lf 860277698713649172) (lf 30239724216359) (lf 30239724216359)) (node (lf 16443416787) (lf 97859890708488) (lf 16443416787) (lf 16443416787)) (node (lf 8389615675) (lf 990907372917112880) (lf 8389615675) (lf 8389615675)) (lf 783705503087034384))) (node (node (node (lf 22541666230281) (lf 11677319212) (lf 22541666230281) (lf 22541666230281)) (node (lf 131403384971407) (lf 860288695306485802) (lf 131403384971407) (lf 131403384971407)) (node (lf 843877) (lf 7748461250260765179916) (lf 843877) (lf 843877)) (lf 3162407)) (node (node (lf 1243039678253408274) (lf 136353267253326) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 1515577) (lf 14965850180) (lf 1515577) (lf 1515577)) (node (lf 16846250155) (lf 8707773011286746021908) (lf 16846250155) (lf 16846250155)) (lf 3391835)) (node (node (lf 270363) (lf 115455096930312) (lf 270363) (lf 270363)) (node (lf 7315628045) (lf 1098999268176199772) (lf 7315628045) (lf 7315628045)) (node (lf 68727597867109) (lf 8707691956389057855526) (lf 68727597867109) (lf 68727597867109)) (lf 11274616867)) (node (node (lf 8486322024707362447522) (lf 122605479165972) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1108007568553951382) (lf 909828284765110280) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1007735) (lf 97863514751026) (lf 1007735) (lf 1007735)) (lf 131951059927056))) (node (node (node (lf 11476885643) (lf 16107044908) (lf 11476885643) (lf 11476885643)) (node (lf 62125695639569) (lf 14965833776) (lf 62125695639569) (lf 62125695639569)) (node (lf 1925283) (lf 8707773006888699510796) (lf 1925283) (lf 1925283)) (lf 3162419)) (node (node (lf 5838675991) (lf 15033401440) (lf 5838675991) (lf 5838675991)) (node (lf 32439015923739) (lf 134153237332036) (lf 32439015923739) (lf 32439015923739)) (node (lf 16108069092) (lf 6789167521225479897124) (lf 16108069092) (lf 16108069092)) (lf 3178857)) (node (node (lf 1564823) (lf 1004384090159480844) (lf 1564823) (lf 1564823)) (node (lf 131956429406352) (lf 76970377445384) (lf 131956429406352) (lf 131956429406352)) (node (lf 8121147447) (lf 1098971775351963690) (lf 8121147447) (lf 8121147447)) (lf 548908)) (node (node (lf 26940786647049) (lf 1062972117538930708) (lf 26940786647049) (lf 26940786647049)) (node (lf 67626072629275) (lf 1098999263142838280) (lf 67626072629275) (lf 67626072629275)) (node (lf 1958111) (lf 1098979471933341752) (lf 1958111) (lf 1958111)) (lf 10200907800)))) (node (node (node (node (lf 1138823) (lf 783718697226567720) (lf 1138823) (lf 1138823)) (node (lf 32438747488267) (lf 945846088077295652) (lf 32438747488267) (lf 32438747488267)) (node (lf 6510321749) (lf 8117306059743079727116) (lf 6510321749) (lf 6510321749)) (node (lf 3178761) (lf 1098993765584617540) (lf 3178761) (lf 3178761))) (node (node (lf 11745222795) (lf 136351119769646) (lf 11745222795) (lf 11745222795)) (node (lf 1515685) (lf 909832140035276850) (lf 1515685) (lf 1515685)) (node (lf 7986815079) (lf 765693307493105684) (lf 7986815079) (lf 7986815079)) (lf 3293509)) (node (node (lf 10805780629) (lf 105012755791880) (lf 10805780629) (lf 10805780629)) (node (lf 47834057990151) (lf 1004418179181199434) (lf 47834057990151) (lf 47834057990151)) (node (lf 70926084186161) (lf 828752498369429540) (lf 70926084186161) (lf 70926084186161)) (lf 3424633)) (node (node (lf 1400995) (lf 945832893937762316) (lf 1400995) (lf 1400995)) (node (lf 51132995625029) (lf 945846087204503560) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130805) (lf 111055641018416) (lf 16712130805) (lf 16712130805)) (lf 16644333688))) (node (node (node (lf 4630814725) (lf 119858042454056) (lf 4630814725) (lf 4630814725)) (node (lf 59926403915789) (lf 122606687125542) (lf 59926403915789) (lf 59926403915789)) (node (lf 1827031) (lf 945832893065068556) (lf 1827031) (lf 1827031)) (node (lf 3375385) (lf 1098993765584797778) (lf 3375385) (lf 3375385))) (node (node (lf 10134659219) (lf 8265069186607118663734) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730988573316399126) (lf 1004418177973239864) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1925227) (lf 8117396136133673811988) (lf 1925227) (lf 1925227)) (lf 3195219)) (node (node (lf 14832328845) (lf 101161445556232) (lf 14832328845) (lf 14832328845)) (node (lf 1053955576127045770) (lf 1062964973599031378) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577896691) (lf 990882084955062308) (lf 16577896691) (lf 16577896691)) (lf 3506559)) (node (node (lf 56628540203047) (lf 860280997248581652) (lf 56628540203047) (lf 56628540203047)) (node (lf 134704470319253) (lf 120952453464072) (lf 134704470319253) (lf 134704470319253)) (node (lf 138004951548122) (lf 1062970465587003440) (lf 138004951548122) (lf 138004951548122)) (lf 1008885487811002384))) (node (node (node (lf 9740061028098951421956) (lf 95665833492524) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1071961176664260750) (lf 105014769532970) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 942183) (lf 9002839847275296391180) (lf 942183) (lf 942183)) (lf 3162411)) (node (node (lf 10268876947) (lf 131955623329876) (lf 10268876947) (lf 10268876947)) (node (lf 66524279021593) (lf 115461539381316) (lf 66524279021593) (lf 66524279021593)) (node (lf 7584194667) (lf 990873288862040084) (lf 7584194667) (lf 7584194667)) (lf 3375457)) (node (node (lf 778255) (lf 122610311200776) (lf 778255) (lf 778255)) (node (lf 12322920488879339946054) (lf 129749620686943) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 13724918087124272316500) (lf 990885382684278826) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 927833893154439208)) (node (node (lf 1384489) (lf 909832138022010900) (lf 1384489) (lf 1384489)) (node (lf 1761433) (lf 111055641018376) (lf 1761433) (lf 1761433)) (node (lf 115457138689183988937637950) (lf 945853785262669874) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 8043735258429244735504))) (node (node (node (lf 1155085) (lf 1008922871206674476) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 122609103093808) (lf 1466419) (lf 1466419)) (node (lf 1876069) (lf 990868890815528972) (lf 1876069) (lf 1876069)) (lf 3326259)) (node (node (lf 10268893319) (lf 8265096221399022469198) (lf 10268893319) (lf 10268893319)) (node (lf 11585104751532957843482) (lf 111057050353734) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7584211023) (lf 8707628904894762926116) (lf 7584211023) (lf 7584211023)) (lf 3342697)) (node (node (lf 8191210140627507527822) (lf 105012756086796) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 102158438020456222141603906) (lf 1098955282677071880) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130775) (lf 828760191729549360) (lf 16712130775) (lf 16712130775)) (lf 13087653934)) (node (node (lf 57727112224777) (lf 860280998322323492) (lf 57727112224777) (lf 57727112224777)) (node (lf 138003542139091) (lf 6051198665889813790732) (lf 138003542139091) (lf 138003542139091)) (node (lf 8658067577) (lf 8707773031077955321912) (lf 8658067577) (lf 8658067577)) (lf 6715398552731947221016)))) (node (node (node (node (lf 1597579) (lf 1008898681950535720) (lf 1597579) (lf 1597579)) (node (lf 128654538793122) (lf 1004423674189283364) (lf 128654538793122) (lf 128654538793122)) (node (lf 12839492374438441861204) (lf 747674507178983436) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3293449) (lf 129749620686916) (lf 3293449) (lf 3293449))) (node (node (lf 1187857) (lf 981880384600621102) (lf 1187857) (lf 1187857)) (node (lf 16443187365) (lf 105015306682418) (lf 16443187365) (lf 16443187365)) (node (lf 16040911015) (lf 81368424251412) (lf 16040911015) (lf 16040911015)) (lf 3227975)) (node (node (lf 1269787) (lf 81370235961352) (lf 1269787) (lf 1269787)) (node (lf 12027736550504384708614) (lf 122609103339594) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13577380161132323209264) (lf 945846087204765732) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3219847)) (node (node (lf 88255274378863047984037892) (lf 105012756545548) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 46734814781461) (lf 1098968476816801800) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303956283577) (lf 129749620391984) (lf 141303956283577) (lf 141303956283577)) (lf 684626311150501904))) (node (node (node (lf 90169886736517) (lf 11275305000) (lf 90169886736517) (lf 90169886736517)) (node (lf 1433647) (lf 990896932522786854) (lf 1433647) (lf 1433647)) (node (lf 1585320401457348640) (lf 1098955282677366796) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3359007) (lf 9003074078436385194076) (lf 3359007) (lf 3359007))) (node (node (lf 12013723795) (lf 15033172026) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 105015709335608) (lf 100617327796375) (lf 100617327796375)) (node (lf 7181262891) (lf 81368558632980) (lf 7181262891) (lf 7181262891)) (lf 3424597)) (node (node (lf 1319053) (lf 14965833736) (lf 1319053) (lf 1319053)) (node (lf 7315480645) (lf 1098993765584724050) (lf 7315480645) (lf 7315480645)) (node (lf 16577880275) (lf 9003074047650059616292) (lf 16577880275) (lf 16577880275)) (lf 10939924496)) (node (node (lf 100617059377319) (lf 122605479002132) (lf 100617059377319) (lf 100617059377319)) (node (lf 134705007206549) (lf 828760191729549320) (lf 134705007206549) (lf 134705007206549)) (node (lf 14020102025499227619420) (lf 1099008059235991600) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 8855220860888101011472))) (node (node (node (lf 5033385995) (lf 963870381587218476) (lf 5033385995) (lf 5033385995)) (node (lf 26941189365777) (lf 105014769811498) (lf 26941189365777) (lf 26941189365777)) (node (lf 1990885) (lf 990868890010025996) (lf 1990885) (lf 1990885)) (lf 3457325)) (node (node (lf 1253525) (lf 131955757547606) (lf 1253525) (lf 1253525)) (node (lf 12416639129) (lf 120952655151172) (lf 12416639129) (lf 12416639129)) (node (lf 8389533805) (lf 1098959680724336660) (lf 8389533805) (lf 8389533805)) (lf 3490145)) (node (node (lf 1319055) (lf 129755190755336) (lf 1319055) (lf 1319055)) (node (lf 13893197967) (lf 1099008064269221996) (lf 13893197967) (lf 13893197967)) (node (lf 16712114405) (lf 801734196858339370) (lf 16712114405) (lf 16712114405)) (lf 1008898686447255592)) (node (node (lf 57727112241189) (lf 990896931314827284) (lf 57727112241189) (lf 57727112241189)) (node (lf 1745049) (lf 129749620391944) (lf 1745049) (lf 1745049)) (node (lf 2105567) (lf 1098976173398753330) (lf 2105567) (lf 2105567)) (lf 8265123208911926280208))) (node (node (node (lf 9731940485) (lf 1008923970718318636) (lf 9731940485) (lf 9731940485)) (node (lf 12282388627) (lf 120959097602096) (lf 12282388627) (lf 12282388627)) (node (lf 7047258149) (lf 1098955282677825548) (lf 7047258149) (lf 7047258149)) (lf 3506487)) (node (node (lf 14429642899) (lf 981901275321548884) (lf 14429642899) (lf 14429642899)) (node (lf 516143) (lf 122609640030278) (lf 516143) (lf 516143)) (node (lf 16175194343) (lf 90164517273636) (lf 16175194343) (lf 16175194343)) (lf 3441009)) (node (node (lf 6509830161) (lf 860288693293219852) (lf 6509830161) (lf 6509830161)) (node (lf 102158438020456222074355730) (lf 81368424022024) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577781975) (lf 97863514603568) (lf 16577781975) (lf 16577781975)) (lf 1597498)) (node (node (lf 57728185999369) (lf 860288694903832612) (lf 57728185999369) (lf 57728185999369)) (node (lf 138003407855819) (lf 666609715362562060) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658034785) (lf 1062950674377801784) (lf 8658034785) (lf 8658034785)) (lf 10201022488))))) (node (node (node (node (node (lf 548869) (lf 123155503644696) (lf 548869) (lf 548869)) (node (lf 101166412513444) (lf 105014366879780) (lf 101166412513444) (lf 101166412513444)) (node (lf 1810525) (lf 8707529812508821061644) (lf 1810525) (lf 1810525)) (node (lf 3162371) (lf 129749620408388) (lf 3162371) (lf 3162371))) (node (node (lf 5301723147) (lf 954858784151781422) (lf 5301723147) (lf 5301723147)) (node (lf 16443187379) (lf 129755190755376) (lf 16443187379) (lf 16443187379)) (node (lf 7852564517) (lf 7453223277486374420500) (lf 7852564517) (lf 7852564517)) (lf 3391803)) (node (node (lf 1253401) (lf 8855446079352376918102) (lf 1253401) (lf 1253401)) (node (lf 614467) (lf 6980100166) (lf 614467) (lf 614467)) (node (lf 16040911023) (lf 1062939679261065252) (lf 16040911023) (lf 16040911023)) (lf 3178869)) (node (node (lf 15100813457) (lf 122604942295052) (lf 15100813457) (lf 15100813457)) (node (lf 120410953375891) (lf 747687700647411720) (lf 120410953375891) (lf 120410953375891)) (node (lf 70926621122665) (lf 909828284765110320) (lf 70926621122665) (lf 70926621122665)) (lf 14228676692))) (node (node (node (lf 2483101701) (lf 95668786282536) (lf 2483101701) (lf 2483101701)) (node (lf 59926672416811) (lf 1098983323445657636) (lf 59926672416811) (lf 59926672416811)) (node (lf 1826911) (lf 6789167508031340363788) (lf 1826911) (lf 1826911)) (node (lf 3457297) (lf 129749620686918) (lf 3457297) (lf 3457297))) (node (node (lf 10805715085) (lf 116560447045686) (lf 10805715085) (lf 10805715085)) (node (lf 16443023509) (lf 122607895085112) (lf 16443023509) (lf 16443023509)) (node (lf 66528037642341) (lf 1062930883168043028) (lf 66528037642341) (lf 66528037642341)) (lf 3391821)) (node (node (lf 1794203) (lf 105014500835336) (lf 1794203) (lf 1794203)) (node (lf 58829979639883) (lf 1098989367538212938) (lf 58829979639883) (lf 58829979639883)) (node (lf 1990771) (lf 1062939679261245476) (lf 1990771) (lf 1990771)) (lf 3473789)) (node (node (lf 15369281669) (lf 1098983321835044876) (lf 15369281669) (lf 15369281669)) (node (lf 64327135043605) (lf 93461709930504) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389615731) (lf 111057654333488) (lf 8389615731) (lf 8389615731)) (lf 92368640737296))) (node (node (node (lf 11208351879) (lf 1080956277868068904) (lf 11208351879) (lf 11208351879)) (node (lf 91277957943849737030778894) (lf 1099000915765919782) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 17248821469) (lf 828739301813977100) (lf 17248821469) (lf 17248821469)) (lf 3260709)) (node (node (lf 7748434236364146507923) (lf 116562057658446) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 1099000916973879352) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16040943819) (lf 1062930883168206868) (lf 16040943819) (lf 16040943819)) (lf 3490135)) (node (node (lf 1810581) (lf 111057050353672) (lf 1810581) (lf 1810581)) (node (lf 7315628101) (lf 1062970471157170268) (lf 7315628101) (lf 7315628101)) (node (lf 9224480056519836713138) (lf 828753595465138214) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 13087473688)) (node (node (lf 100617059360903) (lf 1004403881905946644) (lf 100617059360903) (lf 100617059360903)) (node (lf 16577650899) (lf 1062947375842476040) (lf 16577650899) (lf 16577650899)) (node (lf 1056887) (lf 909824986230325298) (lf 1056887) (lf 1056887)) (lf 116557896908816))) (node (node (node (lf 13624254603) (lf 14362001452) (lf 13624254603) (lf 13624254603)) (node (lf 26941055115281) (lf 122607894986800) (lf 26941055115281) (lf 26941055115281)) (node (lf 1892515) (lf 1098955282677547020) (lf 1892515) (lf 1892515)) (lf 3178801)) (node (node (lf 1745045) (lf 14630748250) (lf 1745045) (lf 1745045)) (node (lf 16711622825) (lf 129755190755396) (lf 16711622825) (lf 16711622825)) (node (lf 131957302051044) (lf 747687705076613156) (lf 131957302051044) (lf 131957302051044)) (lf 3260771)) (node (node (lf 1564827) (lf 134155384815624) (lf 1564827) (lf 1564827)) (node (lf 1974497) (lf 76969035268104) (lf 1974497) (lf 1974497)) (node (lf 8121147507) (lf 93465468239914) (lf 8121147507) (lf 8121147507)) (lf 107214061027372)) (node (node (lf 57728185999399) (lf 122605479460884) (lf 57728185999399) (lf 57728185999399)) (node (lf 1794139) (lf 1098993765584617480) (lf 1794139) (lf 1794139)) (node (lf 2023663) (lf 990893079265837112) (lf 2023663) (lf 2023663)) (lf 92369177608216)))) (node (node (node (node (lf 1138821) (lf 8265069170114444247064) (lf 1138821) (lf 1138821)) (node (lf 32438747504683) (lf 909817291058266148) (lf 32438747504683) (lf 32438747504683)) (node (lf 6241869909) (lf 6789140486433576091660) (lf 6241869909) (lf 6241869909)) (node (lf 3285391) (lf 1098989367538040900) (lf 3285391) (lf 3285391))) (node (node (lf 9731956871) (lf 119858445107246) (lf 9731956871) (lf 9731956871)) (node (lf 12013838485) (lf 97862910771250) (lf 12013838485) (lf 12013838485)) (node (lf 16443547813) (lf 8707601874500905631764) (lf 16443547813) (lf 16443547813)) (lf 3178821)) (node (node (lf 10330428900450345598984) (lf 12818571332) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 5704818693) (lf 134153237332038) (lf 5704818693) (lf 5704818693)) (node (lf 62129856946281) (lf 7453286336677250744356) (lf 62129856946281) (lf 62129856946281)) (lf 3252619)) (node (node (lf 417827) (lf 909804096918732812) (lf 417827) (lf 417827)) (node (lf 8929206032956583854226) (lf 90164517175304) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13872496543863466164280) (lf 1062950674377408560) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 15033983072))) (node (node (node (lf 4630618117) (lf 11274764328) (lf 4630618117) (lf 4630618117)) (node (lf 26941055082509) (lf 860285396503117862) (lf 26941055082509) (lf 26941055082509)) (node (lf 778319) (lf 76970377740300) (lf 778319) (lf 778319)) (node (lf 3277077) (lf 1062960569982451786) (lf 3277077) (lf 3277077))) (node (node (lf 5570207763) (lf 131953610063926) (lf 5570207763) (lf 5570207763)) (node (lf 65424633258007) (lf 909832140437930040) (lf 65424633258007) (lf 65424633258007)) (node (lf 13282196222757368004648) (lf 828743699994705940) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3457359)) (node (node (lf 1269909) (lf 105015306240008) (lf 1269909) (lf 1269909)) (node (lf 129207314768011) (lf 115461539561554) (lf 129207314768011) (lf 129207314768011)) (node (lf 7986896947) (lf 8707773020082839044132) (lf 7986896947) (lf 7986896947)) (lf 3408255)) (node (node (lf 30239321546759) (lf 738671709124853780) (lf 30239321546759) (lf 30239321546759)) (node (lf 14295916693) (lf 101158828245000) (lf 14295916693) (lf 14295916693)) (node (lf 8255135803) (lf 115455700910128) (lf 8255135803) (lf 8255135803)) (lf 819734300642869264))) (node (node (node (lf 9740061023700435124228) (lf 954858784151683116) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 131403384938639) (lf 105014769516586) (lf 131403384938639) (lf 131403384938639)) (node (lf 876645) (lf 8117396131735627300876) (lf 876645) (lf 876645)) (lf 3211559)) (node (node (lf 10182981044251920580612) (lf 117661971955796) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 31339772715033) (lf 111063492804676) (lf 31339772715033) (lf 31339772715033)) (node (lf 15772246187) (lf 9002920916466635718676) (lf 15772246187) (lf 15772246187)) (lf 3490139)) (node (node (lf 778273) (lf 122609640030216) (lf 778273) (lf 778273)) (node (lf 1495254456089526284) (lf 1098999263142862940) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 68727597867093) (lf 91266444984358) (lf 68727597867093) (lf 68727597867093)) (lf 11275624488)) (node (node (lf 8486285992611741450374) (lf 105013293137940) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1761493) (lf 990893079265738760) (lf 1761493) (lf 1761493)) (node (lf 1007727) (lf 1098976173398458418) (lf 1007727) (lf 1007727)) (lf 136349106503696))) (node (node (node (lf 13624369291) (lf 16643981356) (lf 13624369291) (lf 13624369291)) (node (lf 11215841098488869093392) (lf 12818366512) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1990851) (lf 9002920912068589207564) (lf 1990851) (lf 1990851)) (lf 3195187)) (node (node (lf 5838659603) (lf 136355548954736) (lf 5838659603) (lf 5838659603)) (node (lf 67623924949019) (lf 134148203995204) (lf 67623924949019) (lf 67623924949019)) (node (lf 1957999) (lf 765702101170208804) (lf 1957999) (lf 1957999)) (lf 3211625)) (node (node (lf 1826967) (lf 860277698176778252) (lf 1826967) (lf 1826967)) (node (lf 1728595) (lf 909804095508938760) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 1062942977796407338) (lf 7986667575) (lf 7986667575)) (lf 1597484)) (node (node (lf 57727649128485) (lf 1098983322371915796) (lf 57727649128485) (lf 57727649128485)) (node (lf 104576584825608357357961242) (lf 129749620686856) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1958079) (lf 1062950674377523256) (lf 1958079) (lf 1958079)) (lf 954846689523761176)))) (node (node (node (node (lf 1204359) (lf 11274649640) (lf 1204359) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 1004418176631062564) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 68725987057749) (lf 738667311682322444) (lf 68725987057749) (lf 68725987057749)) (node (lf 3211529) (lf 120953259130948) (lf 3211529) (lf 3211529))) (node (node (lf 11745222791) (lf 11677958190) (lf 11745222791) (lf 11745222791)) (node (lf 1515669) (lf 990896933328093234) (lf 1515669) (lf 1515669)) (node (lf 7047274567) (lf 8707628896098669903892) (lf 7047274567) (lf 7047274567)) (lf 3342661)) (node (node (lf 12416393365) (lf 76972189384712) (lf 12416393365) (lf 12416393365)) (node (lf 12027736550504854511682) (lf 990902975072010314) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13577380161132323242088) (lf 8707691955289546227748) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3449251)) (node (node (lf 1466531) (lf 1004418175020449804) (lf 1466531) (lf 1466531)) (node (lf 64327672045651) (lf 990882084149297160) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905775554745) (lf 115454224400432) (lf 136905775554745) (lf 136905775554745)) (lf 16644595832))) (node (node (node (lf 10000375941) (lf 123156577386536) (lf 10000375941) (lf 10000375941)) (node (lf 11068532859376786292748) (lf 122606687141926) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1827023) (lf 990868890009862156) (lf 1827023) (lf 1827023)) (node (lf 3424537) (lf 9003074072938827055186) (lf 3424537) (lf 3424537))) (node (node (lf 10403094675) (lf 8265123229802647207990) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 990896933730746424) (lf 101717107859607) (lf 101717107859607)) (node (lf 7315742795) (lf 828743702276407316) (lf 7315742795) (lf 7315742795)) (lf 3277139)) (node (node (lf 1810587) (lf 122607894986760) (lf 1810587) (lf 1810587)) (node (lf 1053962173196812426) (lf 1062964968028889170) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846332147) (lf 8707854084876131860516) (lf 16846332147) (lf 16846332147)) (lf 89619861700624)) (node (node (lf 88859811120685952419553314) (lf 1004396185324437524) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 16443482325) (lf 6979715080) (lf 16443482325) (lf 16443482325)) (node (lf 68727329366109) (lf 1098999263142838320) (lf 68727329366109) (lf 68727329366109)) (lf 1080943082922672144))) (node (node (node (lf 1138699) (lf 12214255660) (lf 1138699) (lf 1138699)) (node (lf 1071961176664227982) (lf 1004413778987139114) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 106994141370981130044981282) (lf 76970512121868) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3195179)) (node (node (lf 10268876947) (lf 136353669906516) (lf 10268876947) (lf 10268876947)) (node (lf 1405154423445192728) (lf 115455096930372) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 62129722712109) (lf 8707854076080038838292) (lf 62129722712109) (lf 62129722712109)) (lf 3408225)) (node (node (lf 86441664369572614215221262) (lf 12818645000) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12322920488879339945998) (lf 129757338239080) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13724936101522781798484) (lf 93465468076074) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 954855490918711336)) (node (node (lf 26940786663461) (lf 1004413777510744084) (lf 26940786663461) (lf 26940786663461)) (node (lf 1843413) (lf 115454224400392) (lf 1843413) (lf 1843413)) (node (lf 2105595) (lf 990889781536456754) (lf 2105595) (lf 2105595)) (lf 8265096187314162008080))) (node (node (node (lf 3020038157) (lf 1080980466318344236) (lf 3020038157) (lf 3020038157)) (node (lf 32439284424723) (lf 115461539381296) (lf 32439284424723) (lf 32439284424723)) (node (lf 7315726437) (lf 8707854071681992327180) (lf 7315726437) (lf 7315726437)) (lf 3359031)) (node (node (lf 12282175639) (lf 8265105228598277226574) (lf 12282175639) (lf 12282175639)) (node (lf 1564735) (lf 122609103093830) (lf 1564735) (lf 1564735)) (node (lf 7584210991) (lf 9002776810074652622884) (lf 7584210991) (lf 7584210991)) (lf 3285391)) (node (node (lf 1318945) (lf 76972189679628) (lf 1318945) (lf 1318945)) (node (lf 102157552558725185994768402) (lf 738671705165299720) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130743) (lf 97861098684464) (lf 16712130743) (lf 16712130743)) (lf 12215148598)) (node (node (lf 31339370061833) (lf 105014366699556) (lf 31339370061833) (lf 31339370061833)) (node (lf 121510733439131) (lf 666609713886167052) (lf 121510733439131) (lf 121510733439131)) (node (lf 8658067569) (lf 9002956965054864048184) (lf 8658067569) (lf 8658067569)) (lf 95667712540696)))) (node (node (node (node (lf 7158066364012550996100) (lf 1080956277062205480) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128654337392778) (lf 105014367158308) (lf 128654337392778) (lf 128654337392778)) (node (lf 15101305051) (lf 6789149493632830849036) (lf 15101305051) (lf 15101305051)) (node (lf 3326217) (lf 134148204068932) (lf 3326217) (lf 3326217))) (node (node (lf 26939175837705) (lf 9150666020136072118318) (lf 26939175837705) (lf 26939175837705)) (node (lf 16443187349) (lf 1062954527366152242) (lf 16443187349) (lf 16443187349)) (node (lf 16577781927) (lf 909808493555744788) (lf 16577781927) (lf 16577781927)) (lf 3293511)) (node (node (lf 6107389979) (lf 122605478772744) (lf 6107389979) (lf 6107389979)) (node (lf 1663051) (lf 1062960575552520266) (lf 1663051) (lf 1663051)) (node (lf 13577380161132188991536) (lf 990882084149559332) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 3375485)) (node (node (lf 10773348921001831055364) (lf 76972794044428) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 64327135158293) (lf 91262686642184) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712114361) (lf 134148203774000) (lf 16712114361) (lf 16712114361)) (lf 83572547584016))) (node (node (node (lf 1105927) (lf 8265069178910537269288) (lf 1105927) (lf 1105927)) (node (lf 26941189349415) (lf 1004423674323501094) (lf 26941189349415) (lf 26941189349415)) (node (lf 12987084341976450695200) (lf 801717704049704972) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3490079) (lf 1099008059235991656) (lf 3490079) (lf 3490079))) (node (node (lf 14161207443) (lf 16107044922) (lf 14161207443) (lf 14161207443)) (node (lf 135801968418983) (lf 101162049855544) (lf 135801968418983) (lf 135801968418983)) (node (lf 16040960235) (lf 909808493555908628) (lf 16040960235) (lf 16040960235)) (lf 3359063)) (node (node (lf 14832377997) (lf 12818366472) (lf 14832377997) (lf 14832377997)) (node (lf 5033730061) (lf 1099000918718709842) (lf 5033730061) (lf 5033730061)) (node (lf 16577880243) (lf 765703199339659302) (lf 16577880243) (lf 16577880243)) (lf 9664225296)) (node (node (lf 96218610196615) (lf 860285395295158292) (lf 96218610196615) (lf 96218610196615)) (node (lf 1098999269653364884) (lf 97861098684424) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 14020102025499227553884) (lf 8117396152626348228658) (lf 14020102025499227553884) (lf 14020102025499227553884)) (lf 100065222246416))) (node (node (node (lf 5033517067) (lf 475180) (lf 5033517067) (lf 5033517067)) (node (lf 62125695688749) (lf 1098983323848310826) (lf 62125695688749) (lf 62125695688749)) (node (lf 1876163) (lf 76972793823244) (lf 1876163) (lf 1876163)) (lf 3506477)) (node (node (lf 14295441557) (lf 14362312790) (lf 14295441557) (lf 14295441557)) (node (lf 16711622839) (lf 122610311200836) (lf 16711622839) (lf 16711622839)) (node (lf 68727060930605) (lf 9003074038853966594068) (lf 68727060930605) (lf 68727060930605)) (lf 3514795)) (node (node (lf 1564833) (lf 129749620613128) (lf 1564833) (lf 1564833)) (node (lf 1071978770998050958) (lf 1099008059235991647) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16712114389) (lf 828755794488393770) (lf 16712114389) (lf 16712114389)) (lf 1080956280485314600)) (node (node (lf 31339370061863) (lf 990873288258060308) (lf 31339370061863) (lf 31339370061863)) (node (lf 2040033) (lf 134148203773960) (lf 2040033) (lf 2040033)) (node (lf 2105535) (lf 9003074055346641010738) (lf 2105535) (lf 2105535)) (lf 981863891926204432))) (node (node (node (lf 79174300680324) (lf 1008926169741606956) (lf 79174300680324) (lf 79174300680324)) (node (lf 16308953267) (lf 120952655151152) (lf 16308953267) (lf 16308953267)) (node (lf 7852630117) (lf 9003074034455920082956) (lf 7852630117) (lf 7852630117)) (lf 3522871)) (node (node (lf 12282159239) (lf 8855446078252865290324) (lf 12282159239) (lf 12282159239)) (node (lf 1564855) (lf 120959097602118) (lf 1564855) (lf 1564855)) (node (lf 16175194319) (lf 90164651491364) (lf 16175194319) (lf 16175194319)) (lf 3457393)) (node (node (lf 1319065) (lf 828739303625916428) (lf 1319065) (lf 1319065)) (node (lf 120410953392339) (lf 945837291111350280) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577650871) (lf 1062947375842476080) (lf 16577650871) (lf 16577650871)) (lf 13825761358)) (node (node (lf 101716168335525) (lf 1004403882979688484) (lf 101716168335525) (lf 101716168335525)) (node (lf 8191345281055680184474) (lf 7453151215494289850380) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8657969249) (lf 1098979471933636664) (lf 8657969249) (lf 8657969249)) (lf 113259898847256))))))
set_option maxRecDepth 524288 in
private def p25583 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18ee346863a8cff1a3433f46298d1a18a20abc6df02ad1aa636f86a88d631b7c358468b8dbe1b3a335c68b0cd5192e345864a8c3f1a2c30f46758d1619d2005c6d300151ae636986b88dff1c0437f46af8e021aba331c7010cc51976380865c8d7b1c5c35e46c38e2e1b0a385c7230e411b3639186cc8d4f1c8c35346878e461a1a32dc7230cb51b9639686e48c231cb430846cb8e5a1b2a35fc72d0d7d1aae39686aa8d0b1cb434246778e5a19da37bc6f70e151a0e37b86828d471c3c35146218e1e1882340c71d0d0119a638e86688c831c6c32046078e36181a359c71b0d65175639985d48dd71cbc2ea46e98e6a1752373c7310ba91b9639585d488af1b9c22b46e38dca115a320c6e308ad18fe37584568c7b1ba422b41578c7e055a31dc64102ad184631e8156824318ec090400b8c22002a305c60b0015181e303800a85eb0be417a43c3885a0f0a1e2c42d07890d56217835486b310bc1ac437b86120dea77cc429087d10ee214843a887b10a421e4ec9861a3b2277bc17d08813a761858e9c9d3f0c2c74f4ea58a8a3a9274ac30b1d2939ee2418e7a85e70be41794e9786163a5a746c3051d1939b61808e6c84a70c041294259860209621afc43706bd086e0ca821a843b065410e433986160ce2199c30b06650cc61858330858b0bfc16242c985fe0b22165c2ff05950e26186838883a3064c0e841cd832607320e9c19303a5087e0ca821e9c9b01a47264391861a0e421c5c30d0715072e0c981ca879b10d41e642c385fe0b0a163c2ff058d0a060cb828084430654110433586160cd219bc30b066d0e3e186838e880b10cc2024401886610021ffc43307fd100e21984029deb12347504ec5861a3b1275dc1951d7539e617f8e788c5702b413c862b01a13bce36c86378e2e18da12ac1cb03a2127412a4ef180660c42777c0d11ddb3acc1884eeb8cfa1b1e36f86c68cf71c5c33d4ee9808e05d2773c5010a493b962aa83110d2a1c32771c0ad1da53b86318870c849f17c412781749dbf025c04a801e86230c0c1884edd84ce09a43e6438d861a0e3276dc459035138461cf8e109c270e9c1cf8e1287df047c2d7837107dd34760c2811a9913322468e8c850732347a221c42908853b6627e84fb08e53b5e36c87158e2e1c5276aced50fce0b4c4164ed585aa0b443fc4e3391aa23741b888e298df0cf41a58c6e9c37336470d839d1c653b4e1818033019e3acc188438d8a8a0e32458c8b110153b464f88b3f073a2bc2767cd9f19520e746d8438d818a0e32766c15902c6046a32cc68b0cb122c641d82cf11613b2e0b0816f02353b2605d838e9d8f10d421883e49d8b10cc21a83889d87127c24e85f084f3063c13c4d3382fe046a645c30d01760e32644cd3319120e546454d3387460e746994ec1861a0e3275fc497008612bc02886998de61876369861c8cc31a643304ebd8106091275dc4cf00e2087a12bc30104ad31de23d84ae98d3141c282847298b331646348c5d067a31da634cc5918d20cec6304c6d88f60c42634c34118b331b4634834718b13ae60fd81e118412e965d28bb903c62fba75bc343067e386234ac6d30d2918c636986309d6b0b542aa4eb38d2e18ce34586329d63118c23285b49d5f116c22e85b48df71c8439186fa9d5b13dc26f851a888310a42ff84409d57120c25c818d00b239ec10b8ea98caa190a315c66d0c553a9e02f82168cdb1c6c3364ea5818a0e42158c2fb05613a8e30b86909d4300e40d44e9f80ce0cca74ec127024a0cca74dc43501fa007c09181749d331cb433041a9832206a20e7c193039d3a5e03383349d2b019c19b4e938986139a36ec6df0db902d601b80b5003d0bce2d7811f05e53a461d380ad01a13a3e23e819e9d1b126c022831c9d170674744c04f1d0f191430bc71d0c2d3a16021810700a13a0e0c48643033d3a060fa819c9cff18243474e7d83de088c0ce4e7b831200b411a81a09cf315fc08182c69cef0e7c05780d09ceb121c0d04e7381a239c6323862f8dee18ba31cc6390dbe1c62737c15d02b6095c2f382c89cdb140412b4e6985f603ac2b682b30b2219dc396871096c72d8c118822f16e52d8e5b182331735184e18584cf00e20cd2306c4790c2e187430686130e121bcc2aa8455095d32ae1518295197502de15182891955001600280031cd102d605b80b502e93986336871b0e0d1936730864c9cd70c0412a4e698a5a09e2733c0f705ba046a732c0fd02e91a7e369869e8d331cb437c46098c121a62731c6991cc31c6c37646558e36195272fc3411b311ade07c81748c1f183c35b4007800e000472ec49706351bbe257869b8c1a1bba338c60f0ce119be306869a8c9f193c38e866e9cb7123470e42518602094272cc64f0e3a195a72bc71b0c99395624c84ae8c4f1b6c276c7010c4d04060c0807d029503f607e8101003d13a6276845b09d1394e07f80fb003d394607a80f3003d393e2718077069d3566342872d0e3d30966148c25046a3562614c231045e088c6144ce9981a341c1168ce89c9b064c124821a983734f468482331835392e11a8231187939267248de7067e37c2724c3430692378a723ce471bea0d2c6f14e47868a0cfc6f5419d83120672722c5df0bba390e023804902e939067208e430046009c5fa4e439c822ddc0168b609c830094015803116c5) (q (ReplayFast.packedGroup 6 0x12f425c8353066a2c7a790cf2109593f2e25c86409d07181c7414fc988ca0a027e3c353096a0c8c74b89449f8b11f479186d29f873a1c0ce4fb9943e07fc55e4fb58436292a738c0ad1ce13a562998640948b002c3244a438062042c7384a4185fe0c0451ec331066628ce2318a31802a074a517c4c31d2928ae78881a093e7125c18b49b387e63a524b9c44507c9249e4d98973148a0a64493497392e628f47da89f3148211f451589b3006206843248631145e0e940684973829228cc518897294730e9c1884a319f6a27cc520847d145626cc01881a10c9218c4517834b14860cfc51c84c309d6122c06883a7148926ce4d982971461154e32386f70aa528c61528a309f470bfc180888105a61fda518cfb513e6290451881f30bbe17ac52285a30b12080c41d4a2b9f6a28ac4f9492794823ed44f9892703ea03240b6815f1462081c08d8fb8945728ac7da89f31f763b847d14a3b8a72158a517c0af015a28ec5178a2d85fe03142a28280945728ac1118a2c9f8323bc7dfc2d3115d3ed67da82a113653ef615185a29f6b03247da8fbb14560a54518816d02be0c04493811b02161ff43fb820f0fd93eee1808fac9f6b0a5451885df0bd60c044b982a3148a3ed452085a30b12230444a820f14563b84521823314593ee608587e69f6f042c75f4fb58546291414a8a311f6a29042c4886e9f6b0a8c14a85df0bd6168a7d9c10b0f393b861808f1c9d6b14b40568ee104f219cc33686310e0e3ad40674ee1859e0b440678ee10aa93ec626782209f5f3bac7c44fad80ca086a738c0cf1ce21b4a7d5c49700860c727d4c0cf1f4f39c40cf4fa5892e31da7d1ca43046a25ca7d0c52d0aa93e7e77583c49eaf13dc7ab4f9d85f216b43724f9b832a064c12945438c02149229fc5430a7d3e662d685be9e4f022c7934f978bb2179c2924f958ad603b41e24f5382fa02147a984429f27009c0f884871f230144743819e9f1f05ec7c6c10d0c6e1b642214f4d8bf23d327c5c08d011e007a79bc17d1e6d3e262b780f105653e1e076856b07853e166dc8bef03da34e27c1c1f11a093e067c08f831a2a07b46c64f8383f607d467d4f81975e2f440f78b8c9eff05ec3704f7d8b5a3a3a370c4431ef219fc3704f7b9ca6007c13e82c6816b01940ca80b49c130b4c7044f7985a603ac2b682b29eef3ddc11a82331a093dde61c8231182d3dd669c8db9045e31ea7b9cebb032a10140368129043e11ac00f451d895214727b8c4df0b853dbe08183cc9edb16ac7474f6b8ad6163242ec0eb01da2172704c0eb1ecd030e62c872b1c120d2c71640bf818602fc0ba4f698b5a17223f9c7f309ba1fc2409c4e309c2204a7b3c5fd1de705ec77948c58b5a16ac4624f658bfe137c2d5840d0b7d3d8e11489f69e8703c47a14f6180ca3d7e2628220812f025c0e3825681473c3c0514f5d808206ea7a3c5091e8d3d6e266821e9eb316ac2df4f5784ca146a7aac0fb05853d4e1ab8f518d5e1b6a7a7c41702f63d3677c8e750b793a3e2fc8e8e9e973b7c12b4f49861a0c2c1ff4f478132095a7a2c15301453d0e2b782b09e7f17642ed8f3e9e831a6c3714f3d837a094c12885e71e793cfe0de82571e7b05ac1644ead81323ab279dc4af0d361a4279cc6c30db1188e31183569e6f02140504f119e220c4279ac0850c513cce35f86d508853a6e03e8e9a824b048c092801e9e6306ac1044f2f8a72322a356c6cd0d593cb661b8c2f067630ca795c33f1b3915e62bc85f09e530c84793c4f906ad14fe29f85f09e4b067c7908c769e4712bc790c69b0c893c7e78f83490686365278fcd99067e3692311c62301413c76262821c8d6f10d435b4f1b81b6035400f4f198dba10ea779c4431de6043a1c1c5d70bb6100c2008ebb07063b7c7354f178356081278ac25104ae141410f4f13833e3c4632586969e1f189c2214f0d830a3c14785c16b02350fc62d7832107e13c2604583589e0f15bc07883c49e0b06140544f0381ee0b1a397c11f0b5e0bd237cc0f7059117262fc841909c63a3a28fc1270805037e0bf80df0295090e77d851a82a316b439784f7041e1be474c868502a2090a28cc51f0b921462780c6dd08853bfe0488e6a9dfb024475b4efb9d7a110a0a8c15105e9147627a851c9d7b1b7438146238d56188a75bc5011cd53ab62848e6a9d5713e41224ea789c608e2748c60f0d253a3e77c8e7d8b7e39d638586d69cdf07a46824e698d2a18f232cc6590c7d397637286d48e0b002c31e46298142146c314870498db121477244578dee115a5d3c39b193922c65b38bb9045a2e9a39acc391b7208b46ab47338a02094a398c4851d05093e180824e84ab064c12a443f8bfa10fa397c5f71d591cb61698e6887df10ac1f7472b868a3ada391c02918d91c8617e8ebc8e3b3b54458471b846a3aaa38bc4bd1d4d1c3e0af8e6e8e030c1472e46df806239d2369c1891d1d1b3e0198e908d1b11f473e40b7854202da121c2fd0485085e0c6821686570c1c1954317860a0c5a18ec30506390ace17d82b28377062c0dd41b7831606da0dcc18b0371091617e8244856b0bec15a42f185f20bc2123c2fd048d067e0c4819e833706240cd41a18312068213dc18f04f50de6184837886330c1418c431b860a0c6a1bac30906e90df6184837c86ef0c241bb43f188560fc21abc42f06ad) (ReplayFast.packedGroup 6 0xbfc180829f0ac61194511c20b039925760198311073a0e9c5098a270a722516245856281c7281c07181d5128a2482311c2ff1da602ac056828113f1038e1c98623125227e408380e31dc626b24a2c49700860e4c18187230d1e182418d83530d221a6c34b861f0052013c256809d0a1a0f5c1b6492985fe1c7417589fc8abf281c50f82ff0602160c49482e71242072c0e686230052005400b846308ca27e44a283930abe0c4451386930a5a1bdc2aa4945860208844fa818f0086125c18189450d1e182418d831d06a60f0419a8ec1141a284c25e8e94928b0c0c39189450b3e289a4a2c3a107360e9c50c8a13135a0e3c1f98145141a0cfc4b749298b06281c50f85df0bd627f42d18921005207f475f810b054a26b2489c3a71dc514be01a852f033d179602180508a1f258c2c4893289b300c408581f11f2112de04f804e82cf059c5648ae114022b9c24b893903ea009c7f3819e82cf059c26c852d1e5e12dc5038b090a1e07d42f2450f96120cf4489894509723f5c52a44b79e5e12dc511850f12b914be322869b1f49143e01a84970a5a063c181804303ea3f647e986090c820c4418d83a107360d4c1918b47166a2c7c1f98a40896f3cbc24b852d031e0c0c17f83010a1e248402184b703aa072c0e6801508c608844fa84b9067a18f4506869f0a5e0cd225bc497031e0c0c19e8a0d1fae27d425c84b70c79143e29682ff0602143c0ea81f503960734489801508c612e4110892889b3059c26c8a1f153a00d45168623165e07547ef44d986063ed45038a911612062401a8a2d0c462be40ea852b0736067c32186490c8e1a5437b87230aae243c26c86409f6b3ed4516862303aa3f245118b35006a3f7e1cd8fcd9e22067a7e4c62303aa28b424b830305fe0c042878a130a560e6c7e481d308c611941408019017208844d689f50066063425c8e6906213f2618182ff060200fc00a801705022484234872304421a3c4fa818d1f99188e17f83010396073400b8fc88a1f00d40c484970606067c39886490c8a1a5434d83111f4a12b42a584d50c81059e17f830102ce3f7c7da850f002e0a04232853b039a2bb45878963144e2d740ea80290c45143e7da850f1fc13f9e322869b095a3f962898a6893d3010c08580508a1f0bfc18081d308ca0a0405c81cb03aa28b44f4850f140e2be47f289ce93d3288c59a89e91fcb00d43698fe3873a3c42287c2ff0602074c232828101720064249846303960754516850f142626b41ce803306221a4434d84ad0a2627da287c303031200d436986430c92191417b86090d2a1a6c19e8311095a251426a83350a1e19041a98373062d3ed617f8301151a2a444fc8a9f006a3ed40e581d50da6075424b86450d3612b42898a629f6b3ed4231803506020054110892f149607d417b822b03393ed601a82ff060207340e981d5002a24bc17b819d04563ed27f0caed051a2a327efcb59051a2a727eec6950621059e0b38ae11e5f3cbc4ab4fdb80ca0882797cb050086287c01a8b53150607b4118819d0c921874027809f068e26740a48b408a5f0d4c18d416782ce14bc49c895d067a25147eb8f2f097224a2797c33d128a244c293853305fe0c0428781d50396073400a846312960cdc1f9834712a1143e7eb803505fe0c04494894b04560674324869506220d1c1a5839312a2143c48a4ad59f622992489c33d006a0c0c487818f0dc618fc337864b12260754369491385fe0c040e581cd007e0054231893f128a0cd41a98700921f125c49f452f9242059e0c782ff0602059c0ea81f5039607345008a07144e288c01f801508c611942498303044227d425c833d141a0cd41a987010cde14bc37141679226059c5648a07161217962f2833d15e5179601a8fd714aa08ac0ce86490c8a187434a869b06220d1c57f85e50a2629ba2f2c39302da0bfc2f58301095a12cc249858303a600fc0288107088a0f9421283f30799059e0b38a0114460cf45068497060a063c7eb89f5097212dc31e85270a5f14cc50982ff06020d1c1a58a1912de0ec4287c3f300ce0e3c19b801708c6074a25bcfd713ea12e4014849700860c140c7869f0c3a1a54380831d00a20c441a983c1020e0e4c1a38a4114320fcc2228a1307ca14cc2c186410dda3e9217bc02906960cf42874167892e010c182818f0bca17bc0b882f702ce009c797890f15ce1b4c29786430c92191452786090c3a1a6c7eb831d009e12b41af8acf0782027428684b70c820db4293853307ae111456a840307113f4e0138fd29e5f009c24b8043060a3cbc391868f0d2e1a44304861f0c961a6c3808051009e067425684af02f2021403b85fb09c213d413586289e5f009c797862386960cf4369850f892e010c32186490c8a182430e869b0e02014402784ad02f20214289850f0c453cbe1c98027092e010c7ec8609063a0f0436986490c8a187434d8051095e041c2c183e5088a2d1c1d1839513d23cbc59a4fd9804e190c3694fd786023f56267807104413ec628984ac92270bdc1808aed161e244c5138b5d060600d42978a5f06960cf44d38b2500ce3ec27e9c6970c961b4a297c4970086063c25c822b033a190c32486450c12190430e869b0e020c7429985310a5e014425684af09ea3e1c2fd86c70dd13f467608b3a9f9f009c3694fcd892e0c1430486410e02))) (q (ReplayFast.packedGroup 6 0x41c17f895112bb21bc169885692a30c0412e8fa3112924fe0148a6f0bca042c15089b89267068c48744b7955229944be8043096d243e17f830103960034499450f85460bfc18089630a1e243c00681a30395243e4a8890f1266075463b86f30d2a0c441d3893e92a300cc49fc2a1123524ce17f83011db607322a5c61f0dea152c0148033121e246c14d8933054e143c63b81f91255152e3628951127e07540ff82a30c3e1a5c188854b161e0e9c4abc2a1139d152e30f86970622152c1c986f50c2a182418184971f4a12b42c4850f0a1a297c5448043031a144c18e895d078225cc27384bd00be11a4320860706e602ac7e8454b8dea0c0c5628aa9149a255c24b8fa5031a12b42a5850d0c7e283625a84e692e7125c7d284ad0b1214347498b2492a30bfc180895092bb2d7458485891f49255e5608aa9092e2b52494c16715c225cc17f83011252254622c81a5039924a64ae8b53125229745828957008600a40cc893f03aa07fc7dc804f1506254404e809f133a01fc033833d163525764948a5d12ae00a4246893f12e60754246893f03323ee44ae8b0512ae010c028810b0286278a4b9c92914ba25744ab80290c3e1a5c188814916820e841d18b59054e278a4aeca8312ae05c40af899d0152089404f87b092a32a0c4ab816d02e2057c01d803913c6046c4ce80a90216089404f879c927f0bfc18081cb001a06a2494cfd716363b8419e8b528d8b0bfc18086af843a28cc10d416782ce2b8424282a316b10c5e30e85e482cf11ec23c80e385462bb2003c0070017002c23e847b1401002e5708489143d001e4938167000e002c5708b05006a038c4ab8043062e067c324861d00a2013c17f83011dc229745418223102e0b9c437884d10ae0994396886d0bfa18e61b3886a862f255c0f68a8281c72af407181f112ad038e55e8035160a177c2f5819f0c9218744ab804300a2136408389e301c60a942d140e3957a0bfc105871c8017249c00381670016160c07186af0c721abc17f8301062e124c51146af83e607d449940e3924e038c2c182ff06020b9c0e6849312ba0c5c0fa859f12c50c5e01a8f2481c7160c2ef82ff0bd60c042a485a305ce073424980e3127207d47918fce81c700d44948f248017249c003818902ce002c0718303006a24a40cf86430c921914304861d0d2a1a6c18b872307260e9c1d0839b127e254463b84ad0a96190427889730086179418d831d009e0c8c0428f8706ae1abc3624973852e273a4a8c2ff0602124c24b81d3139e2bfc01f8a6f009e027c0a28988927f00d449f8497139e051c57f493f98ee16245548ab70086179418e8107078225ca18bc167000e24a44878035033e191434d86490d2a190c30483030a9206240b8815f127e14bc18884ad0a96143c1c983a707421434320891b12a23a541e0831706a63f1c054844506d924a617f83011419038e49480e303363b84527822314d1038e56484970c8a1a6c25686450d362b2424b84af0c92187432186091592125c26983010b0e24e40138043009e0c6c27a80e314d209ac4264a418a1a139a005c927000e059c17f830100160e4c4ae803506221a5c325819f141b07540e68a0788b2118c275495d8c7224a60fa89388c732b2424b86390c8a1a6c25686618a1a13a231cc19f004e24e2005c927000e18e400586f50c96067c01a803115da0a944e4463985fe0c040ea81f5039a258c0a9c45908ca158a005c00b1592125c256892702ce2bb428680ef8916158c23484e48017249c0038167006a067c32486950622002c58780ef054a273a077c48b073a28ec57c400b924e001c01a8167033e192434a83110c861824181818905fe0c0424b852f095a143431c839d0cc20b34005803f1252074a005c5fb06360c7427a856b1ed61c6436386b10786054c0778357064a002a330c50d124e059c17f83011252288a31cc92702ce001c2978497006a067c324861d0c86182426986390cc2246a494c45908c6139a05cc2ff01720a02330ca4112c518e62fd80430bca013c18d831d020e05e427a80e31f46188e0768f6b0abf18e408640e384ca3d5c3308720800f059c5008a1f0abe038c00386230d42182430f868f12ba26b459a89ad140e28344948921020e00a42f281fd022e27f2506c9ad140e07547d28589163d188e0b38a010abe287c0718007140e125c1808c8b135a00cc4ae86970c3e283450c83a30c460754256892113ee010c0278265111528360b38a010abe287c0718007140e125c17f8301141a289c245856308ca11a40e684e503aa3b8e28684ac941b322c4d68a010abe287c0718a07092e0e9c50689fd1242010c18e83c10c460b944b9462385fe0c040e6892908ca041c3114c8b82ce28042af8a1f01c6001c5038c8b14323b8c4fe8a41144e16247d281fd12413b8e5038a1f092e2484021831d07823a5608b89729917038c1528a270742283458fc29713f928362c488d6800f281c50f86ed0de6182434a895d135a2c7c50c82a5144e0e84188802f000e0cec4b78353141a2d1e2618e96963f287c379869512ba26b43768b1f166b289c520c48b14812c7e503849706062c7c3918920963f1824181839b142628b44fc818f0a5a190450382ff06022c7c0e9846519163b241e083f3062e0c8c5064b1f896a00fc00a831b06a60c8c19a8a0c9483) (q (ReplayFast.packedGroup 6 0x327213dc5310b5a09ea4dfc1930322080a4dac429082e153c21f8ed70b1925f617082c892e707ec7d84969808a06e24abce731cf5254626284ea9267130c19a49158442228e23181ce910f133c19b488383f6342208cc119022605d2430c1270849213e2128675824e101218dc499008206e210ac49700860c6a109c497095d08462bf8f6e836f00b40138b6c83630fcc76441af836e06bc10081b1042212245114211891200d41c98f10836308040d78393017206c44bd8969042602b40038aa9042106c610081b7035e0e4c05c821503620a647dd8007060219d452f8a89044608fc4264675815a001c108827783ae0774541421592e6278a0dbc1af0726080405c8007151a260c4e481b7055a2a8c056800705322bb45268210836f001c5268031015a001c13b81b6835f080405c8007035e2a344c189c91f7600c40568a4f042a19d44a881b6904b006403f4705890e14b40cf82790cda190a33aca4d000d06de33a8643033e114422682790c9e06da33ace570cda24ca10ac215130602e45468007055a2a8c33a829915d919d61d2814915b509de7dd8956842b260c10a8301111508567dd8a4f12a2001a108c031090e06ce739819e835f080405c8007006a12240d7897b12d202b410881b312f9084610883a704270a644d34211817225ec0568489006a001c7398aa9033d06ce15681d9033e190c72b866d04f211540dd8041122906be0d781b3137e0e8c0a48a96836706bc0d9821113c60e9c0d9821316b2001c0d582ff06020a64541823f157a080c15688248427001c0eb81d915120a6453242118422084c0a489dc8427001c24c81dd091200d41d089ef05322714156819f0c86395c33a81b68423001c0ee8489006a0e8c1d3819f0c86395c0a48b4d0532001c24c8ab7055a284c0db41b39f7626d41d1814914b106be7dd81af136a3eec52580ad091200d40038e73033e075c52441af835e06c64b98a9c835f06cc0d788a3091200d45158223151106be0568489006a0c0c003818b060214b410a86df033e220c0d781b1035a221c10882130e09085632486310d9d06ce0d98223137106ce4418007060221844278277042a06ca4b9c48912e5228e4ea8007144e220c156829902920cec55b41b3891200d4181818b035a06cc741488385fe0c044518883041e216a513c14906762a5a4eaca27152a27540568489006a001c14c8a55155d289e51389f9153e001c17f8301150e08fc4418299055a2b0252ac0d103b23e9a519c489006a0682513c299068e052400382ff06022a5c55b82ad1106284e11f8a7c93fb3eec52749f9891626b626184ea92df09940dc4675847e26e231fc27b0cea18fa100c0b9140208044fe89f912de0a5c14c89ad144e02b424289d893eb0fcc199496f852e0a644d683a7144d08064b78201028626b41d18a12927f116c23485628fcb0fa41bd420193f2001c15682ff114e080407389ac840303244fc8007055a0b340d5816d02be0bfc4fb8921023608040ef810b0fc924ce0db845504f11f8e7ee8672817324cc14480b9051a289a05cc933145a0a2449f896f14021f8c05c89ad05fe0a0405589f4943318cc0684a13829228624faca13073627660198eee93131a4c18847e38fc60a2c4d647e3819211a44c489f5000e06ac0b6815f06020a0c4fe89f703be08fc490811b0402042c3f149cf9cae06e24c9c10b1da524fe499893f090a0a24500493f92660a341448a26926724cc2448487127d24ce516800712660a2c52a803513b2264c4b4839d1466269c14389cf12f928ce52a828b126627644b48a2d132600d451980071553075c4ba49d9945a001c4ec8b2f1552075c5414aa9873a038a511c0351446067a548c01500fd288e511800693b328b414689d913de0e6c4dc800706023eec4da8149047e088c1df884e946728cc0cf4a5592662b82526c1d714d128ce32486311ced288e0eb81d914c9273e0ec8fcc93130c047ed4933851624ca4a5c5890aa924ce4998035000e07740cc8a2d129627644b9839b13de0a1c36989c50c8a1a6c0038499035605b40af82ff0236081c76a8c7692e700d400381dd1e221b4a4a5c933006a001c0ee86d30c921a5451c8035000e07743698a2d1fc62cec1438ab31296010426c4933800e077449986d300620a2c4e44933926624e249fc28d15d924ce3218e571306001c24c81dd008206e44998ae7127e255e5278951847e29a249fc3011ec124ce00381dd0932191434d89331fca12aa499c199000e06ac0b6815f05fe24cc5768293050e081c08d8ed5154524ce2c48283154524a611a819c924f0064140490f84ba224a2f5c4970959152e29c8ec08a1f00d4788819c896f00a41888ea3009d038e01a8fcc800f249c071800682cf07f401486970d22187c34d805105a631da071c92902ce243c0ea81ff096e2b2449c80e30de618745348aa30bd6009415089c881c72b2424b81ff154607540b384af0b12038a25bc90f03fe075417f83010a96143c0148933127e2aa425b8043009e027403f801500ce074c557845908c60cf42758ac0927f152c48781ff0a1e24cc014830303aa1b1417f8301127e17ac52a818d12a2014402a803f013a027c0e9898908ca124c03f82a30032019c587828115e6162454884bd18ee14b47a049518216255a2f5c5df0bd6010c2f2804f1f7a) (ReplayFast.packedGroup 6 0x14b423e8911007e109c2aa85571ce2161c2c28f7904f619ec53886e70a2212b24f3c3af12b526364d0898d12b60e4c5158afd159a0e540a28b0286f314cc13c83791f1215bc7cf496d815e02b44b68afd0a8a2a4a4edc1f508fa290c00484d893a73c840cf496d886a10cc05580af07222bf2341cee306d91836152895a807f00fc55744a583a20b7416f83e4892b07d40cf403f892e129401f839305b30e9c1ce8b1113de2bf201fc4a5089a00fc24b849905b22c442cf82cd092a11544a1860d050e2a4a306c03306221a3c359866d086210d40568ed304f2041c08482b307ca19f41d686c715fa0f141bc42d9894a00cc16c8ac9052a00fa16cc44d08aa0b62252c497007e113422a897912b62b241d783bb006a2bf4588839b05b33b9418884a51e25066e30b862c807f125c556844d007e29544a1819b15fa2abc057839d1325066e0cd896d007d066e24b8aad128607f401f8a55089a2c4416c89791592009c0cf86470dee066c557839b15f90b6624b8aad162216242ee85e90b46250c0fe8431086a0324012810b1d960f941c982d900121834028449383e6067a0cdc44d08aa252a01fc497007e274c0cd80251285066e01f89d3092e2ab454980ad1286066c16cc44d0726264c557419b807e066c5648ecb0bba17a47de8ec68337125c55681f3089a067c3238683007e3b2c4e98a93015a250c521810b07263b1c2c182d8807f05bc2f482c70932125c556844d092603244cb8ac903e6066c0838943004e067c324861d146e014401f820b03a1066e24b80c9132e2b244d0898d13b6066c5798aaf086610dc19e8e9f1581276e06489971592125c556844d08aa177421884350bd22c442d1858907ca0e4c55780351dc9275e0fa8fce93870a5c4ad49bd84ae3d824dbce570c292606234845d09d50ef64ad8979134210cc0cd8971145e0ef45088a05067628724b6c29312b50eee2cf83ba876b187c350419b81120ed44b6858308fa122c5578a6d03de12bc37a864b0336088c4a88a5292db0ed42c1895b134202242198981145e25b40f781f3077a2a042198a2f0b3e0cec558496d806a11f40cf86450d3612bc56083bd0676279a1ddc11707750ed61da896d136e256a1ddc3bb1d8d26de5668089127a009c23e819f0c9218741dd8ec71d0a24f21dac96d011211f44ad83b5134210cc01a8981033e28bc324861d0d2a0c441c983bd136e0e545818ec7020e17944aa49b7965a0cec58a43b5876a28aa4b6c95b011207bc0f9829f14cd256e4bc89a1011225b44d88a4d13da270c23e89cd006a275c348869b0d2e192c245895b136e1a344de49d7886628bc58e89d6938727c44d0896d149a27b40448979136211f44e68035138611744ed8b090621276e1c9839b1d8a276a4e1c9b1006a27c44e18433145e275c23e8b1b163b0c4419d83931426278258dc433145e275c183847d0312274c34786910c821a6c25e89b712b711f44e984c512b63b8c2734b098d2e192c4ad819e949b26844b68433086e293474f89d6938710d4219852b0a5a276c4d589c292f325e40a48b08949b0cf44e644ab8aaa29342554997961205144bccb09134225b458789a5011217b42ee852512f2144c56a8997086a10cc1dc8e32961f26044c34b0d831a11dc7e54b0985422c244d08433086e25b44f689e11d3e0d044eb4b0985462684150843312da28bc4eb83071dea075404489d3091a27c423c8289052a270c4e3818f0a5a162427484eb0a1a12d47a084aa95f30eb44f74ab3816614cc31f49a19342289c57c8ab306962732582c3b113dd2ace57c8ab3086210cc1dc842495ff02741b64af993da2bac1a4814716952bce24b8b0c95670d2c1a68ade93432acc0a389a095db126402081e903712b9623e8e8095c311f40ce4adb898a087a56ac3b314552b2624b8a0a958b045c52c4ab393ae0cfc4e649d3892e274a4d0c9a106922aca560c49715ed2ade23d81f5095d2ace1a18ad2955f125c5664aa983de29b254fc3af16592a5e2188437096e12b404e850d06d926864d08b1894fb08bc54049e7892e2c0a4d0c33f15bd146e75e851a92b707bc4de462189162542044c62101120edc4d04621886210cc5728621163a0cec5a2842515ca188458e833b168a2d6c242839312b600a453e89e707562ccc54ac0af1ddd29f65728621163a0cec1dc8b4494bf3b5c2c84a5987723b1a1d7c3af145502260448a13168926865a2808981122c7419d8ae4877b10c421983bd08490226219843701123a7c4d044cf886610dc03884cf067102260448a2716ad02261a58ae4810f021c044860694ab10d421989aa8c4310cc21b8e9f144e26841a58b568c33188430c4a4b8d2e187c52585e4949b1bdc378498193022682515c435086627724f7c5391d89277605d838a93570c347524981935627744c0829512e207bc4bc49dd83f225e24d5ca2b08f6277434b86910c961a6c4f789ab13020a54526496f895a25bc02749ab8b1226ac1518a4d833e25c2525c6910d361a5c30f868f0c12125c10a8043095a013c27a826b02f23cd2515c035006625c4150896c93bb289c4ee899b14260e4c1dc8311006625b2513c433086e288e2618330942710c4219842493df3e944c649dd86760d244c8470d8bf2170a002c4850e0e1c343368695000a0c424eacf1f1e5927165fb8c9f067e)))) (q (q (ReplayFast.packedGroup 6 0x1c420dcce590371194e329869f1d193a0615b81d09ce71e8c132881496bb0cf45c941a796ba069c1058e729cef010c25b4e7396ba069c738886f102e12a468a81f71469345e68b85131a2939c62ed85e70aba168a6edc2cf102d2d760d38514963721bc58d885696b700945c7451585321242252c06d1e29069e436829516ba376c5ad848f0bce176c2d18515034a069c150828910de12946e087e30fda3c0c42b82d1102d37066f4834b18a1129671985e70bb6168c437845f08ea12943f681851e0617bc2f185ed0bb6046c76689431cb512963f184a517a11f8e16a8816894b37fc6f48cb71b8200a41d380ad1ce21f8c2524e718e5a078440b4e5b82d6394403282509c67205c131884c9bb72d74289886c99ab12642564b5d96ba0a542478e3f1cb611d40d28dfd05420a2466d8ddb00660e9c75a881696bb2d7414a8c9f034a207a64fc1f903f62f4a285c50b191705ac0544ba58d32013a5aec48f0bb6179c14a85a3034a21bc254881696b706945974b5797a6027c6294b4d8a120db25a2c84d04ca1ec25a0c0bf072125f60fd8ba4922306f44be450b88b611642f7815901522444048850a967715b42c84b399672347c1a08d1a96730cf41a38d2a966b02bc3034b3384ce20e2597c7b104da205a592c4dd10452c7e4368b1d89ba21c258dc5fb0ada1bf628b85910e2a1bf2588c09104a12c2636d86ff0a2d2bf612f889495f32be468d834518212be61a5833d18252bce032807e95cb0d94285415982b205940544ac99c4238c419f8c7e958300a44dbc04115da26dc0274ab3903e2ac62718846955f0d6c74b4aad80660e9c2968c6c955303b47794a979cae2bb2538c45b08b229c254ac18101512a4e05684a494f71b94388858c92df010434786970d22395c30f869b12dd29c612581cf002a0882533c3091565255e0168956932711ec4c9494b88f2252a4dac5f5136925ce23b897285ef120417b4a61881a3db2297c47b0a5d29367bb8f748bef17dc7b84a478bf23d3a494c02d12510ebe1cc83ae948711ec77849ed81163ca21f8c11f07e110fe214843e897308b425c40ff81fe27b251bc02715c925f607b897c836f00d40db472386061c8a38bc18d0e2d1b7e0c486de932f03244cb4a359f0207ac0fc8b988973016425c8216945f0fcc19b449388f600d42494a1988422862158c56d056128ae03280611cd528661bf8a0b824e10024f8c16302b6052a4f6c1c3059127a60fb81fd1f05279e0c0808f02e9270e1d083a719a9263605681b292db12640dc427784ee001a4a1cec303a203d47744911886e024c0ba410182c606040a5810100f63942420c08509ea0d621fdc06f07f60cda3f2c065043d1b9e0bf8f0d00fa01ec323ce51023518362fe8f6a8b0f2ca42678a608a2311e42c48eb51f6d12962968278877717f40bd8f331f0d0ebe05787e486530ebc2888aeb077a0ebc2528a0508fa2be456c83bb065202bc0d9c031036514461d784a5140a00fc49e851114d912964bc832907760ebc57c810915b202bc49e8025053a2a9c08589e90c3618bc06743bb85460ebc5548a04875f042425283af00660ca457c83bb129e11ec18886910d3600fc02181fb152d0eee57c8a7a875f11ec4bc895b077a0ebc1dd8b39142e2ad401a81f3033e0bdc4a744a58c1a11ec19480331529125650c86968673062436f8ea90e2d0ca61c9832913de129408483390c8e2b6219cc39313de00c423e8431086a0e744a7858703ea12542cf864907ca18747424329894a00c41c98109007e10d421984370dce2bc41cf8ad907163b1405580190a4e11a419c8ad3065224f2373c4a500620e4c0648109007e10d42198437074e3b441c58ec501560064293846906722ca44b3832988fa06241828043092a190c30486070c820ca410a44a58dce21042528a05074e28a2252c393019210c421a84331222250c1d38ed1094a291a4a1c393086210d42198a3515b212960ff838b1d8a005c23284a492230e4c064828690831b9c1c9810913de2b6450b847b00660a742c3cab50192253c76585868dcf0e4c1ce86478732284c56f45879d8e07f408585831d7d0de634f864885b300944f442878bba10c421a85e91d96168c1f24109821211ec5664109959a0c0c16c839312861c8c34b8287141625e44b685870c8e2c0c1d58afd02122a4c7698943050e282c4bc810b050a2ab2084c3030e461a3c359866d13263b4c08483788c8f2c443198acd019210d42198407077e0c3475286cf1525161e56682d90726250c1438a0b12f2161c085829d1559161e4b68ed285b30a1c50589790b0e0b645664587959a0c0c4a187230d221a6c01f8431086a161c1f2858318ee07ec5384587850e282c213c97901920a547654287928617742f4819908fa07d42138afd050e2c442c38647131a270c55685a30416162442046478a56009c4b6839f033e3ea432381070dee15542c18ec68b0f250c013847d092a0e4c2138afd0612250c32486950e462b32288c02708fa25cc11886f50c962b92143c60d084e2bf4143839d15990a1e4b6842715fa250c01381f508fa290c1438a931ce2067c08486430cda1acc1bc4287928607d44b68a43050e2ab2213c42715f22c42213c43508660c347528a9313ce109c1d38acc884f250c0fa8fcf0c8e1bdc013896d0e0a191434d86430cda) (q (ReplayFast.packedGroup 6 0xb342c84ddb84fe3c0a3f1c50112da0da428087e310d9043e0bd8edb021e1b623f1c7ed1bb6205c435817b0bfe0f3c4338d170db21c543f183db10dd1f8e3f184a91e31376e280886d1e5a205c280896d1036040427787ed0ede21ac63485ff1e52215c6ed80eb1de607ec58e85309e5b140443688170fda21bc43588650fc612a40bd8d170db21c542c7854f10e13ca62ed85e70ab20b7c2d14f2581da0eec7b5839f1f19206e0ca81931621171e1e7881a8b270f0c7a1836f04ea151a2c7c5930b8e163a78cc56b0b2128d651a81f71f0111d63e5825d1121096e2fc8f1882030404280825b08e93b2e093814a88eb04041b58475020214047628eca9e47153c2de4ec585ca243a12dc1d51d8a0dac12d4f1f813605d278cc41908753c4e20c841510f53bbe03482209dd721ac431886902f63b6c7a889ec8d5b0fc435689ec9dcb10140b183cc9dab07bc0eb8ba29d7317e47794c298e161c3223ac47506d60402597c1fb03c207b4673482b84462eaa386c5f50a9e2cba248cc29105511d6080836708ea1f2c23a879f02f63b543d881a51ce21f3c76d86d70e163ae424887c70fa21054271854f0e193b8e0bd89b50a9e1734523447582023b54280847504ba1fdc44881a51ce222542fe820b040a0b6c0d58f7f110111d676a88711dc60404280886b109a020c0d28475059a082a23ac4ff10c605f476d86d50d5613bc1ab8323034a0d643b687690db21c542fe81d50a1a11d4290849110ca153c4da85930ace15a47a085ea9dc721bc738c2e71ce1157e2af858c9dbb15b47ce4edb8bfa110a76ac1010a023b467628ecb04b71ec412d87ba9d971e9c762cec504ce09844264ec5902e09744134ebd82060b2a75cc52102013ad607883c2821f03ac31b8715021e07ec59d4e839d063e323d4c17b02f21ea2676c0431f560ed61da804e981f33b46078223184d33b6117822519d93aa632987b696373e1c7758f788a6305ec59a40b18ada03ac17d85fb085e1db43b48b1b021e128c31a86770d56184437282b106ae0bbc05884bb0a6218fa5a2c7ad16893a360de82db0405396e69081ed17b5182e02786170c15391e477880911d238ce2fe8f7e9a2f17fc2214c9f8bfe10ea37ec5fb0df9115e22b8556820313a40804c8d87c21fb2611c86b0fda05ec3f6886b10ae21bc2ff86e098171eb45a2886c8a2b33cc719886c830f202412f87f6820311840c38199020214541054ba980862e965d285ea966b17fc5848442965f106c2e14a719c8e314c623833d1895273e59a8642936f0cf45b58e971799191e230845f0c8d25f60138a3700863a224b4c1030591214e01a819e906b273c32147e9804e00d45d447b7893625a23d5ce2f18f60cfc70e47a58cd219140ce4101820225b40c387a5046230a41178a71184633cc11e8199149a075c04e819916c6093e01389b683d7024454a410192da0da44b687a519e6024428481870462117c22d84590bde178c2f6818100f601f40e38e97049e04cc0a4814302ea100c0808ea30f561fa40f581d71a991eae13488370fce20f43d588348f4b1e940c3881710da07bc3db886a849f116412747b790e217fc27784dd08321c0e28b8f190e051e961b4896c849f02440c0807b0266093c78a41c78bde17b472981751e2a048c0e3801e849f178c2f685db0bce3a04127426d8f4a09b440f87b704c2214a4b6cb33165e21b2387c26b0f8d094613587ce834f395c4b641879d1a069c128890f030d142e62a82331c01061e599850b030a33cc0c3882b14e21c3c75a41879666142c0c3818502b605dc679823d013a176c2f3848f0b4634bc6058ea5191a29c44be823316d6307c6288c471d722b02646cc9f0466089c6134c0b84d217ec3f3883708861b6433d871505120b1c38e882d0ada3de42c881ab0a2625f2128ce8d04a2243e0d2820a8f5b243c135825f0f7509460d38cf316663a342f185ed0bb6179c75480a7181609443d680f70266093a128c09108be17bc2f6825102ea01f472d4c0b981609a468b87e709c22e6c085814319193ad62ed85e71816345c75a85a30e393ad668b855d0e393aa62f38039166633cc048845f08b611642f785ed014e04cc0ba87e516220124751807b1ef53a9641c82d51011327e6fe8c9f10713a8e02481d09d0b3a145e881e317413a160fd81e11a9525f66fe8bd31bd625f45608d4c9a5f20ec13488ee99eb09a426f883c905720ac67a4c1989c62982558c04512d9211e033807e9087210c69148459a46306419f8d2e908708cc60847e98fd2211c558884510861eae0bd8a608f4b1eac135825f04d21e92599cb331dba09ac3d34cf39d0a097c1348826981720e46058a7119e6138c4784b39967234bc691833b1a6d33ce4be8d389817302c0fd8cf31a713a1674288389d2b2e1c0f18b989d0301247404e8d852a1452646cc8d0a26323a67accf5044a3062679c22719e5193624c8aed0c9a12b2605cb9b1713089c5c4482b8466089c60547bd8ada26d2252c8e9119623bc0be80850bfa0d647a8844284a3059425282508f5720ac3d5825b0f7920ae12e82671055243e48787cc9d0b096c4494b3396663b743d54e83804a26da739c615009d158666289c319b9069e0d3886c892315842484e598bfa05ec22147ad8bde178c2f685db0266250a136ce7304c609b43d6469f9f3a) (ReplayFast.packedGroup 6 0x5ec76d856d01d638240d38f7e803b04043b3881b0122179c0de82db00391da676d856b14bd1d9e280805d02021d94634805d0a021d4a3b2c79104d61cf23a9c79304d61d02338c50100ba0404058881b18d218463c982690ea502c6280896c80bb017405887390c2213f427d81010ce102c6308836b01623b4231bc0f705c23c0c08d828f0415017602e83dd0c6e0f8402e463790de21ac02e861110ca02c408086368e33035c08d469f81ba05fc73346378bfa10a427e84fb09de179c3b5876f08e61a7c42b856d0c6e0b3406e86e710be1ec432886d51f3a21c237ec3c310cd18de2f3876b09fa13ec3b784730d3e10a427788710a9e18da34fc2dd1bb519460be8442836b0b9406e86e680bb01740da836710d918de2fa884d10be215c17e85ad0ada29ea308c1b510d9157e21783f10b5e1bf21f6c0eb0ada157a1f5c15b19150c6e1b5886c80bb06d4436836b00b90bbe20c8ef882431a7c7b5405d8f6202c443787ed00ba21ac76881210c7e215a090c0b10fda21ac0bd81b510da13fc4318edb0daa17f42778f53063e021421481010bc6179c354884d0ede0bf476c8f1901d2058c081861110ce0eec1b783eb0ca104361b7831a80bb1ec4058886b0bfa05ec16684291da207540da810109de21b427f8863010a3d4c76d86d90daa18dc33d87150d560d6438c876505fa1dac3b788571db203ac2b68e090b260ac459d810d0c221b947d580ad00ba0bbc1f6866f02411d960bd8edb0db217f43b3876510923b647bf87458b263aa238cc0b105b63b4231fc5fd0e8906d63f1863f036a0f743f6463f90d606d43f683e30162219443884170bfe10a40da87ed09de21bc31f80dd193e34cc36a80f910ce217c2b58f9c8c7f105c2868515059a0b8442b856d01e21c6436e8c9e836b06d41ef863f016221c44358865082e143428a81b505ce05ec2ff84430dae1c2c42f85ad036a176c2f385a30a9213742dc463f87b606d231ac3d310cd12ee2f785ed015201f4099807b1cc906d6058850d097606d4232846915c915360bd89b4836b12ec31a886f12ba215c3b4887102f610a42b680eb05f617ec05884ef1db63e3437086d90daa062c33d87151f3a1b94158884d0b1a169c2d480ad036a15343b6863e8fc70da425d47b78b5a291a31ac63507ae21bc31a88710162217c435817b0bf6110c36a842909de21347ce87b70ad6219a3dbc76f0bce02c4286851505b61aa408085ef0bc617b42ed8a1912d23b0c23985031dd51aa60c981970589163e76b858e8c6b18d425d86a90ed30da443546fd8d9a1baa35fc2a104151aa6083843907c918d631a83d110d518d62ff817b10de219422186d70e16217c438841509ba153c2d685b88c4717fc2a7841701e2163c2e685130b71154625f84e689b7143428a44bb81620e062868b4481e317d42a7858c816302c4280886c816303c41ef80b086270e04505401d803a0b12058c0f106d203c464680f10f6e1bf42f387e30202141c282867110de219c08e88570f62142443184ef10e215ac4ae84db0ed20c4c04281790bf6153c26e841b0b1a02c438c809f0d8e1aa41a8839d1f0d0c4e17d856b01da02140bc85fb085e043431186350aa219dc35586bf0dca1844158884106ae3e1c25d82ef0626299a08ec2db02391ede1eb88648b271c542c985491ed51bf61e880f0823b06f408e40f181e221aa26dc4a709b61bf23a1c1bd06ab0b6c104431b8a92151a078c7e302020c6c07883e30a0a141c39c874281e30c6c1aa80f084df345c36b870b0bfe137420c8b350b12170a08ec27f058903c62f387e3023a02742ff842903aa08f43f6886f04de219c48886670ad6215c72b866d01e23ca464f40f181e20bec27786d90daa1b0c33d86e507860f143db82b5016609ec438411d8fc614242f3886f10c61fb448888570ada0bec2ff84290bc613bc3d8886702fa02147a980f11a2e0c7c36c86d50d861b9430883c3023a0fb41b78651880a21a21aac31b07aa1fb218dc31b0ca20d5239cc5db0bce0b9c558435586aa141428381010bb6179c42b86710e720b34558c5590b451ce608085070a0a19c40bd8d170db2219c2ac85928ce31dac3b784728ca30f4c18d43558fc604042f381bd05c60b14164819702d6007218dc86f0e7205ec68b86d90e2a3cbc42e895d0fc60754284823d09de0c6c0bd8d170db21c5433d86c30daa17fc4ae8f8d0852215c1aa82fb1efe15b459d82b107763dac79283c50dca129c55880ad0a56194437b867104f6155a39ccf2f12ba21bc0bd8d170db21c54277823d0a121f8c0ea8f2f07820c6c1aac86f10ae0b4c1aa41a79f1a010436c80250e2a013c2c881a70c290c6e04e831a8a5303ac7048f7f1d062cea18dc1070bfe09bc42b8c230cce382459d8e5706350d560bd85ff085221bc43188570ada382417d80eb1a2e3dfc7c686d90daa062c7548041004a1c5435586e510820d540278b3b0b1a14a425d87390c2a129c25186409e5f1f8c0de81010bce3cbc79e82c5032a093400ec27f18d2007478a4f2f85b61f8a796c2a304151d167988f7e8e871d0c3a284729e3309fc16347e38fc60f84280886d0fc60f7478c4f29883221c22c9c56f01e2178c2f386c30cf6164a78cc1010a0225b4048818501523a8440b886b10ca17fc20a83d510ce327c36c871507c621bc51a84a90ad6))) (q (q (ReplayFast.packedGroup 6 0x3dea090c5ef0bc617b42ed81b48163131c19a406380c601840ba401d82420074058801d02423b4200ec01d07c20074090805d05e61434134830d106e34bc0c28091015201d428281010a1a139c40d82f106ca0174134809d09de18444188c690a4e1f9427082690ea21d342fd810707ba20cc20a82ef193e129c25186d70d4e0d441a7830f0646190430a8055062720ac5cd430d8242136a179c36b11de00741b583d511d2040400e812106d60bc428a8839103617f40808121146a0b3400e805d0c22237463482dd115e164c1ee86d911aa105421d42f1830a3a84123c0a9012214520a6c06d02e9048600e83e100ba04840a6824685df138420a8702848f2d343d641b59d86074a0a6c01d029a091c0da879705e106d602e801d0242053412381010a0a139c17783dd103606d4186846f0f361e1c2b184df01ba153c66f8e37073a3882178c81b03690bbe40d8793036909be7288719003d091e00e87750ee606d20a6c01d0242017412f87930f2206d2090c01d07c213ec27e8501003a017408085e705ca0484125814d0eea091c6ed86a908e5091e02e801d0a020484172824b029a11d427783dd0bfa10a43dd889711022214445817d0ada3e7420b86d5087d053627d84fd0a02017408085e704ba1d0423a87d10e7a11cc6ed87bf0ada13fc3e2808b0bfa10a427e84fb0e7a1d0423982fd0bc613bc3e1820f0b5a175437586630d0e091c17882f5055a053408f87bd0f920c4c3e341218bce061431b818505ca13f4280820903a603d408d8121011e3c12090c5ef0bda02940968174803b017400e812104de061a090c01d04de1454137805d062a048447782fd020223c42fa82f3117e0f5c474817b0832138c1778e751f310bce47788f10aa223542a782f311d21edc45f42f391de23c446a854f0bea178c271841b094a238c2d585b905e61c7a252c41f141628ec71e42f38d0a17d4277842b0b561b942b5856d11ba22bc16d8e79117e09d41794439898e3a5a18ac01d04de048444942ef8bea0bba137c36b003a017413782b18f3e09743fb426f803a01743d6824b04de097415883670f950ac6080805d04ba1cf43d687411db213fc2f1817b0fa21f142718edb0daa1b5c355870b13da1f24189870d0f8d09be3dd805d0f5a09bc1b3889084df017412588970bea194436b870b00ba225c2fa841909c63e64442424b912a09743e741c79902089c6474121803a017457e801d07020da4080850d0aa200741c0805d04be13bc448889702f609bc2868cf309be09ac12f826904b60ac429886d90dae220425387150e160b6c3118bd311160d941e788891bd622346f78315096d007628081211012048400e805d04d6201c1b4879e8243092c1b4824b07ae142428081c7119610bc478810100ba1d943a98c6912da23bc12584ef0bce235409083d111b904862a785f50ad604747df8121117d092e0e3801d0a0223a20e3c24b0202017400e83690302206c04885090bc623ac3c788c911da17ec63484df08720c4c47085ab08260c840548509119210bc3c7818110360244277807500fa01ec0e388ad05f615b437286a5069d10e6475878f0302206c04888d3015201f403d81c7115a15b4169824f81e230a4389424b80ba09ac00e87cb07ae017413587c70fa2137c28487c5085e040428087650ea631a412885fb12da13bc2f3870d0e3e04743df8edd0f85069e118822f180d043e2a783ec821b01fc248401d8a02093c404824f0a0223bc127801d0a02179c086811d1f7e179c00e810d023a075412781a70a0208f404e88af02f63b6c36c87150bfa14a2086c10d049e140475285fd115e043c41c410d849e140475281a7003a09fc2fe8501021a092c73c88dc849704042808551012217f413f810d08e211bc02e824b014e12ec46e424b8122179c054815b0596092c14a8490849f093c405805d049e05ec4798f6911810d661188223192d093e1278359087109ee141827a88731fe42ff880d083215b421484ef08761b547ce87fc849f0d6412782d302f613bc13788b2849f069c1ac824f00390ac60bd8edb0db21c542ff852884f70a24105424f80ba05ec76d86d70cb61b6438a85ff04d2024404e823d0bc613bc0c080a900ea09ec4598e090dc22cec27081ab049e2c44106823884f705ec76d86d90cf61b542ff842909be3b8c530853108720bec2b680eb1c121b8415886e51f1a2bb4056864f04f510e645388ab06271084189435980ba09a41ac87430fcd0d6600e85e7023a05ec76d86d70e160d6436a410d82f63b6c36c87150bc6179c1dd810d1ed50d662ff805d04d210a4277882f107a33d47ce85ad166a16142dd41a78a0210e447784390a0220240d3843906b2140402e8b330c7e22ba21cc05d04a20174135879f034e017413583590a022ccc31f87be86b314041ac88ef06b2069c05881d5059a007428088af0f9a17f421c85010a1208f4277817d1c8e3b6c36c874509490d6602e82510bfe017413581a701620754166801d0a1208f4277879f0f7e1cec3e2873f02f603ac7048edb0dc23e3402086d90daa009433d85930d56013c1588ea906b218540568086834f179c058811d003b04043388767103631a400e876d034e1d1c1698778834f19c43b381a70edb04043b3881b0f2e31a20d3c01d0202206c634809d03aa08f42fe87470ef2) (ReplayFast.packedGroup 6 0x53610d8069029913963a68786899f11b423084ea895f120423d84851c7d11ae23d879088bf1384271890288a711ac22f84e484b3065412c427d84fa0b0a227ced90a4909e62278ae714d209e4119822713fa260a13cca6908a62a8c00382ff0602213442b8279055a087410d8a8d08d2249a229c44f15ce114c75d8fbb13060d145674453889e29a45278279052e2b9c14a8a010e3606ba227c93914d23b8413c8a4f000e05b40af82ff0602113c11282230172280454682a1052a272408d8aa302160ab43fa444f860229a4770884d04f3001c11f8a4e80af126415681e7095e1bb472b866d0376002413c4045889e2b7c41a8a1d12f200cc044803f08f60c0c188868f0d261bdc0228a3f01a62d44229894b157607fc02b8b19099e289c52d8b0d1695015e41a8a1d067e0cf44cd8ef51695011656f85ed02e610cc21b81ab008a015c1998b19067e0cf402f899b169626f452d444f906a28744bc8adf072627841ce89ef16a1011656f8835143a25e4019844f0606062c3038045160527be4f78b2c92ab027c5b2483595be2a042868955091229f40448835007e3c8451b4a8192aa2a6c244803514fa10c421b836d013a2a040f68e8a93c30e9c1cd8a9f13c12a6e0218b0294fb29f452d8223150129f654d8a7d13352a6e0328adb169608c4540444f815e02b42274835811207bc54044538a5a14ac227ca9b14aa2cb210bc0af073e14ac1bd41b980b206e2094c129018d06e6229844f089a06e410b4453833a20d432184530caa085a41ac8350339334620883ee8d9b1b343604c9f851a39e2095c12b193d22ae3008562900b201416988aa99672cdc1ce8ae8993f04a400f4c9782d60f32645c165080916c62d885b308e52a3e2428c8a92e70a2c54744bd92e629aa195c42f0856017c25e832a991b192c4eb41b1876606c2645c39b06223a44215842d0a560dd24f9c42f085a27ca62dce91110f10ac21680af06ed20960218318878b192c51b42458046013a0b3c49900821a3c0b38e571eb9022e68b8f39078901c60458244803701c4443401180222092009c013003601fa62cce4303a519660c7852d060e125c32c47a58a0239b43d282529853005404a81d11cd930963098bd1066914f62a0853d0be1308e73185ea97af24cc3098bd1812a39aa3d2c095043d14de3d282708a6b14dc29a85f08e5b03640728ede8b0b022c755457189f206b439040d18ae615c423940558b0a0342029c5ff0ca1000602a800100a51ac63968e130ac109660c98258848b13e479386b104892e9e07b811a974b14e41c4470f90ca1c3c46a472d8e5a387a128c86f04a223ba5d0ca5f1b3236dc1d38ca2971b0e8c6cb4b879b5e366c1ce8ca496ff36646d6839d19452df62f185d70a491ac6358866481a70ca404440cd81a6000c0664b658086144c23b81fb17492d3605780ad1b912d162ff85f911e12cee1d38796961330e41148d5695fb366c61c833f1b4d054612f815090831244420476d89121db218ac5fd06290bbe2fd82ee95cb15ec78c411d8af60472560c4f91e1124a6241892892d315fc4b44aaf898e2aba1c1cf49070522264448d8e94f714241858a7b016121066748841184a08a461d4ab1898e0cc253dc01b18d1299e1cf8c5a8e5b38d41ce8cdc8ce31cb43388ece94c312340d44a5f94be32a41d08c9c94bf0e941d18d9e85970a0c165451b8bfe146c64f4a47812202a250cc8ad059e201a3ddc8af059e202232cc4bd0cb21c5a31bc5ff0c6d1cae3dd872a941717fc5848ef891972ebc6c681e91a85229623e889380861512446cb7103ce2d92444cc2d0696360a420cce904563092415cc0d069633f23fbcbb90fc707d468347cd847e1d423e2ce511a391eee5978ed51d291ede698871719ed1e5e5198489006a3c423c8c4851a751e1e6568cbb073632ca3bcc2d110ad1dd6057839d1da507762438dbc83b31dd40ec8b99170e079c5c641d983ba07cc0ec8ba283bb07745e847758eea07f40f281f119cd1dd63ba8ce303d234523bac1f503b6352a3b6c48108f634e23b4c47d0906122470e47679b7a0e9c65341dd83ba2e823b2c49903ba3f123a9c02918d91d460f48ac08e9b1d341d3839d1bed1d366f6839f1bc91d1e295852d17811d163a28b7d16fe0e6c5c247458e8a0e9c1ce8be68e8b2f7c1cf8bd68e571d045db872b17151d063a08e6f19c11d060fa81db1a891cfe5db81f317151cee67f8e7719f91cb6767839f074e365a395c1f503ba2e7a2a2c0271d12067a288c0250a2103162a280c48e3f00c45be47198906067a381c95d0fd91bae7a88f268dcb06440d1801e8dc30b4c45243ed85a60fb2121c5ff04851aa605f838a8487138412146a599a20e6c66146879872162461e4685852a0822338cba71941193e2ff82428c6f146c21e462382c605ac0398e5086b7131c1ad83308c23153c20b8f4c81873164061872b069a0d2470645bb808a06ea2c9c41f0a3d161631986f48a8f082c15b82048a533c5c396452782fa3b6a277c5fd1e2e3dfa090c5ef0bda048477481d289b717f43b440c5818a0e3a25dc0dd1a65129611f8ea889471f3c3cf82d30f7d11be7e18050887f09fc2a343238bc6179c77243158bea23b2186c48b09c90bce6e08dfc85e30cfc66342ef8bfa23a2134c49712e506d60138e8a8243012409040ff81fe)) (q (ReplayFast.packedGroup 6 0xfa60068a90875f157c4ad8469098605cc2628a5714ea05a404484b5086a10cc1b5801107222c541cc8ad3060a06340198a430f161a5c295864b16521a341518a1082d3101c0b0816913222684064814a82e7157c1a18173161d078e72b879082e70cec183855f0112131423484350866294c536818d00be0dac0b98011004200dc01c839112b624f45028ad9159a010c4e7868c82e70cec2af84c514a6063453681731d6e11a42868431086a10cc1b5801100fe0e4400a8ad907d2078c57880d3047e226c20c889c83c70c1c044803f08c612d423c852b0c8218f437686b9095a0ebc0ea81ef03c625e40e78ce48abf133c2ae8b2306762baa2aec34706822b4a267c433086e3a7c2678aeb069a261a267c347069226921fcc3f9147d11c614c8c9e84fb3a340de811d0346069413e86890eb1108e2b78eb487e30fc436586d504b5107e44f83db113109862ae855908e5028e7d581fd0f1d004e3cc80990026028c132825d08e21dc2051c55f0e6d004e051836306c2004c04c841f09ee09843c640138322065439b8013084512c627b84b0893b0d346ce447186c6028a20fc4cf0ee10be60be80a084c305f425841ad8dba014a051c0a30ed61434267415781d603b420f40a38afe194c39e87990132055c3c6842902fa17e43bf84710eee13e417c874f014606440c9849c82af1e343bf877b013213e423885f902fa10a404182fd032e064c0ca82590e9e06b41308d3f1a820bb40ab457f8abe1daa17cc09905fa065c0c9857f05f21e243ca856b1cba149a329c65306ce133a329c3670ee1110620c84408c2304940a544b982fa1842139c07b00fa1752112c22504e612e21bdc0af06f518de2ee85db0356001c0ba8e4501ee175451581d28967179c2ed85a28963106431b441f8ca6107a226c4b3089a12c2185c30b13f91d6e1858a8c889f0c2c227475986163d2a2d8c30b0b6104ae185812a8eaf0c2c74d412586160492068c30b01a11cb6185872c8c470c2c31146e586161b9207fc30b01fd09be185826e8dcf0c2c373475586163e2a3a0c30b1ef51cc61858f1a816b0c2c05a4689861631a2331c30b1db118a61858e528bab0c2c72840fd861603f200fc30b003d11ce18584728ae315c460d401b8c26006c5588bd08b8b08bc1188c608ae308bc1188c7e88a7065c0c982df0935059e0f2816684c309842b84277806a114a0f0c27703c111ae244846a84fb03ec13e45c380ca3d6a2e0c30b047a026476f45af806a1cc2298c4f50a61164e0fa88a4893b2cbc3a04121893a0482157c07709c218a20abc6650cc6055c15785d48abf026412e873c8a1329144eb44718b5a1dea17cc19703260b8c24d40df824e108406f40998ee6064c0ca8b11013109660c88193040902663b9809905f20db40c981950e65026604c850904b1103e2b7855e85f311843b981931e8e06543998f9b08e229ec2f181910326164c1eb83d107be1cac102875b0eae1d643b087550e961d7c207856b05f1133e236846109ce06440ca80131081108e26788408307060c211814a8aab170c2e285c085eb0c2c3e2411f823e16bc17a82370cba1a22002c52d000a155258cc5950b3617c22b9c48908f63412250c57309411d1e3a38bc90a662f9a581cc331b2a0d2c6d44af9890a0c42576c0430e352b263008ee686e315bc1b846e38c02168a051c085014516a62bb82c88b4f16a42d386e28a9b15b42a648539c92313a41acdb50f0e36923cdce1718be0d0c7054793959231bc707834518c51b360bc83ec8a9b0b4c2a6455f86e21b3466842f985f217ec27a855e86e30dc475a478f9cc6084a3c5c47b1486125c7344781803a1492389cc0f1aa233ec1148c2c8b1b024441a44138bea163420987128efb356c2c48d568edf360c6c3833d1b1d16f638586788b771224429449b8aee0b121bec42d08560df20dcc02d0371114e244819c883f126c2dd430b8f360c2c271876e88271c2c2de430b88260c2c12d878e88270c2c3c784190bf21df473e430b888a0d9c3c9845309ba107c3c58413061638b419083610f011df62d6877c95cf0ae40e84adf852a2102567c5fd0875193e0be864e957713d43274aa398f22fb404f8db6883f107c0938f48889f1164232844e8c6f137431b484595f2211254fc17f1d952a6e2f883fd14f92a3624589fc950331446f4833f1be529f629e838e94d32d4c1a5899c94b713341104a4f87ea16d251fc3fd077d1d763ab84150eb9287625f84c10be128060318f1e8a1f122428749fd98d211cc2628e6a8edb14e41c747698ed21db469184771a4101a6262806893df024c046833480d32b6c10e806904ad038e24480e293c3024412b49c9898a1f924dec0f71d45015e296805693073bb4066492180ba14922bfc57f1d7903161f980c4920736f461e822d1ab519a605f83f307561aa448183c908d2260a32bc34b1aee37341a58dc513362efa1d8c3b1124109ce32b866904e5228e19b801b1145266e011895493070fec0ba497d89960fe419b401b80363ab4199493980d60d741994317862e1922493c6090429248629c890387e60e3a41ac1bd04ad1fd60fa897c8f2308fc5764579886a15e231dc4191d1d0a0629f828085f70bec075863a83c3001c49081e113ed1e1e19e8e5e8e9b1234105471b88f612da349c091162239ac0ba85071d45) (ReplayFast.packedGroup 6 0x186e0bf86b68adf11f42b785ea8c2b225412f88ee8c0f049406945f19a12392c6de45ed89f23d4a2f4cfc110111776118822719e108ae6818d55045636d22d9c1a509d503ee07d80c68aff0574785455b85fe03dc06940d781ae03842e0432d865a16cc645835e8803066420081ed03de2fc22a2c049008e034a29fc479147114f60fa80e287670ecc4ee453583fa0b62284c4791ca9135e1d380e289571214778449583f612644b74437874e1b3c7598af8886b10d421b8cd30742330221bc395072e332221ac6a519b110ce2ad875a880334246dd81f5177503fe16d80fe86670cd419984cb080102d605380b4807f00fc58c4431807e2802213c03f14390ef601f8a9a875f00fc53e4119807e04620a6c03f02990a0601f8280865300fc3344309807e1a4a183c03f0d51018e01f8062850f00fc29e4275807e14d20c5c03f18b1062601f89e682eb00fc29f40b5807e02d205fc03f017d05be01f8ec2821300fc2f840d3807e05d2067c2cd13d228d439f40898bea3c8a02fcbe117aa0d245b7405b807e14f45a04045807e07447588942807f109c219843100be011421280cf007e016c0f8805f008a0e4c1dc80e3139a2bc4085803f00b63e4c1de8088819f017c022814700be011401f805b03e210c421980cf01c60e4c21240cf80b600fc4e6810b01a5016e04480cf124a00fc02d89b1021609d202dc0cf019226841438970807f033c01f8a05075e033c01f8971124a042402d85830b3e2684514857f074e1d4a02dc3af019e00fc4b88925021202240c589b100460c2201fc42702de109c013810900be011402d808912b600fc0fa81170652296202dc427004e06241d7805f008a10cc21b84351446261c569830700b61b2c1d58ad9015e02241de8508886b017c02286cb07260eac4c38aeb15b202bc4ab4427927a0ebc48c833f069625245138960875f017c0a480448653160c7e2430980be011450286cb07260eac3918495142d0a1e02f8145008909d602f8045140a11ec3ba8a17160a295451486b913f5062e02f8ac5008905be0448489077a07d42a2809d091210c421b803f03ea275c322869b0d05058634d85ea8213042449b80cf13fe2a9c064808903ea18540718393050d042606789ff126e017c0228431086a271c1dc810907ca041c5538161158e034e04480d30c0e275a0b0c05f008a2b5455a839b01c607d404441098b06009c044803f03ea3f12067c0cf02c2017c1d58044819f0a540678ab500be01141948295019e2b1c0b08393154e0ee42f68af9092a271a067c61b02de058408480cf084e0e4c194808912f207f41d787eb0c3e162434b872315e105be084810b12f1042619489670112265c2c4832912ce05841c9805f008a0eac2f6894f0a561a32067c16107260ca402f8045011225e40678589075618ba067c979065217a414a85dd0b4602240ea842702c20e4c0b7818b0216009413a8289058e2a843fd80ad055a033c084862d0c2e0b6213ac29512f2062c08580250112075423c8ebf1e6204220c5c089007e0ca40d281d502c20e4c4b3847903160424182892d04ea24c40c7852d129612ac383850d0a261904506896084eb0224194896708f200fc0ea8161072609d4329852b12961bbc384418b81120ca44b38479007e25e42f482950bba168c0d281d5084e05841c9816f0356062c16487030c7a194c184852b129612ac3838641096a135c52089608c7b14b41568a931cc2252a317c96715e22cfc057899282c30a540b78431086a058430d862f02360f92317c61b01ba3b1a30dc295065217a42ee85a28653022414a8979132e18545538295132e25e430a863d00be01145828ad912f202bc085832903d20ef401280510c3618bc065463d852a25e44cb893d0c2b05840b7811b065200fc02f8045160a10c421a803308f6185439b8937129e079c1ce863d07c91cde019816102de046c01f8431086a0ef40f483e50b0631dc379861d0d2a0144391810b073a2ad224ac0af09291b2e02f8a1300891ae624289128d1b24f463689668ca710d421989311356253a303ce870c0d18f62c18f3b0621185602f83b70089181e013804103b601420b3c1670e450ebe0fe802500a20b641d745ed8bda00cc014891e8bdb2734012893c8b0f00cc4c1457f8a5614b450b8a5513f5157e1ed83dd05d5157612e888a899f1f5420b87de875f010408441e3940e07420b9c0ed1f1d05a6234845d09cd017e1d78169086210dc04481730676157c1b6809d127a29b4566804300be294c26284e7091a164c502405f811207ec18384350866063402f81e3140a25e4246802509ce013c23486150c0e02ac057839115b10ebe51384ce82e702240b48431086e15745698b23069211ec4c8836d013a252453a81fb02e6295c2628f61047a139c3a8848b02122ca402183a1096d05ce04481fb08f61f340f18109065228440218b2912f20e9425b41698bda177429283af086e10cc0b4833115a60ebc0b48172877b0104021810882e7022423d843708660cc453a803f0a1a05cc50881ef006a12b437986f50d2a192c188868d07460e841de858683c7009c111868d0fea190c0f18108875f0ebc19d834115d515be64686f4875f05a40b98089007e0cec2868a6d127a28140f6802708fa274a0b9c48d09d505a62af84c302e605a457b8143075d))))) (q (q (q (ReplayFast.packedGroup 6 0x175c2f9820b05320b941738283052e0814124830103aa0dac1b1876902ee29340d38e4116c615c42e283a702c3058421b80e31a1905de1f28ebb041a0524099813d0fca004420180d308d20f2419082310fbe1aa4397410f9392082c14b806d040a092417382e505323aec2628adb0032043c0c182cd037e06f40e081ab01e2140418083cf0f3205dc0a083bf06de148c14385810212169426788db115a23ac4038faf1f0d133e2df84cf0b9220322dfc5c911e5133e71983bb11511026204841711cd10362678409081a1f6a2a6c7cb0f8e1efc3e7879f0a9a1f42087c0f10a020d9c2698205037e06f4180852306c613ac22e8a95040a06ac08780d3029619a420381090b4a1c4447688ad11d6201c2fa85bf0b7b16f47bc47118bd205f433b8e8f11b117a62f4819b82f61e7a087c3e5078205dc0a0810f0b4a042420183c70336234c354c8c711a2236445c83f188320fc2087c20b059a08140d581d50bd2043c46985c911b1043e33b88ed115a23ac40385f5021e106c44c46778cf2203433b88f28cf3105c7474677897238cc45945e98f9617243e8419b991210d411788dd0f1e318a078c67903363ab411e8099054206940d186a9052a09f477f82531cd622540d58165012a15fc07883df06d903c639f8251108617a43ca856d01d60acc33b871101e21c3c03f81828147162405149199bde37ac5e981611bf922766308b7318f6058463243858bee142c62383a7113908660df81c1034a08f404c8387070a1b9410c847292272f2c6f08deb1bd2311c012895491df00e457948e3886a1d1408584e491bb0e741d38c72918b0a1c45fc0bf1d81210e39f825110861e52457cbfb18120e6c600451198fe31946218c0716e6144463d489d988e31445b58c49095e05823c8c65f074e2db46308c5718be009423f8ebe8f1b1e3411982f102160e9c5ee42f185e233323c6c65f02160e9c5b6465f97f6301c19e8bfe8bef2fe41198cb8881f08f404c8a2b027a09ba0cdc23d013219e414a827d03460c0410481bf0492066c44e8407115e22542fb83e307b61cfc38783df07a61e445a2817b024a050477c8ebb01a61b5c082870b003202fc7ad86750f2a103c1358f650f9117de33c823d0132066c4578295041206ac13e82510cbe19e411e8099033622bc1288895052a09f415184e90e1e153c2fb83e10bd2142a2fbc679047a02640d286a903362274457870f04a222542038295041206fc0e0827d03460c0430287910f1a05fc1378ebb043211cc1438acf0dae1c2c04485f70b4a19d22fbc54f011217dc462478d84a21cfc2f4878c915f0a5410488a584922a5244ec19b09d23aec06147c59d9a05fc0a5474f850e160232fc3dd0e7e1e541eb8842833719e414a8209049206fc11e8099034a1aa415081d5060228ac2e186e50f8a0f8c1ed8149033604f439f870f017e3aec10f867508d21d3c32f440f917e237420788e28cbf0a8c14a82a11139066e15183df07b601d4150820d033222940cd88d511b2234c40085ff09be05ec11c8f010cbd066e04e80ab0b8628ac1248301014e0d9405f8613043e19d421a874508d21d3c01280cb0003066c00048a585460a54150889d1172200446c88d30b5a05ec2e4489d913a227e44f83a3074a37b244fcde7074e37ea44eccab195a226e1d08cb48f8b19e414a8209037e08f404c81a50d5228ac37282a303460a845798a2b041206fc11e809906d20bd43e24899913200cc1d38e3b17da38945518cec91332f6470b8e0318ba008c04f8cec896f139435885891c350d662d8812b080505860218723096e1a441358160838f0d640e346cb802201fc08280628997132c084467984160b9c102820b0d9609440de82e50e7e1e5444a81ab1ef219e43858e330f22138c38683d70e1d22563e8826b11e1210e71987918f2223a2397c8bd11da238446984110e5e35647ac45c58b8a210a440c45b0fc91b2e11e80990d9622020d3c1a717ea08cc6474881910207aa2cec3ab0185165e2cb859d02112206105829905ca0a5c1738a2b040a06fc11e809906d21f14404c07d003d1fae5ee85931c0d1d4e3b48d391a4e2e6c3a98d228fbf1fac3ef47fb914e235c4008e3311a51fae3ea84348fbf3884718833b1c791f561d383a51c311f165158091047a026418080a7017e1d5c0a483bf07c901a603482528f330c04124806d15b6034c00c81048f2b1efc13588ae8f2309ac3e5478f874a3172036c06d15b50f2e1e581048f1b1e3413588e91dc623c23c6c7d11dc61f2a3c4c45b1d411dfe16988068ef705740b580d702351dde2ef85ef0a491dce5d58d691ade35ac3b0c02908f62ea208ac60104c203442d141118222045406940578b1211e402b475b884e13aa037c06f12651d6645982d310191d4e52587228ea3127c573474f807e0f4c1c4843502161d1239fc79f04d620222f4c5e904d6128a39ec25d110105d60d5800702ea0afc21384728e13019c19a84631d3a1c2239bc1a501fe11cc2f085e709a11c260d5800701a618a40c546cb82021aa600e87390d111a960e881250c52034a349c5e10bae168a346c13f026a034a341cc8119ee10dc6754321871e322446988c706422342334c3cb093e0b0408283e30b010c86190840b1a5502d605380b4825b0f041f240b5816a04b42a24653820a034a317c48b09d5) (q (ReplayFast.packedGroup 6 0x44459987331d6e011c0e883d508ca118c22c809502d605740b285011d5a0c040a18ea1184a052403f801102360f74010829905063b0411383ff09d6011459c84b90be6156c17d4111860202440c281111e09058e18082531cd6011c078412f808e0742088c133061103ae03280d101d62ccc3998eb7008e074422c8463022218042758ee68223019406880eb16661ccc75b804703a211641b3823d01320bac38e872d02221c4c15181e306b20862088c0d116660d9c75085aa81d70194068830101222c4412a8049031204cc54a406d80fa1a92032c1110d3e0444032806d1dce176428080eb04ae05ac16582c881d70344124806500da3b9c183811909c6044407586030c020c041b18613018605042be8147057a040c15b83e514e20e4c21083b70a2201dc119411181d601940368ee70c021404068859d0aaa04442e44119907a099c3e8411181a20924032806d1dce1804075859d0aaa046430185d706020d8c1ea861307ba044208cc163025e0a546994111822204640bf814b1a6610940798ea30cea1194760455581a201b40328ee70c0203ac2ce8603149a2d8c0fd883d149a2d8c0fd88370832138c08383630c26096c36b85c50ed221143858029045e1554632889d0a9e3afa2e4c2570b7f035c14a857e8b3b0bac38e832186c6184c538430786d60192075c3210d3e0c84032806d1dce180c300850101a20dac2ce8143060e095c395857f107a20dc16683dd01d50c1e03680651dce04cc190836b028603442ce86030bae0c041248af302920d8c1ea817f001a184c08c83dd03a2147c51a830708b2119441e88371156138c20c8b391c72335c3ef8beb13b637e2190c06500da3b9c099860301a216fc1b5859d027a172439583208b9301940368ee70c060344180824901a60adc2d545bf81a201940368ee70c020bac301836b0b3a16ae51a83208b3b2204750457d81a63aec2bcc13701850196068806503d625b2032c0650af203444b680911e2915e603280d112da01f411e809903020c04048813301a618a47518463043d156e0f78f848713013c34c8fa481d71e9c075883a80db281c274806d01a20e240bf8adb012a156c614450b85ba3c0a1c4c18309d2134c0688367070f0e1c13387c30f3e1f443e585ad02f618ea1c3c83d106e1e9c417841902fa3df21acc267099d0c8641e88370f4e0e14417418386d613a2078c16f03a103ae0c1883281a303c40688eb7082208f404c80f101a23adc0758ee70e5a180c28085430e66011c04a816b02ba059477e827b0642068c3728387018d0c8607880eb1dce09ec11e809901a23adc39685f3012a3bf40ea820b09220a640a481c7092201fc01082ed05f6089e11882270d0633ba17dc49100ea1d4c11180e31ad10bb617683a5074638841188d2485db17743ea8e3c856b0e8c21a4239886a0e9c70d417785420a5c10540eb81e2034475b8165047a0264396827b02d61ccc023809502ee1b9406382a3034607fc2468199082203c4280836706de08f404c80d11d6e1cb42698733037a07040d58047012a05740b280811dfa3ab418083870c020f6c1e981150dc60a1c1c484c30aca0d6420384cf0642201c45688c9117a236c0bc80eb085e108c03b86c10d92196c33f82fb04720bb415a432182fa10f436c86d70d861c2c19085f91f32228421188ba899f1f443e587c30b5a17a21c3c07f070e052a0bbc0f106ce082c173823d0132034475b872d04f610443998047012a05ac0ae816502ee052c01e801f018e0e1e1d583e5070e10920bbc0f10a020d9c105829905ce08f404c80d11d6e1cb413d84110e6606f40e081ab012a059477e8ead03aa0c040a48b470a46058403f8011004205dc2018109099e0f3c3a783be899f0f941d787fb078232243a284350d62088c23e819f0c8618247d58d6d1aca10dc6ae417789a6169426084eb1d5e0ffc1b781770ff60f3c267880711d6236c58d88ac899f05f426741778a16201c47588ad02ee23b2285c17d0ced12e60e38c89044608c43ea8d7288230b943bd440f8af215f4239427d8fa21f0c2d6808884671f443e487cb0b5617a20d3c75911e5060e0be84b90b9a26d2087c41111c1034608782a101e203440c18295041206fc76682a30346069c77385d91222180c2eb85f3020e14040ea83dd06d60d8c1ea840f0c2605fc25d814b01d2109433a836f04fa08cc46c88d311720e160be8f68846708cc3c980770f2108ce1c2823311d90e160be84430db21b0c19084b90b9a16b41e188ba864322cc21188de84fb1f1c3e887cf0467153c3c942198bee08cc28583a712250346280823d0132150c24684c501a21e940ff82a30dc5060e08780f1034a060c30080f1021e0a5410481a306ce069c1b5836315e6184c13e82190b3a0f92119c5f7070a142c4898233090a246210cc1a315e608641e78425018509f60878295041206fc0d1823d013203c41b381a50306175c0d383630c260dac579827d1ee629c425183210b7b22b43bf88ea864305f419088cd118223cc1f888e486431d6460c8804834f043c0d289508307254477341778b7a1c320b0c7cb0f7e1f3c719879e821f05dc078810f04160a641728283052e081412481bf037a0754180836b0ed20e4c1e78183149a069c7208b630ae205842e24183826604f4008865282ef03c40878ee70c06) (ReplayFast.packedGroup 6 0x361c616833f1b050c2e2b885f084570114115411f808a047a114c2af061506e611481b884870114121451d808a1cd2288c0330a7d10de01984368a0701144904237808a08da11dc045047509c60228270865b140c19642af9036004a0b7c1ab02dd09ae13582ae8a0f011429b45058bf6147227dc1e90c9913461d68a3a899f320c649822917ed0176022805c89730b543e742ef85de205a088c36b0026044225bc8a705a2235a259c8ed0836234a23ac475106d0ad61cc82b51c29124600a81ce88eb201c16a88ea88b70cf46f840c18182034a229ca87069625d2227cbcb06962f4a20fce8511950ac6158880c881f08fc112440d8686017a088c6630221096e20c825a8807100c5b7833d16e5100e1a5833f17c508e670d82391c2210d21c3c1fb03da34d212dc5f91cfa096a1acc419082a23621aac40f02110c4e300844e86131ab442f43078a8a073a17dc07b101103965d0867101b30fd4212401f81b2039400f42f58ef221ba177c86f05aa1fb2176c4fb09fa098425942cb835607340b7c00702dd0b2674e8578858f21ac43787ed10e23b8c43242b9854a06ba158c83d059e22ca143c1271d5d09f60678f8084eb09d42b1427b880610141d58ec084df30f468482291ab5099e0228c2f19fa08a46a9425d899a0872125c2df08a608ce300844f1f2e14942d184fb04c108c60228975150e08d44fb422f843a086c22d800f0351089e1448295058d088e0c280e11a3908662978c30841f3b840228a491ec625d20f1c47b08ee36720eec0451161071e0228902838701146a88d8f045a30b20c4c48303b905de08583a7074a2f620b0c10b17da0e8c5ef411189a211ca086c15f02da046a080c06706bd0386070826e81d704cc088407380f61d5a032c13d0d95011603280eb0432004c08680450c02113c2928101052a13ec08a40458432004c086806501d6007429285d9008a3b440e3818902c208240e181e30c0611d4125827b02ee068c3a0850b058e0494158816b13e239640398407099e1b5c18f825d0d4e088a0b0c04504320194075801d0a4a180c7688189041206ac0b081c702fe078c23a824b021a004c0bb81a307ba12ec766814b0c46101c18f8acf0dae1a9c107825d0447393c44b420f959e1b5c385827d0f8d078e022806501d6007410c85250c0611d42eb810d0072052403f813d0286019c28f8295041e078c5d3823283c7011403280eb003a0864292860308ea175c0a4810d007201fc033851f041e3b440088777027a0a5410481ab028604cc151824b0316058423283d507ba0e440f1420f84ba05f444b8c19111d078e3e3840d096d058623a824b02c20ac20e3c1c7041a011403280eb003a0864292860308ea092c76885d9021a066413d850b0562396426786d704ba01dc32d8ea7112d071e02282191da20624357820883130a54086c189008a0864032860101d6004c22785250bc613ec0868ed1040a082c0f181d2821b003400a82210219062610c80451da2082c14c801d044e019407583630922011410c8ed1040a1ddc09e820f026610c42a381d308c63a5c0c48143038e00940a481d50a4a17cc17682231671089e022821900ca03ac76881d506c61ddc2868fd5044e2d8c5268845046208bc2b78c64844f08147ed813308c604f42a28227031503ae022821901d63b4212fc13300c610c4006807e84ab0a1c76040eb84aa0a5415180eb0356001c032852306ce281c2d984690982130c2138045043203ac0bb825f0aee15d41ed83e303a60ac400b8ec10cea1094471855d099d097e12f82c11a6611d4158817b099e097444b8f691109097e12584750b020f3c1ea82b10c7e1cf42a642558432011410582e704960b9415882db01d606ac032836708ea05860b08e330e79089e2a3843082e3057c0b880a884330dac032420f826615120c3c545039504660c0814a81a305bc0c54065808a1eb408c836519e605641f580d104f605dc54a81810296023c04684e9092206440d182950dca0824063806515ca07144fa873680cb01143d68119152a02341b28cf302b206040b880d109d2124414a82090316118c19a81770346064417a818704f60fac04786e5018e0a8c0a581d504321e4c1d5878d00ca235208cc1190072064402287ad19e60a5410481ab000e01ec099820f0c520442107c04519e605dc3d68119052a06443738187041204cc0d580070302151403d86e506ca052427482a301a202740ea81210316118c24f833506d2029405f83ff1d620424302858307b6238c46c84e300ca230c20f820f0ee5088e11882fa83c706ac00382b905c600740844189862608c45c4411981a201146798177040a082c27481c705320b9c0c981d50f5a0da41b280a7014a1854177807d02921c2459c82ed044608c43f482fa8223029c05280d281a3011467980d106aa01143d68fad1c9a2a52068c04519e603ac02287ad01a21b140ac8a9503023bbc231818a81a3011467980d101d71a1410240d1808a3f6c23181331f761eb40e980490311019612f888a808b01940758eb7008a035c06880eb06ce019477e811909c60e1a06bc15d01ae399a075c04500ca034411e809912da3bfc2f385db003a141c28282df04c2168a022c0d101d601940888b331d6e16fc022849101a20194075811116661ccc75b804703c50116075806501a2))) (q (q (ReplayFast.packedGroup 6 0xce437cc1fb03de2e3a37acb81013e300a2d4c745013e16a224ac4950e451b2e02685e6872f365c6cf83971b311aa667587171a1d1a0e5bf83991719197e014803316ed17c667e8d9b03ea2ec21c4c53f0a1e380c3fa8bd8860f010c1c441e18e56078418345e796f22ec45d68437177517562e08e6a894b340c6d981f517690fee3aa8f0480d701ac49940bd817a0a0209dc3fb094904c609d813101a515062a08a4e8adf11ac243847d1c3d06de29f81b71466068423e879a8a77385c63a833f1c550ffe09383fe821f043c47643558bc2179c1aa42b5867e0d2c71742078e6234ca08ac13f026a10c2086c11507c6045406e811507c20ad40bf810d1d9a052c1048ef5040d0ad608a80dd021a14ec08a83dd07c20dac0bf857f174e081c1518209056a2e8425b420783b2081c41b88170aaf15bc41e453b822a15fc1f082090a7504360a385570baa0454086817f1d9a15fc35b8ba706d60f744c08945117e082415a8671096d175608a810d02fe3b342bf86b70aae041c1b58209056a26046c68d8319360f7423d8775117e36222dfc2091de9155e10485568b5322bc46e8a6718c5155e08a81490aae11147cb86f905ea01141ee80dd0aba109425b85f1054616fa2b7c73d105d155e08a8445028e15fc29dc36b083e39b415a8d8f1b060d8c19e85ec896f12dc4194511909a2b04431421d802a2b6a10dc21d1faa086c234801904f513ee04f8d808973138c2ab44a18baa34ca08ac3670229126e6c18c2d0692362a1dec4b90f4d0b4e16988a6870b0f1c1de42cf813e2f62125c0450fd9055e1b580130465045608a8209008a055c1b582b502d616a42e2841f102d04560ab8115093618042bb85a30a760dac009824b0bd2122c5038472822b055c104811506d6004c11985c506d60d8c15883850e820b3a08ac36b00260bb411982090b0636346c18baf1a8600a43b28cfb091a3bd429b84a109860452252c35d01a50b3e32f8077059e1e7a032c07f002a0192167c7a7059e1efa1c2c5c5106e1e9c2fc807710621aa43d343218ffa0b3c45042c5808a0c82080c0610201059e2fc81a682af08240ab836b0e3a0bbc4b4804507ca0e4c16286830f4e01dc61c8b67183a059c61742c58412055c17782c506d61d041c242c59f2e055c104871d058a0bbc1b58289041209f41c24321994e324c1168bf682af0c842528363083e08241b584fb008a1e8c40e88210fc217f40ab87331da1055e26286130c5e15bc6288b6b188e307c6248c55005211ec0ab84950a223e3a2b7c09f17960cfc5e644fb883e08241b5850d1b062ebc6a18d8d185a361423d8023175213ec11e833f00ee1cda252c20906423bd420f850d094a011440b44a5975e36346c2856f19f50c86104841f06d614343d386f505e61c34190888916ae12941e083e507260ee4365872f1796266c6f046f586d6082420f83630eae1ccc28686f5063e17b23abc61308b7052422d46f58ede1bd46fe8deb1a9a2f4c6b186690ead1bd637a87591bd2351c6af84770ead1d66334833d1be635246b08757847e13ea37acbcb067a2f3231dc6f50bd5129631d834b183e31242528c268ea7227c656889b19751d3e2278b6a881f027c207433780d60cda2f6c83d106e17e43d388270bda20c23a0c1d51dea0762386c70d0e820d241a58df88e83314c1a38c4e8e6f208440a881d0f461cdc40c473f90c621344f688688d071a0c25c4711879e0f1c427468380ee1a0a22dc73f0e220d1c22d473f9bd637e419d8df4870b11d43d3882f070a20f239ec4e30b5a096a39bc5fd0bd91cd601c88468e5f0bcc3658c468c4f10f431382f91e6e020c41446f5878a1bd2388cde70682378a386cdeb1bce0d3462346cb8cd2198c18886910d3612b424c86cb183d1c26419880105aa235a25cc4b90f3d0bd617a88168d970d2c6a646c9964a207a360c33b1b511ac60b78306823f138c08f46ad86ce13a2354cf370c4e1942352cb8b0f2e2ec232fc65f0d0722340fe81e5184119fe0718b8a8cef0d4c57f466988f612046fe4663805200cc5bd465f98a22dac0f48c1e8ca71384559433986723482326ca931b990ce670f8e0b1ace0ce46624405828204dc069412b82561012060c045018112c60bd84b0886b0dac28a805d13c1098e09e813301a5030604c874904c61dc205ec0bd01810ad64b68e6d1da108e611c8435074a0ad231dcde11abe12946a34615824e18522eece4910a6177419d8c4a8c2b108408c42f18cbe0bc41a2834b197d176e02281ef0a1d173664e8395194112762e68c2f093a36622e6c5cd068e0d2461d45cd9b6a0d2c61b45618c2615762e68b02899715842ed855c898f131c26545f18be22e822fbc05d1dfe14522f8c3f30ce1158e2b18033005e2fda2f4c2ff0aee109a2eece49188d176e2b089c3074638ea2ebcc0d19fa0cfc68045cd8b9a3cac61d45cd867a0d14617412985120a8409445c58b8a205a2e4c3e51cf2031410845c590ae0b3c3f645bf9d7621022d5c10913c2296a2cecfd51081166e41988a7059e20022becd9119360e9c6c145798b2a166c213830c8ae3360c64d839d1b11158e617802b1939157670f83a51c2d156e21b8cf88aab367c6d5833f1879153670587971a59151e29f87970f3514fe29f85471a3e0d0c608454786760cfc60a453f9826346c1a48d2a8a6f) (ReplayFast.packedGroup 6 0xb9411143599a7a2fcc2c98e2886632fac69b8e230b2638e2184c1ab000e2e9c766818a859f12bc1648e1f08fe3872164c47708f2388215acb5d1735099e0c883fa84bf0ad41a28e0a848f1c5c39141e1840a064c1fd41b798be301463e86b91881066e0cd8c5f18f60d1c63a419b833638741a48e3883370d341a58e168313062468384771a0905e61b5824680cb01940bc87ca80d336746de8d7f086e329a032c0bd100d00f61ee805f06ce0f6c14a846b052e0a0c1e78363072600f40ea8065008a099a032c295040a06ac16d81d505061ddc23582970a1a0e4c0db806900220fa40a48065027a0414010826704be08f41ac81a1033501a614a846b052e0a0c1c9826700d20b3c0d0cf2910d501a61c9840707561084431830900360bc44228797169a06ca01ec05f06ce0f6c1e783630abe0a54235829705060e4c01e804502ee052403482670bce17c41a387e31f0905de0228561108100f614b8283052a0e4c01e8149077e205c3f6836f03c201343528331068500f6155829705060a541c9803d02ee176c40b85031da2068400d842105910e260be8626861321a4184885510a20fc442541a19c8211ac42282f10f261e5c0d082c70c8607d4336864c8673336c1a58c0486630cc419c438781c634e41a38d3486b3075418886970cd609c21a1c6f91cb50ce65f9834717d90cc6198843717060d1c5c04331978e0d1c5e142c797ba2f541a28b6c850f2c2468242859a0a038c6cd425b808a21ba02fc05f09d1066e6618d1f131a372a05ec17d0335017e02f82e7017907863d987b90f3a0eec3da41b78f5e1ee40f0879c817b148c05e4137836e3662072c67f176102f614b80e50a421ab402f82db05ca096c14a82050356001c05e8137050608c603480fb86b212ca05ec1ab000e281c1b18521050e1ab41f2898103aa2514430829b084e04241188671079a0a142bc815b02d601dc0c580bd1d6e03ec3f28c2e84b7039402f82e5059a1ab412d429b8bc21c42143cbd7098628c419a42858ee61fba0c7c04510c9039602f836307ba0f3c14b8981140e075416d858101ca063c14a82050356001c213862f08d60e4c141826781f633f464e898d1aed03ee07180fb1a1106de0718d02831f281c4c082db0b02148428681d500260a5410281ab000e109c084862f08e60efc0c783fd0661063e23581ab000e01141c98a0705060a1c0c781b70b8604f4032818b004208f419c85071a1634646928d1b0cb233ba0dbc3890a7e06dc2a383430c8a1a6c2f5898d1979063e0d5800701c614fc2e1813d00ca062c010823d06221a3c34b86550c661edc20686cf0d510396503898105b616041c98521076e0394133848d050a16cc3ad8a63096a09e454189b9151229bc0c7852d09e503961db8a0713020b6c2c083930a420394133c2050356001c2138109084216d20f0ce330f69039624682850eb6001c13c80e516b212544b140e5800e039424a892f086e246a072ca9d086e278a02fc05f0b3e03920a0c3a1072a36c2072c4e900be0b7c1b386010b060f6c2cc80e50602001c13c8ed1151224ac5418a6f03d214bc41989f7074e0a6c4dc40e5940e148408480e518523d6c75b812f04a5039621384eb091a14840848a07039a3b443958833052e039204dc061013501a63bc8db680bf13a402f83e91dea01d41b383630a4205240998143027a06bc0a0811308620b7450381d100d1050677a8143168e00441668299050627240a0825b1742179c0f0883284b7011416341419302134c1c983cf077e0e4428f85a50282179c0f0883d04b620da0f0c4a50be20cec680853d1b4d05060228ed1047a205c02281410e5e01143cb833b172607ec2a64141808a0e1c39b4137891609d202fc05f09d103ee071855b1905017e14a850d06ce0d8c291852101f604dc11e8bd700be0a5c14c8e4108d62754283853e826f281c76889d5063e24cc2f680150ea903ee14c8a07052e0a0c01e81e1060204dc0a080691d02151407d80d283c3281c09b81411e3a078476885ed0f4e205c18f807704ce133c362855481f707443a885c1021208c407d46c5886e30aa2edc7b10fda1b2c40b42cf95460b3c37a4541885210b421788f6859f0b3c1d3874082df05bc0e9453b8bea16e224ac47b09290e2639b853b0712176c4ea42818356001c29185210a820a022bcc5790fb1017e02f89d50a7e07bc29d45798eae1e822a0c1c502e914266d6839b1b6d03be2bc80ee8817102c20c88fc899f011426744c98dc2233224ac0290929119e0f38508846313042a0420f841e08c2189c46706250936264824c8c6f004c1b5875e80db06040364383832618da164c2af070502d636280b482ef04cc164416182ee05820bac19702e910ce1578432800b121400244f3860a1e2a278c4f109e619023bccd99194610dc6bd42cf859e31723b9c87510b638cc43c424d849a3bba170c2e1174d1dc60de89688a13162428447658b821a247354717924e1a3a168c2d10f7d15be224860488d715bc2358d2508f23482206cc870e2e32021aac60507ca0d541e64343987e0d0c6e3405f8eca017c206833b16d91d964ea81ed0a7d10062008d3b11062e7237ac6f519451d662968c2a8eaf1f0471987d68eab073c39547418e6e176e04f85da8e6f2f643cb8b968bb7305463a85db18b91cc62228ba08e5f)) (q (ReplayFast.packedGroup 6 0x5c402f845282bf01d421f414d829a01d40a182b7035d05360a6800703560c040b8829502be0814136415f8bde177c1b583f4829b001c0d58301041204340b8826c8017002c0a682a1143d0536005828b153a2a0c00381ab05fe06640eb82970405002e003827915060ae450f81d70016278c100807502da057c18082ad16b20e9c534814d14ba08fc0dc800903650ab60038a83143e075c0d582ff051a0a6454e820384062af4156882c85732a0c15bc00703560c0434282b684032a0c022800705fe0c0405c899d153a050c7dd81af14ba08fc42482ad052a2af20ddc007093209e405c82b9040206bc01a86d30286190c4d3897b1cae0ab40dd4459874e18f221fc143035d10c605680ca882b027c6dc440d97be0d2c5ba83930e8a258c19e835f17c9102e1d5835e881314b43154403805600940198b6c8397010c0e5434194e20b1c08582f083771c1400481ba84bf097c19e83411c2e097c19e83450292317a12fc40318d6134c12f44039c160d1c0a48e2a87fb042c065439f827e036c346421788fe14ac1cf82170d761acc325870709721b7a071c0e300760dac3f9438588f617aa164c57b087d064e20a840a817b11ec1644065817a0192036c19300d909761c282548437097410d4073830201ca05ac0a501690fee1578764821f102408743f580be14921d7c2e705d90e3e13e8816829b3b840a6424d82fa3c3c126435f93660fcc2348939071e04fc05f41e999920d7c66f834719b211145c28ccb19ba0d7c66f8cc903d232a4014851316ca19dc193435f89d207a666e8ca9008a2e14286835f03d232421afc35f18120dac01c8847199e332419d814919b10d7e5c28ca9013e32a4022836b0f610c9e23d81fb184608520f4c3271995076e0f484990082009c57086431cae06ec322869b0c92187423e8ab7009e33540ed85fb0d990d6e26183f3145e0d6c00c838f075e11742918e9286470c8c33a835f0bc2325a024c6030f01011e0d58007008e012434643f193720e7453b43cd868e1b021cbc459034a073a1c3cd8b1b0e0cec6c1437b8d561cfa1acc03b06d61f9c41c8837106205ec55d4357876e18bc4c084bf128a0d562458343007d04561f48114868713042754277874e12aa05bcd811bba02dc28986611bbd02de05b8d131b0237740f7847d008a373c13b86450d3617ac6e8424580860912193c47d03ea18ea05bc3271bbe02dc32b8c44816f0c9c6ef82951b860d0c1b5803b1b0237745e480450a261fc408580b6868700e41938ddf029201fc6ec80670682374a193cdcf064e31140a48dd9007213a41b588470676374a193c3271b020d5402e835906860a546e182a1016e2f241ab857f1cd6302a1acc2951b86360405b8bc9021603521abc09f1f650d561b587b109f62f221a1c4c50b660cc6530800f15b50c9e0228d80856f10d476842479b722ee41238da0850b163c72c424d81420be403241db8082076c12640d381b6034a0a0c39702821422016c02d004e2d9a0cfc4870aa6067a043c0af004a125c30486b309e2190410a837b064e021c1ab403d86d600f202ac039091a015451584e906d601fa02ac5010aa1012e07682850bf205ec22186d90d863e5438a83bb0ad62aa426d81730c1a26d402584790bd602bc02a4285809a0b5475c42738bfe3bec282426789860c3212cc8591e4e2122126c02708dd08ae6be8bad03ea33e2110c33f1765084e6068b6703ea30e20c4c4e3031102a61f580a9012205320f5c6530d9105e61e683e481cb03440c0829500760bac0f5817906d62a540ac83eb0122052c0a68adf088a03920f5c07d014a01ec13182b70c521cac04c874b0ec618dc0a8874883c31d9c6ce41cb809e1a6410941a1987a0d2c6cf40d1852e03420c5c04510d5062627088f0830b08e40c789d481a3060c06840e5909a21b427b887109ba068428d886a81c700ec1b5881281a30a540c2818901a2075404e80e302922e82071c28501ca1cec07185931b250616068829503aa011418d809d08d606140a4818b0996144c19883a106b1062e07183870a2634e46938aed173506160c285131c0a2f6c4498d20830b38743f58d22822f178c2e18efe81a307ac1b48295040a0b9c16d83eb02b2064c01d836b030204640c5860508b2118c23280d10b6a18541fa835481d7144c5f440db879222fa06ac04500761fb2060c3050086182a049c47f08ee36ea01dc0930076050c0b84093807605b4699809300ea0a540d7403b87c600ec0a180c100770da40c280eb00760f741b5811b1e1a01f403d82730292191c0ca846d0322045c13e84e70eba08aa060c3650076035406d818506d60fec0608147039503ae07580a50226098a075c29507aa0da401d818506d62a540ac80910c0a1a7c0c3822104b100ee17289bf04161b9c01d80d501d6078407a82fa81d7035406d80eb03c3099c0f04221811a0884126846308d216042d542c788060b1a063cba5018d088e1a185f083b3366470b85131c31072e054849d00d6275208bc193032207643a440e186d617da049c36b04460614054808f011a0fac049811b01c211b423080c113de139c2ae40938446061405480930122023c04681171ebe245414a872b02ee205a08bc11706d6088c0c280a90122023c73381cb052a0966395881709d22102111c1850152023c04683eb04b2) (ReplayFast.packedGroup 6 0x3464f982b112b102ce29980b306f901ae017806b054a25aa035c98500d626641a389a3005e03444fc898e80d701ac1db802e81a301ac01780d1076e2662068c33b130901ae4cf806b1332262c4c283a300dd01ae4c2806b073a2654222802f0146268c19e898f07e61092051c4450a7201044a280d90a4200fa035c06b122d01be18c8a4280d7262c4c282b10c121a3c521899e805f00bc11f806f00d6028c4c28add074a05a2051c06b00de00bc0a3823e80d701bc16180d1028601bc16180a3047e04e4035827713bd0b0e037806b047e10ac2148ae915ba16dc16186d108390b0e30480a305622b2a13bc34713d5080e0a189e482d3050c4e5414787420c5c0a18998827304e40a383471601051e0358b0a82730ac473f8276814701bc03580a312750346017806b13460d1c4cc40a392a60d1c4af406f829200bc4c2814712d600bc019823f074e262c190899e805f01ac0178ae915962b8c49d899b14d500be037823f090a00bc035842d06962c2c4af832101460e9c561829713d501be035834b16a901ae11f830901a201ac037802f067e0b4c5478b130986139c598848d142a2bec4a689f303ea18242d7406f932a2a3c014891680d708fc18480d100d61214216806f00be25fc4cf898b0146245a037c42f08520da41b2835710e501ae11f80d1090a10bc215842906aa130c1698169069201ac1b4836513de23e42a0806f06fe0fcc47a80d302720c5a035c169085a017c035836105860fcc5a18b0112a6028c55c406b86da01ac1eb83d10896080a169c42f08520dac169836306ce01dc3e9435581a20cfc274835505a5034611f842f085a10a45718acb127611e40518aa500be03441b48365052a20fc0fa8a0286af01144bb4355808a29ca194c48515f231b434884550ddd0956290852304a90c8657c83199cfe27ca18bc3a1074e277a184c4e906ce0c2411f842f085610a40a4814314fe26ec1d28363168e150447c88f506fe0ffa184c04505a50c0602282d309d108fe5458045047e0b4e217842906ce0d8c439423f847e13a45af42c38ba610ac0a781550b9610a443f87dd04d6242a11fc2c313522bbc19e823f164d0b0e1a58aee856310bc216882484f3011401a842f085a07b4021819d06f20c6211fc965068e2d3c2408029028a07a413c8b3d073a221c30789888323359c1168e1c82e30b1c0fe8284819f05c411f807d00f6033c0c880a58c520294100423f82e207540c082cd07d6056454a8091019e089c14485d90bc208fc1614171807607542e282d309c205c41808a1882e300ec2e280450e3a0dac1ec859b056213a420d8170860300ec19081d505621cf42e242d380760dac3dd428584be1eaa139c3090219090e301852482e70a64796407380e62a52076c2cd1e5903ae266803e81172fac0758bb4810f021c46b83df10ca0d94463803b10020dac46a88d302f613d412140879116160c01d8273119e021c384883301160da4469408b807620041b588d5095205ec26d408786d623543c287830b0600ec400809d03aa0da4469817302f603b42b585fb1a2e022c77986d90daa010c38a86ab010d05ce1668057037a0822043c0ed0ad605ec04583bb0bf63dac26d81731de614ac2538025010e39ca139c58300760d941698273050a0bfe14c80d0850b20cc1e8836b11aa12a446384f50bf61e143c1803b1002234c0bd8b351a2e0a1423f86d90e2a16442b3856909ba135422b427380760dac46a8365118e200417f883306d2234c0bd818f04e50bfe01d880106d21dc4469863f114d0b4e16687090ee2015a15cc21500860ed215bc9d7004e0c5a156c1e90b123292003c00706bd09e6003840a84eb001c1cf426d800e0d6a08ac0070229098e003835684bb001c1aa40d1800e0342054c0070151039600380e481b7001c06d4131800e04c212ac00704b904ee003813a847f001c3584217800e0952107c007080901ce00380728407001c45f4201800e098a0f3c007098d0796003827480db001c03640f1800e03c20c3c007030d077e003861a83b7001c2a241d7800e1d6a02dc00700b500fe003803e8377001c21341b9800e0ca2031c00700c506ce00386b6817f001c05f4109800e04220d7c0071189034e00380d282e311146da416d9772042c653415f8ff23c1c401414d800e0d54371412d800e05fc3034047808e097c09640479b36011c096cdb9015f017c13e4047800e341401a857301de07541a58347187236cc0238067155e05144be88a3194a0f9c1f98daf170e02bc10b8dbb04fa1d442cb8109088e0c443ba868f020e1acc1bb83b7025903be0af814d0e5605b40fc80ee82db05343958ba303be03ba0afc14d0e5607dc077414d8e56053407781fd03ca35120a6c72b173e2edc0f380ef852a107a05ccdbb194a35f421b8d9a80af235c16988008083001c077400b89921ffa003c00704f2002c0a6815f14ca079c02080b912ea06ec5318143137211641518a88808301040a6805715120a9c0a6816d1371015e0208279005e05340af8a65001611ec003805708ce298c3798a2d051e1a541f8831082db01040a6815f14ca002c13c800705460a24544845914c5010613c802f00ea002c003814d02be29940f389f7041e2b84322869b029a057c5328279001611ec003892b08ce010426c81da82bf053413c829502be)))) (q (q (ReplayFast.packedGroup 6 0x28c166800b0556020c0a18149055a36cc1d2820b176e0a2401284091af903b66de85891b71001604182cd0416002c04a80a305420a241b382cd1cf20114155880b07ca179c1c9810b03d232740028c9880170d9c04a870306c602542de816706d60194251800b008a01dc79b84ed0db63be420c81a6814703b40414095812a26040518a070129028e1ed809506d60b34290814d0bc2020c08285770b2a082c24685b3098615d42b2802f0b0607541048115002e048c0e9822902ba052c1448407088a028c032836f023221ac02285e7138a042c4034119887a1b643618119008a1fb442e86fc8233158c2f389c515fa155408584791d7e057a08acec101460612082c2cd0d7e020a051c445109d02561b58013059a08ca041c2cd06d6004c0418233010618041b58013059a025417681050bd206ec26080a2820b020c1b58013059a0bb404a86010c5e1b8c349857701450256166810c81070b3408682cd06d60ef404a810504fa209c04182ef1da20dac08a83bc820b02540828a61001a281c0e74105820a0dac08c8735012a0dac1de82ef1da2077428e81fd00ee30ec271883c823302541b581191da2157208cc09506d63a841f48396820b08bc04ac2ef020a025419882ef020a0254022836b1d7623bc2ae40958a021c741b580131cd63ab40b580950e5a04647cb8226823301141b583bd1dea24cc151828900ee271461e8687185e2ab46154105859a0bbc022850106d60ef413e81051cd6020408ac07706ce0ef423a883d0bf20932082c2cd04fa0bbc28081050486155c23a4105859a1c7475d824905de01140e489c9020a0af410789d4820b39e408280e708660aa2082c36707c903f61db803c815f3bd405740f19b3a1e1c6ca40d997962f4c22789b681370f8c1b5802f01b22b24078836301360f4c008815705c6041410040f186d60fa206cc0d9005e055a06cc36b00220fa417482df005e18041b1859f07a60f6c082814306263b9c2928b7d039a045421c851f07160b9c11c80ef10650346013871e813308f404c86888007000c7ce40bb80061ba2059cca7074636d2051c2cb093e074410e816280df03dc096406b8d0617345bf4055808a1daa027c04504dd010600f814a805f00bc24586010b2a075a017c36b07d2180402f85a30d2615dc017820b01e20432017c60106d6015477a82950b461a4c2bb83e902de0822001c0031596000c01780a300820a7c4e84041809e000c5048b0700de010457d806b16020e8c29e406b800600bc1d685390146167c03589450165028e0018b0700de01ac01780bb16020edc0a289d100822bec05180b3800e02ca05dc00315562c1c037804f141208fc4e883a313b502ce57a833d161501be001894080830e7462d87228007000c0208ad714f201bc50a848904f22532037c003008229e40378b1301662cdc4a682b10c121bb41348b30816700bc24789ac80df000c0208ad7005e0cf459b826306762caa020c04112760ac40378ae90c121bb4535826915c501be1808a6a8083010401780b301a22564350861f0c9601bc2dd8abf053a2882059c041005e25640598abf053a28840f68a84816725640fb8a8480df01ac16c82028083013c4f986a10c9600bc037804112460a7c249893480df013c4f986090d1e1a84325802f075a01ac39189d700de26bc1d18a1b000e028c507833d144901be4f986a10c96275c027802f075a01ac0a280bb14360d1c19d8a25141e0954133404f854600ba020c02f075a01ac48e806f0746254c00380a3128e0cf44af40038006010402789ca808302cc44386b50cde000c02040b3800601ac02789cb0732052456e404f800625cc05986b50cde0106158893a8007000c1ca839d07260dbc02080d90165010603585d3029e05542e5811900520ac402186a10c12187c32586ed0272049c4e089df032e010401c89af03ea28dc1c2826b009d0106222806b085e10a40208211027603f413b88b4827700bc2a4842b029e172c21488b707aa0f4c40883ed121903f6196813f064604ec03380fc80831114017842d085215041b18041120e27ac26e8908824f049c035413980d62794093c145005e0a4c54c411980d624740a289528007000c347860901a1000e215842d01b20ddc1ba800308a20c4206cc6b50cde0342035c119088a01ac06c8349047e277c09380d9168601bc580412781b200bc09383a316022d0c4f986a10c3e192c4a9853515720a744eb8a1a824f08fc06c806b0692277a08cc12702d20c5c08c412782320c5c0938429085610b448283cf0849049e08c83630586108408c8363080e01ac06c83f3069608fc06c802f0a92174c2e885cb085227ac5858cb300de23fc48085170df616e208cc23f01b201ac217842b085223e4184834b02320fcc21088f5024e32cc4f54127827201aa08cc42f085210ac47c8127047e01ac08c82d306d90c262158429085e23e406c806b005e0cfc1a58309164210841698040862f0d8c274430981b201ac19f8349162d0b0e06c806b067e0d2c2748b20854b24fc19a4277805e1524217814f0b9610a41ea83d3101e0fb447d423f854a00ba0b4c0d900d60d2c1a48b48828f0edc01f894481b301ac5658ae313e61a7435180d915a218243768497127604e425e8ae8827300bc24584c305a6139a06cc02f06560d14528862115d1) (q (ReplayFast.packedGroup 6 0x22439287270e2a19741f0831507ba234c476854f10d6025c01d87cb00ee138c11d819907aa236c2b58f6b0b1607cc1058836812f0f841ee88d3059a0b7417488bd11da22b447585ad0a9e15b404b854f01ba0f8454f810f0825025e203841280df1fdc0fd81ef173501865b68b7516d2028c5b0401180de0a54074803906d6211c008800b0edd00461b5803900fe018400983e9024a03d40378525052a05fc008846508ba0e0c1048ea0802300e41b5801307d201fc030817f024a06cc0378b7d002203d412180e9108e050c15181490a3e025c1c883bf11a6064c41a406f813600e41b580130a463bd450389810b660fa403f81bb024a0184080817f036601bc2c04101891a0dac0088ef5052a03a40a1800b1b06001c1518d91086e35d4140810c81d30d9c1b5803900fe018400983e9024a03d457980110baa0114423809b02860a5412d818b022e002c0bf812d036603a43d8852710ce1b6436a856b0d861aac13983c3140e0dbc0808b7d0cea1cfa08bc021034a0a541b5803900fe01841f480f515e600442ea884708b6148c2d98343037616fc0b782c1040103d61b5805d0072211c0a4813d02860a5428084fd04e6002c1c340d181ea046a01ac03501a1036e0b580da822b0f4414d40db82b6036a088c48b09d6097449f41058d0e30b2081cbdf067e2f92076c10106d9039e0d08dbc81c308546cd40d98a0213f427f8491016103560e180450e26123427584c30a6d02e6022886f004202e42868087047a017416d829507ea17cc02288570fda00840ea80450a5221ac13880d51c662a5c33340d59c12215a05dc2af001e28ac30840b9810e02be01080af05ce0942057c18b00420b9416d8295049613bc053c04510ad021e01082ff00ba00842c68087008a03544ae8eff03060d9430980af014e29c2057c05d1dfe00842c6808706ca184c02280d512ba060c22d8a46810f0f6c010808705ce1afa043c02100ba060404889e1037e0abc54a82fb017e08f404381490472045c01f40ad803628f2051c5891559025e1c98ba11d92050204ac0350cbd00c6019803116b5024e2d0860480e71dec12b406d8f4e0b443e7405583e23642003ccad196e326c039800719722dec0368bf9013e07ec19f8cb109860c3402a871b008632ba02ac055000e32e41c9826d09c901ce0368bf916f6143464d809f03f61d84657406d82920152003c66316f632dc00386910d36326c1348cae80ab01545fc8cb5069232b202accb5195a01546568cb509d20d8c5a3833b196101561a38cb8800f12041888007072607a4656834b067a0d1c5fc8cb1196a019c4be8aaf007e32bc5bd8cb71936144c19383530549001e2a48393195a13943a9834b067a2fe40038cb0809f3eb40544021808a00841b5886d009e011402a83df10d50156022809500420dac28a843501c2092402e817b1a2e1b6433d80550126215c04b81c900e628ac0364093808a013c010843503563e2431a4073804210d41b58515114a038202ac045102e00840c181f903ee2fbc26e804a809f0084022831b008a205c022805d00420dac28a80950126025c21a80e1049200ec02a82ef009e062c12d817b0952136c0398866812b035401040938042013c0c584350356011412d80839c66215a027c36900430084022808310d61ec443885f9102e25b4300805d0a4a26041f187ed009a002c55488670aea013a010c96d008a18e402288710042024c3f6804510de025434f82f4812b01143d8817d0f7a1a7c42b4093808a21bc0108871102e0b540418ee310d5020e1b3896c804300841ee818e80970114438402192da0d9c02282ef031e143401087a31042208c40e87e10096171a010c96d0042148c0c78363008a0bbc041803d853200f2041ca35010607ec22780d90f122daa041cdfd05e61cd412f4021831e039c4b68363008a0bbc768805d0a4a0fd44c08a0717ae0f3c086804f0bc2160415582bf102e02bc51a85dd14c2051c1d58021010607ec5404083977a2dec3a3862a809f25b402e83f50a4a281c02a8045037611cc246838e805707541898ee7039a03ba005c005012a020c00587430126096c125887110be16b42fa884d0146219c015804e8147002c08182cd1cf2025404180a30126096c002824b015a01244358e590dae1c2c36c86bd1f2e21c442f85ad079e21940bc854f082e0dbc105853b07520a3c085840d02c102b61b18523000a0b3404a808300161d0c049825b049621c442f85ad0bea213400e88630056219c4b48e79038a243c0ba402b89f20bf42b5802b0175024e00287ed059a0254041800b0e86001410481ab10de213401586650b0a013e1b1886280571b7472c8638800b020c00580a30e860114002802b01da013c343822d0efa3f542ae404f808a028c002802b01da024c166800b01062df43a1836b1f5a082410581c5034606941508847055a044413f81491742179c08580b90b0e16246cf402b81460114002808300160aac082802b02860ab402281d5059a082c5dd82890216009405b80ad019618b434082d6805701140518105000a020c00587431e3a0754343804f05420a2415680b7005602b45dd810b019618b430b85e51b450416041800b01461d0c78e8005008a0aac2c481050d0e0a1c1508289055a35f401580ad152619cc5db863107f9041602280050b12) (ReplayFast.packedGroup 6 0xdea00bc01707ba002a007c05f021a001429085230e9a003c0eb849f041600440ea850d06ce098c4c084eb098614dc57e855508f2162422686f30de21a5437b801707260f3c1dc83db1f42158c2c08af902ea35da00bc5e106d6004c427801f01b6006400b82070015003e002805f041600443a689ad13a90036064800a800b00bc24680110352003c002802100be24cc29b8afd03fa2ec41108b66800b00bc24681a9001a004402f810d1302281c4a881cf03a208a406b8817000a03d2017c02100be148413e802f04c604441c98089026d00be02f827d0042148408681ab06d60d9c017881d10321e8c044817d010a10f436a86db1d3213b42c282f9102a01d45eb85370076002a017c05f04fa00bc1b587a6805f0d9c02f827d00420dac020883f00ee021401780a10f52011c3f3402f80ee022401084d30c4a13b435386db06a20d3c18f804f005e026441d404f81e2175c10c8c388083017c13e80210a42134c0be808900ee10f41c486d70db6196c27682f9010239ac10682368077281c4de84ba803f17641e38216801325a41c68f551d810006087836500120004067804505fe045a004c001019e0bfc40b4001809e060c000801f019e002401d807b00fa029201dc03b01161c0a00fc0cf0076060c000800906d621b40c08369152a05641f58091011a023c020801f010e092c1a0893907e6008410581290dc9021e08c87ed109a12c44384009937e1d22000c045009e033c0c08009015221040ee82a105460b1408580e303c2027400080cc801301140278087177236740a18149194e05b405980090d2e1c8c6dc408786d60622027c04f008a0402027c08700f604040c1804b06d621b426e8369031610646fc80750076092c0bd84410dae1a9c1a7804f1ac606345e98deb005204d401080cf030202741b280fb09ea282c3e68d4d04160c940ed86e51bde02ac0604087809e2a54048836b01aa21b41b4803b109a1fb40c1836514e20c7c435817b1a2e1bac431404f830606540c080e50412013c0488087148e06fc6c78d83016a0bec2408007015602fc2b889d8809f060402740e583060084067811f1b1d033e0ea80e50042033c080c36b030604046c740e5852e017c14c80e501170dac0818045009621b426e836b06d2040c0c58b450076092c0bd84430dae1a9c36a86ab00420b9c0ea8087008a21b402581830b0602741b283db07a603ec0c78f130a6204840918305092e046c0458bdd084a218423d8fa50d36086c5d5818d0b4e19e208dc3070235048e04380450a21046e6f58e070216072c08d8cc682430c3c5ee802306a1040e0c18583013a043c5dc8d9d0052040a087c36b0201040e6dc8bb91b42078c2c981cb1a0e043c14a8102823f0dac0f5411b8ed20a9c167411990d623b444881511179045e1b48358821f043c6dc81fd1771043e0fc81f717dd040e6fe8bd303f6363a080c189163d01be0378f8481f7011443140ef81de071a078cc3b00be0412077c5890a39032e6178c5f0a263182064c0dd0f8903166af8c270696358a05bc70d0bba130c24d80210e9a13aa018c0311909026618a8651106d0156738809880a3320c0fa8ca48067015c74b849c801318cc0668033086201540658009073a187c0288bc1019237540fd8d7880a3187c32580330c6610c407880cd07260e740658009015601541d380b7054603bc31980cd072600cc06580ab074e10c402a80b70c96031430f80f1073a002402882a301f604042cf827c82030e4c29c83b10eda152c1e383f7128a054c0818471025e09d417581008207142c09781de80a300cc5e180510206344414e8dbf03ee35ea081c9d71bad04060b88a7081df03bc07dc5bb02010156146864b0c6603341448033074e187c02a8a33173a34a420085e480ab18cc0668289074e0114684864b0c66033414183a7008a16ec02a8bba818b192c0ea85bb006618cc06580ab001203341ce839301e210c430f80c501f60406019805117322e5c5ca847b0762152c1e08b91092e0c7430486ed095a198415a40fb8c3e18cc0668033086203c4065800903aa0314055839d0726123c02882911782152c1e98a3a819301445e040c5874e02dc1d3839300660324028874517da0314081814916e903c61d180cc80af20d41e680f080a712dc166820b10ca015c01d87c700ee219402988d50022235c02282a30d0d014e46c805301f6040446940fb90ca137c286805700761c3c32787c680a7219446c84df11ae143402b803b0e1e1f1c2e7810111a6014c36b86db0e161bfc28c858901f614ea080c3e100ad017e0c1805e81f3144c022886c81eb035440b40f39b1e360c076c3471b1503467a28f668147117c43b845f09ba21ea04bc46313790226044841b10790226419883d08320f5c41b404787c221ac04b820d07c2011c41b80dd011201d447688bd0fca3aec23484cd05ca12ec76680f301f209ec08f88e0812f05fc1f08047106e0374170808900760b9425d80d11d9a03cc10580110dca08241b680ed1d5a0482023c3e107c623ac044803b11da0754010886b012e004413e805f09c601bc023409791da0754010886b11d213a425484df1b7102261f083dd11a6037445e88ed012e2a7c470810f01121a2c1f783d511b502262d6872901120f8c475409787c6101c1f088ed117a16b41ee88d311d6))) (q (q (ReplayFast.packedGroup 6 0x12742228da100f6010c1a987010d42187c1508ca70ece14d414e8d8e801b050c1518766800300146ce824706a601ec222849d00720002005c353042a3682002c005001a0084008800b0ab9004600880150532012a00ac015001a205c008801705be00aa00bc36700ca00340108011059a005440b886f010e1fb4026804f10d50046006810d01b201a40068021002a002c00286010022222200ac015003201f200ac00d0032005400d828905460a8400580d5000a005c00e8077006603bc41d401d801a02a434f806c802f002c00282cf002e00740c880231ae208b471f4023886e00d40858bc4803b2dc408581b68037002c002884080330054002800b15bd00561b186128017000c0054011801a0bbc02082f48017005400880050016360c6c7814901d9005600a80dd1d9a0034020817f030e043200ac50114560034039877b1d6e080404b821e80230084006c015041600440064015800600360068063002a0d9c02d8018802b0064006806300ce005403f8019001a08f40ea80050a1a29c41b18613018a006c6f58c47013e089200dc005003229c405b800d06c6006c1f98613018a01fc01181d50a1a0c0c3348029003a31246298c4d092e17ac37686f30c122c3434a8fab06e60c4200ec029000a19a401181d50a1a0d2c04f8ba91bdd006600c800d000a0d8c00e86130e6607fc444800d06c600743098733003207fc75b816b0976002a00ec0050ab9006600c820504160b340068e8d00c60d9c002836302ee157424e80ad10de21ac043885710e205f43de842110c90066105800d00c60d9c02d4015808a004c381400d802a0c7c006801d000a0a54102859d03560d8c426807110c50056002801d0ab9003600e80050aba005430083630416082400e8053015a0164005800d01be03741f982a30031014e00e8052802b0d8c104801d00c201a4058801502de014e02c80410015007600e80c100a5007600e8367052a0b6c10281ab0077011412d818b010601d200ec005003a29c4009800a803b004c0058209063e0d9c105801300ca007403485f30316110c36a86ab04b601d431f81a3034a011401d806106c609640e2808d016e17241db83ab05920214197873e80b300144444047808e201a011c08100060d8c0028023008a023c309825f1b71008e0408005004631ec0cd825f18be0d9c02c8295182d016604080fd03aa143c21283f318e20e6c14c8c7c80470d8c00280230c260a12011c0230696381404081d50a1a2f6c6b3804300b207fc6cd840f1a9d01660ea80050ed234840da809f1b35008e0028d6f00b207540028bef1c4e105401180790c320912040c363000a04340d58081050a024418f8613002612ec047886302d601c475b884c8123001400582f2811f001428e40818022082a03fc07f001e2f4a03fc07f17960d1c0a48bce80ff134c3a7402b8c0200aa03ec00502ad01d6009824a80cf3cfc0334069800a1492033c0051dcd018e0028ac880c300145be405b802602e2015c005005501460fa82b680970f7406e82e505d20a5408382830026003c2f3800301ce012c41d883d0a9e20ca025c22b04461ae40284035874e161a009c01305ca0082009c0350042075402e8045020e004c00283dd06c6082c20880e91cd60374309828514e20bc416382a3017a063c04384030f26027c2c483a71d7e315a009c0350042104406e820b03463b141ea83dd07c60174022817f002602442b78087145606bc0f285a88093108c433403d81d6028201ac09d00420374766817f041603a40a58209008234cc2bf804503460a8c357808f03720f740c785a9010d00ce0fe806080630fcc0d883b308d20f2419b8130805f025401a80308007017c01780330006026c02440038066026c017804500be00f400e85250be60b9416d87ed0172096c0c588571cb215b471986d510be21c44268241000500f6010802e806700bc010802f008a05240a1813d059a02ac02e804b013a21b405784dd017601fc01c8e8d014e0b9c12d856d049e0f5c048402f805e00f402d802f06c6017c1b38f97026605240a1813d00ea0a645d0807d00ae00cc033833308d2079c06985f3010202d4469405b805e017c1ea836306ce04cc0a48143027a0f74089829900c6015c199838d046100be02f814900b6050c14c8ba1050600ba02dc14900be0f5c049807b0532015c0a18149077e0f741e7813d155e0d7410080bf00b60fe408482bb01560f2a017c0a300d10006000802e815f0004057401380261282060c013075d02d6000824c80cb000403240b3802604aa036c00100d902ae00083e8815300041de40a58002211a050c01304c102760008c0a8133004c2d8409180021c3a047c0130c45023600980fe811700041c0407f800201fa043c0010f610216009847280fb00043e3407b80020db2009c0010025014e0028542809f396436d84ed01a1010607b84ba807700147cb402f908e015a00fce0101f237fa00cc67100a5005e64a8c05045a336a007c4e9000b0d8c02f85210a4600141058011001e0d9c00b800d016d005e02f810d0e9a075c2f0856506d6101c02281ab130213ac2618017022a00641ed83e30bd2213c032836f0fda217442b82b30cfa1b74363843d084621f200cc05f0e9a26040eb849f080e01142c081bd0582062c12d84bb0bfa10ec1f286d50842) (ReplayFast.packedGroup 5 0x1941e983db0416068c104801900361a4c00680430072021c432886b1a2e1b6436180190016007c053886706e2108c434836f016602942d4401f80160064338836f0092215a006c3df0032006c013808680030a0c000800d006a10dc017401d800e00746c8801f1b05005e0188016804708f40114033847a00ca004c009002d01161fd801680871d0c00b4041847a022a01cc1bf002d00de0e080168003000467e40358002320a017c00119f100760008cfa801b000468440039cd6005a000c015006a000c02f80110001000e0058003003a003401b834b00320a6401c400d803a00345ed401d85320754017801d00820d2c26b8b7480830d2c5b0401d805e00745d8402f853207540cc802f0e32003417b834b17fa135c633400d8332075401787190c861824020834d0032017c00d8011001a0762020c01900be032c00d4039967631f201bc05f0672331201ac199041500b66c88d75000e10dc6c14027804221aa011c0270032005c00a83e105ca021c0238021835a00b200bc0191099002e00580210d7e004600b80090045002e1508011052e09f4105800b0112340a005c2a1001e00040a2800b105500ce00b8000801300241ef83d1001e1124222836101861274309802100ba094c61281c1037a11a42c081e6801300540b9801907ae0f841ef8033002a05240a1823900061d4c381811d037a0022019c3d70032219200ac00f00420052018c73900a900b613284f70cca3cc4390402b800e37ac1d38e00805300643818743002d009e00d8019801e011400c8000802b000400c8014803f10dc1448d74800b001400f4023800a02ba00ec00501f1006e002886c803300140c44017800a027200ac005163d004600a8145001e004402b4015801e002e0058001002a068414f8001033209f449486430c1200041a5849d001a2ec200ac015005a0004241819916ce084c61c819d185e0bdc6184015800a0664000823504260054185829f0416194a00ac005000208d40cc8213005a152414b8105041620e426f819f05161d62005c00b00ae002c24e8011806e0292005c00b176200040a28c2f1cf6190c304800d800a111403d8d9306a60382005c00b028a002c0068011073600041a5855d006230d2008c005000223542708796801b0ee4005c143093900065dc8001000a341c013806f1b72002c61d849d088a01ec6d08353042a0ae435080770789002e037800b052e051410580891b69002e6dc801117720034001800a80230044000c001177100466538bb91b1e042c6838db900a23682005c0050c86182424e8445001601ea006c0011a0e275c6dc40019b7200140008d9d001a)) (q (ReplayFast.packedGroup 3 0x4c04382e504160f54005801900360a8c4328a5f10d6007c79c8ef68003000400880028003000c14c829500160002001c20b0546003400c801b00060024020800f088a03ca001c00d0006082c005820903560014021803b00160a2401640058032006c020801c8007002c003807f004a082c0d181a5041207542c1800f07b60f4c00282910ab2008401b8017007a00fc0018045013205940b580c68043006400d8b1d006500160038019003600840c7800500560e9c2898de8804336346c88d830afa0ca2006c20b034a002c00c801b001a00a404387030086008443583d710ca111439884d100d5003610582a307be) (ReplayFast.packedGroup 0 0x5400083dd07c2006408380230086))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25583 : (runProg 6 (evenMask 217) (s25583,get4 s25583 0) p25583).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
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
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h38 h78 h86 h88 h90 h94 h100 h102 h104 h108
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u94 (R u90 (R u78 Z1532 78) 90) 94)
  have u96 := (R u94 (R u90 (R u78 Z1538 78) 90) 94)
  have u126 := (R u94 (R u90 (R u78 Z1545 78) 90) 94)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25583 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5005 u32 32) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1017 u68 68) u88 88),(R Z6194 u98 98),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z2344,Z6895,Z2344,Z2344⟩,⟨(R u127 Z3295 127),Z7687,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z300,(R (R Z5432 u32 32) u96 96),Z300,Z300⟩,⟨(R Z1287 u93 93),(R Z6388 u88 88),(R Z1287 u93 93),(R Z1287 u93 93)⟩,⟨(R u49 Z2547 49),Z7038,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3582⟩,⟨⟨(R u79 Z556 79),(R Z5849 u126 126),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6587 u99 99),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z2841 127),(R Z7207 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3830⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z6056,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z2115,(R Z6744 u68 68),Z2115,Z2115⟩,⟨Z3068,(R Z7500 u88 88),Z3068,Z3068⟩,(R (R Z4524 u32 32) u96 96)⟩⟩,⟨⟨⟨Z35,(R Z5206 u86 86),Z35,Z35⟩,⟨(R Z1075 u93 93),(R Z6223 u116 116),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u78 Z2381 78),(R Z6929 u116 116),(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨Z3375,(R Z7768 u98 98),Z3375,Z3375⟩⟩,⟨⟨(R Z377 u40 40),(R (R (R Z5587 u32 32) u93 93) u96 96),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u94 (R u90 Z1331 90) 94),Z6448,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R (R Z2645 u99 99) u116 116),(R Z7089 u88 88),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,Z3651⟩,⟨⟨(R Z643 u14 14),(R Z5962 u68 68),(R Z643 u14 14),(R Z643 u14 14)⟩,⟨(R u38 Z1873 38),Z6623,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u104 Z2888 104),(R (R Z7254 u98 98) u116 116),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3874⟩,⟨⟨(R Z889 u26 26),(R Z6092 u116 116),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2153,(R Z6767 u68 68),Z2153,Z2153⟩,⟨(R u108 Z3116 108),(R (R Z7537 u88 88) u99 99),(R u108 Z3116 108),(R u108 Z3116 108)⟩,Z4744⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5296,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1136,(R Z6282 u116 116),Z1136,Z1136⟩,⟨(R Z2478 u40 40),(R Z6968 u116 116),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3467⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5661 u32 32) u93 93) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1387,Z6486,Z1387,Z1387⟩,⟨(R u113 Z2731 113),(R Z7131 u98 98),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3718⟩,⟨⟨(R u94 (R u78 Z713 78) 94),(R (R Z5995 u68 68) u99 99),(R u94 (R u78 Z713 78) 94),(R u94 (R u78 Z713 78) 94)⟩,⟨(R u38 Z1932 38),(R Z6690 u116 116),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2955 113),(R Z7307 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R (R Z4008 u32 32) u96 96)⟩,⟨⟨Z950,Z6119,Z950,Z950⟩,⟨Z2189,(R Z6812 u68 68),Z2189,Z2189⟩,⟨(R Z3202 u30 30),(R Z7575 u116 116),(R Z3202 u30 30),(R Z3202 u30 30)⟩,Z4831⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5356 u86 86) u93 93),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1188,Z6348,Z1188,Z1188⟩,⟨(R u113 Z2529 113),(R Z6999 u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3536⟩,⟨⟨(R u90 Z499 90),(R (R Z5743 u32 32) u96 96),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1428,(R (R Z6558 u98 98) u116 116),Z1428,Z1428⟩,⟨(R u38 Z2769 38),(R Z7174 u88 88),(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3764⟩,⟨⟨(R u79 Z746 79),(R Z6024 u68 68),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z6713 u68 68),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u90 Z3011 90),Z7426,(R u90 Z3011 90),(R u90 Z3011 90)⟩,Z4246⟩,⟨⟨Z976,Z6156,Z976,Z976⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z6859 u68 68),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u127 Z3253 127),(R (R Z7643 u98 98) u99 99),(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R Z4921 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5009 u32 32) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),(R Z6199 u99 99),(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨Z2349,Z6900,Z2349,Z2349⟩,⟨Z3318,(R Z7744 u98 98),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z5456 u32 32) u96 96),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R Z6398 u88 88),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R u49 Z2551 49),Z7047,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3594⟩,⟨⟨Z567,(R Z5859 u126 126),Z567,Z567⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6594 u99 99),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2852 127),(R Z7214 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3843⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6066 u99 99),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2130,(R Z6749 u68 68),Z2130,Z2130⟩,⟨Z3086,(R Z7506 u88 88),Z3086,Z3086⟩,(R (R Z4530 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5214,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1082,Z6232,Z1082,Z1082⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6944,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3399,(R Z7796 u99 99),Z3399,Z3399⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R (R Z5602 u32 32) u96 96),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R u90 Z1338 90),(R Z6458 u99 99),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2665,(R Z7094 u88 88),Z2665,Z2665⟩,Z3677⟩,⟨⟨(R u79 Z657 79),(R Z5970 u68 68),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1887,Z6628,Z1887,Z1887⟩,⟨(R u49 Z2917 49),(R Z7264 u99 99),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3878⟩,⟨⟨(R Z913 u86 86),Z6099,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z2159 u44 44),(R (R Z6783 u68 68) u98 98),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3126 63),(R Z7544 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩,Z4780⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5314 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1167,(R Z6294 u88 88),Z1167,Z1167⟩,⟨(R u108 (R u104 Z2497 104) 108),(R Z6973 u99 99),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,Z3495⟩,⟨⟨Z459,(R (R Z5728 u32 32) u96 96),Z459,Z459⟩,⟨Z1392,(R (R Z6534 u98 98) u99 99),Z1392,Z1392⟩,⟨(R u113 Z2739 113),(R Z7136 u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3724⟩,⟨⟨(R u94 (R u78 Z717 78) 94),(R Z6000 u68 68),(R u94 (R u78 Z717 78) 94),(R u94 (R u78 Z717 78) 94)⟩,⟨(R u38 Z1942 38),Z6695,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2965,Z7335,Z2965,Z2965⟩,(R Z4190 u86 86)⟩,⟨⟨Z961,(R Z6130 u98 98),Z961,Z961⟩,⟨(R u108 Z2219 108),(R Z6817 u68 68),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3234 63),(R Z7591 u98 98),(R u63 Z3234 63),(R u63 Z3234 63)⟩,(R (R Z4854 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R Z5368 u32 32) u86 86) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1195,(R (R Z6362 u88 88) u98 98),Z1195,Z1195⟩,⟨(R u113 Z2534 113),Z7012,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3546⟩,⟨⟨Z512,(R (R Z5747 u32 32) u96 96),Z512,Z512⟩,⟨(R u90 Z1436 90),(R Z6563 u98 98),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R (R (R Z2803 u86 86) u102 102) u126 126),(R Z7188 u88 88),(R (R (R Z2803 u86 86) u102 102) u126 126),(R (R (R Z2803 u86 86) u102 102) u126 126)⟩,Z3773⟩,⟨⟨(R u79 Z750 79),Z6030,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z6718 u68 68),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u63 Z3023 63),(R Z7451 u98 98),(R u63 Z3023 63),(R u63 Z3023 63)⟩,(R (R (R Z4269 u32 32) u86 86) u96 96)⟩,⟨⟨Z980,Z6162,Z980,Z980⟩,⟨Z2300,(R (R Z6878 u68 68) u116 116),Z2300,Z2300⟩,⟨(R u127 Z3258 127),(R (R Z7649 u98 98) u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩,Z4934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5047,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1031,Z6204,Z1031,Z1031⟩,⟨Z2354,(R Z6907 u98 98),Z2354,Z2354⟩,⟨Z3325,(R Z7755 u98 98),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z5460 u32 32) u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1323 90),(R Z6414 u99 99),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R (R Z2593 u98 98) u116 116),Z7052,(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,Z3633⟩,⟨⟨(R u108 Z595 108),(R Z5918 u99 99),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1736 u36 36),(R Z6600 u99 99),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2866,Z7223,Z2866,Z2866⟩,Z3858⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z6072,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2135,(R (R Z6755 u68 68) u99 99),Z2135,Z2135⟩,⟨(R Z3096 u44 44),(R Z7511 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R (R Z4542 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5260 u32 32) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1089,Z6246,Z1089,Z1089⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6950 u88 88) u99 99),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3418,Z7817,Z3418,Z3418⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z5606 u32 32) u96 96),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1364,Z6464,Z1364,Z1364⟩,⟨(R Z2672 u36 36),Z7110,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3686⟩,⟨⟨(R u78 Z704 78),(R Z5980 u68 68),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R Z1918 u102 102),(R Z6663 u116 116),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2930 49),Z7271,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3883⟩,⟨⟨Z926,Z6104,Z926,Z926⟩,⟨Z2168,(R (R (R Z6796 u68 68) u88 88) u98 98),Z2168,Z2168⟩,⟨(R u127 Z3162 127),(R Z7556 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R (R (R Z4788 u32 32) u86 86) u96 96)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z5323 u86 86),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1176 u88 88),(R Z6311 u98 98),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u49 Z2511 49),(R Z6979 u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3503⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z5733 u32 32) u96 96),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1403,(R Z6539 u98 98),Z1403,Z1403⟩,⟨Z2750,Z7159,Z2750,Z2750⟩,Z3742⟩,⟨⟨(R u15 Z732 15),(R Z6014 u68 68),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R u38 Z1950 38) u40 40),Z6700,(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨Z2979,(R Z7399 u88 88),Z2979,Z2979⟩,(R (R Z4211 u32 32) u96 96)⟩,⟨⟨Z967,(R Z6135 u99 99),Z967,Z967⟩,⟨(R u108 (R u100 Z2273 100) 108),(R (R Z6826 u68 68) u116 116),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u63 Z3239 63),(R Z7604 u99 99),(R u63 Z3239 63),(R u63 Z3239 63)⟩,(R (R (R Z4858 u32 32) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R (R (R Z5372 u32 32) u86 86) u96 96) u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1204 u32 32),(R (R Z6368 u88 88) u99 99),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u113 Z2538 113),(R Z7024 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3559⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5751 u32 32) u96 96) u126 126),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1469 u30 30),(R Z6568 u98 98),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u63 Z2808 63),Z7198,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3797⟩,⟨⟨(R u79 Z754 79),Z6036,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2084,(R (R Z6728 u68 68) u116 116),Z2084,Z2084⟩,⟨(R u127 Z3045 127),(R Z7487 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4302 u86 86)⟩,⟨⟨Z984,Z6168,Z984,Z984⟩,⟨Z2319,(R (R Z6882 u68 68) u116 116),Z2319,Z2319⟩,⟨(R u127 Z3263 127),Z7663,(R u127 Z3263 127),(R u127 Z3263 127)⟩,(R Z4949 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5200 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1065,Z6218,Z1065,Z1065⟩,⟨(R u38 Z2362 38),Z6915,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3353,(R Z7764 u98 98),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z346 79),Z5491,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u94 (R u90 Z1327 90) 94),Z6435,(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R u49 Z2598 49),(R Z7082 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3642⟩,⟨⟨(R u108 Z610 108),(R Z5956 u68 68),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1787 u36 36),Z6616,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2882 u40 40),(R (R Z7248 u98 98) u99 99),(R Z2882 u40 40),(R Z2882 u40 40)⟩,Z3863⟩,⟨⟨Z864,Z6087,Z864,Z864⟩,⟨Z2143,(R (R Z6761 u68 68) u116 116),Z2143,Z2143⟩,⟨(R u108 Z3107 108),(R (R Z7527 u88 88) u98 98),(R u108 Z3107 108),(R u108 Z3107 108)⟩,(R (R (R Z4550 u32 32) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5265 u32 32) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1101 u30 30),Z6262,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2454,(R (R Z6956 u88 88) u116 116),Z2454,Z2454⟩,⟨Z3437,(R Z7849 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5656 u32 32) u93 93) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1376,Z6479,Z1376,Z1376⟩,⟨(R u49 Z2707 49),Z7116,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3704⟩,⟨⟨(R u94 (R u78 Z709 78) 94),(R (R Z5990 u68 68) u98 98),(R u94 (R u78 Z709 78) 94),(R u94 (R u78 Z709 78) 94)⟩,⟨Z1923,Z6668,Z1923,Z1923⟩,⟨(R u113 Z2946 113),(R Z7290 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R Z3987 u86 86)⟩,⟨⟨Z940,(R Z6114 u88 88),Z940,Z940⟩,⟨(R u108 Z2175 108),(R (R Z6804 u68 68) u88 88),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3198,(R (R Z7564 u88 88) u116 116),Z3198,Z3198⟩,(R Z4797 u86 86)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5344 u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1181,Z6334,Z1181,Z1181⟩,⟨(R u113 Z2525 113),(R Z6993 u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3525⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R (R Z5737 u32 32) u96 96) u126 126),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R (R Z1420 u26 26) u32 32),(R Z6548 u98 98),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R u38 Z2761 38),Z7169,(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3760⟩,⟨⟨(R u79 Z742 79),(R (R Z6019 u68 68) u116 116),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2002 u40 40),(R Z6706 u116 116),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u90 Z2995 90),(R Z7409 u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z4230⟩,⟨⟨Z972,Z6146,Z972,Z972⟩,⟨(R u108 Z2280 108),(R (R Z6844 u68 68) u98 98),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u127 Z3249 127),Z7629,(R u127 Z3249 127),(R u127 Z3249 127)⟩,Z4887⟩⟩,⟨⟨⟨(R Z268 u14 14),(R Z5401 u86 86),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1259 u26 26),(R Z6379 u88 88),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u49 Z2543 49),Z7033,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3574⟩,⟨⟨(R u79 Z545 79),Z5828,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6578 u99 99),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 Z2826 63),(R Z7202 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3826⟩,⟨⟨(R u15 Z763 15),(R Z6048 u88 88),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2107,(R (R Z6734 u68 68) u88 88),Z2107,Z2107⟩,⟨(R u127 Z3056 127),(R Z7495 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4428 u32 32) u96 96)⟩,⟨⟨Z988,Z6182,Z988,Z988⟩,⟨Z2329,Z6889,Z2329,Z2329⟩,⟨(R u63 Z3267 63),Z7683,(R u63 Z3267 63),(R u63 Z3267 63)⟩,(R (R Z4980 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5006 u32 32) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z6195 u98 98),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2345,Z6897,Z2345,Z2345⟩,⟨(R u127 Z3298 127),(R (R Z7737 u98 98) u99 99),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z308 15),Z5436,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R (R Z6390 u88 88) u116 116),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u49 Z2548 49),(R Z7039 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3585⟩,⟨⟨(R u79 Z557 79),(R Z5851 u126 126),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6588 u99 99),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2846 127),(R Z7211 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3831⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R Z6062 u98 98),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z2116,(R Z6746 u68 68),Z2116,Z2116⟩,⟨Z3071,(R (R Z7502 u88 88) u98 98),Z3071,Z3071⟩,(R (R Z4525 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5207 u86 86) u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1077,Z6226,Z1077,Z1077⟩,⟨(R u78 Z2387 78),Z6930,(R u78 Z2387 78),(R u78 Z2387 78)⟩,⟨Z3392,(R Z7792 u99 99),Z3392,Z3392⟩⟩,⟨⟨(R Z378 u40 40),(R Z5591 u93 93),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u94 (R u90 Z1332 90) 94),(R Z6454 u98 98),(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨Z2652,(R Z7091 u88 88),Z2652,Z2652⟩,Z3665⟩,⟨⟨(R u79 (R u78 Z645 78) 79),(R Z5963 u68 68),(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨(R u38 Z1874 38),Z6624,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u104 Z2899 104),(R Z7255 u98 98),(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3875⟩,⟨⟨(R u90 Z904 90),Z6095,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z2154,(R (R Z6776 u68 68) u116 116),Z2154,Z2154⟩,⟨(R Z3119 u116 116),(R (R Z7538 u88 88) u99 99),(R Z3119 u116 116),(R Z3119 u116 116)⟩,(R Z4768 u86 86)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5304,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1153,Z6286,Z1153,Z1153⟩,⟨(R (R Z2479 u40 40) u44 44),Z6969,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3488⟩,⟨⟨(R u65 Z450 65),(R Z5690 u93 93),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1388,Z6487,Z1388,Z1388⟩,⟨(R u113 Z2732 113),(R Z7133 u98 98),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3719⟩,⟨⟨(R u94 (R u78 Z714 78) 94),(R (R Z5996 u68 68) u99 99),(R u94 (R u78 Z714 78) 94),(R u94 (R u78 Z714 78) 94)⟩,⟨(R u38 Z1933 38),(R Z6691 u116 116),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2956 113),(R Z7308 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4058 u86 86)⟩,⟨⟨Z951,Z6120,Z951,Z951⟩,⟨(R Z2212 u44 44),(R Z6814 u68 68),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3203 u30 30),Z7577,(R Z3203 u30 30),(R Z3203 u30 30)⟩,(R (R (R Z4838 u32 32) u93 93) u96 96)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R (R Z5365 u32 32) u86 86) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1189,(R Z6350 u88 88),Z1189,Z1189⟩,⟨(R u113 Z2530 113),(R Z7000 u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3540⟩,⟨⟨(R u90 Z501 90),(R (R Z5744 u32 32) u96 96),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1429,(R (R Z6559 u98 98) u116 116),Z1429,Z1429⟩,⟨(R u38 Z2773 38),Z7176,(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3765⟩,⟨⟨(R u79 Z747 79),(R Z6026 u68 68),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z6714 u68 68),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R Z3012 u126 126),Z7432,(R Z3012 u126 126),(R Z3012 u126 126)⟩,(R Z4250 u126 126)⟩,⟨⟨Z977,(R Z6158 u116 116),Z977,Z977⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z6861 u68 68),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u127 Z3254 127),(R Z7644 u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩,Z4922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5010 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z1022 u68 68) u88 88) u116 116),(R Z6200 u99 99),(R (R (R Z1022 u68 68) u88 88) u116 116),(R (R (R Z1022 u68 68) u88 88) u116 116)⟩,⟨(R u38 Z2350 38),Z6902,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3319,(R (R Z7745 u98 98) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z5457 u32 32) u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z6399 u88 88),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u113 Z2572 113),Z7049,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3613⟩,⟨⟨Z579,Z5863,Z579,Z579⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6595 u99 99),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2855,(R Z7217 u98 98),Z2855,Z2855⟩,Z3847⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6067 u99 99),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2131,(R (R Z6750 u68 68) u88 88),Z2131,Z2131⟩,⟨(R Z3092 u44 44),(R Z7508 u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩,(R (R Z4536 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5219,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1083,Z6234,Z1083,Z1083⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6946 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3412,(R Z7812 u116 116),Z3412,Z3412⟩⟩,⟨⟨Z406,(R (R Z5603 u32 32) u96 96),Z406,Z406⟩,⟨Z1341,(R Z6459 u99 99),Z1341,Z1341⟩,⟨Z2669,Z7106,Z2669,Z2669⟩,Z3680⟩,⟨⟨(R u79 Z659 79),(R (R Z5974 u68 68) u88 88),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1897,Z6659,Z1897,Z1897⟩,⟨(R u49 Z2920 49),Z7268,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3880⟩,⟨⟨Z917,Z6100,Z917,Z917⟩,⟨(R u108 Z2163 108),(R Z6791 u68 68),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u63 Z3127 63),(R Z7545 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4781⟩⟩,⟨⟨⟨Z152,(R (R Z5315 u86 86) u93 93),Z152,Z152⟩,⟨Z1168,Z6298,Z1168,Z1168⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6974,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,Z3496⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z5729 u32 32) u96 96),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1393,(R (R Z6535 u98 98) u99 99),Z1393,Z1393⟩,⟨(R u113 Z2743 113),(R Z7144 u99 99),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3733⟩,⟨⟨(R u78 Z719 78),(R Z6006 u68 68),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R u38 Z1943 38),Z6696,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2968,(R Z7340 u116 116),Z2968,Z2968⟩,(R Z4206 u93 93)⟩,⟨⟨Z964,(R Z6131 u98 98),Z964,Z964⟩,⟨(R u108 Z2225 108),(R (R Z6819 u68 68) u98 98),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3235 63),(R Z7593 u98 98),(R u63 Z3235 63),(R u63 Z3235 63)⟩,(R (R Z4855 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R Z5369 u32 32) u86 86) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1198,(R (R Z6363 u88 88) u98 98),Z1198,Z1198⟩,⟨(R u113 Z2535 113),(R Z7013 u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3551⟩,⟨⟨(R u15 Z518 15),(R (R Z5748 u32 32) u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1445 u96 96),(R Z6564 u98 98),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R (R (R Z2804 u86 86) u102 102) u126 126),Z7189,(R (R (R Z2804 u86 86) u102 102) u126 126),(R (R (R Z2804 u86 86) u102 102) u126 126)⟩,Z3774⟩,⟨⟨(R u79 Z751 79),Z6031,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z6719 u68 68),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u63 Z3024 63),(R Z7459 u99 99),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R (R Z4270 u32 32) u86 86) u96 96)⟩,⟨⟨Z981,Z6163,Z981,Z981⟩,⟨Z2313,(R Z6879 u68 68),Z2313,Z2313⟩,⟨(R u127 Z3259 127),(R Z7650 u98 98),(R u127 Z3259 127),(R u127 Z3259 127)⟩,Z4935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5055 u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1032,Z6210,Z1032,Z1032⟩,⟨(R u38 Z2356 38),Z6909,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3326,(R (R Z7756 u98 98) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z5461 u32 32) u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1324 90),(R Z6416 u99 99),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2594,(R Z7068 u88 88),Z2594,Z2594⟩,Z3637⟩,⟨⟨(R u108 Z601 108),Z5951,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1782,Z6607,Z1782,Z1782⟩,⟨Z2872,Z7226,Z2872,Z2872⟩,Z3859⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6078,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2136,(R Z6756 u68 68),Z2136,Z2136⟩,⟨(R Z3097 u44 44),(R (R (R Z7522 u88 88) u98 98) u99 99),(R Z3097 u44 44),(R Z3097 u44 44)⟩,(R (R Z4544 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5261 u32 32) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1092,(R Z6254 u98 98),Z1092,Z1092⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6951 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3420,Z7839,Z3420,Z3420⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5607 u32 32) u96 96) u126 126),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1366,Z6470,Z1366,Z1366⟩,⟨(R Z2673 u36 36),Z7112,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3697⟩,⟨⟨(R u94 (R u78 Z705 78) 94),(R Z5982 u68 68),(R u94 (R u78 Z705 78) 94),(R u94 (R u78 Z705 78) 94)⟩,⟨(R Z1919 u102 102),(R Z6664 u116 116),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2932 49),Z7279,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3884⟩,⟨⟨Z934,Z6106,Z934,Z934⟩,⟨Z2169,(R (R Z6798 u68 68) u88 88),Z2169,Z2169⟩,⟨(R u127 Z3164 127),(R (R Z7561 u88 88) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4793 u86 86)⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z5324 u86 86),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R Z1177 u88 88),(R Z6312 u98 98),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u49 Z2514 49),Z6980,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3505⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (R Z5734 u32 32) u96 96),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1404,(R Z6540 u98 98),Z1404,Z1404⟩,⟨Z2753,Z7162,Z2753,Z2753⟩,Z3756⟩,⟨⟨(R u15 Z735 15),(R Z6015 u68 68),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1977,(R Z6702 u116 116),Z1977,Z1977⟩,⟨(R Z2987 u26 26),(R (R Z7401 u88 88) u98 98),(R Z2987 u26 26),(R Z2987 u26 26)⟩,(R (R Z4212 u32 32) u96 96)⟩,⟨⟨Z969,(R Z6136 u99 99),Z969,Z969⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z6827 u68 68),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u63 Z3244 63),Z7611,(R u63 Z3244 63),(R u63 Z3244 63)⟩,Z4879⟩⟩,⟨⟨⟨Z244,(R Z5393 u86 86),Z244,Z244⟩,⟨Z1205,(R Z6371 u88 88),Z1205,Z1205⟩,⟨(R u113 Z2540 113),Z7026,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3560⟩,⟨⟨(R u79 Z539 79),(R (R (R Z5752 u32 32) u96 96) u126 126),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1470 u30 30),(R Z6570 u99 99),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u63 Z2811 63),(R Z7199 u116 116),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3799⟩,⟨⟨(R u79 Z755 79),Z6038,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2086,(R Z6729 u68 68),Z2086,Z2086⟩,⟨(R u127 Z3049 127),Z7488,(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R Z4326 u32 32) u96 96)⟩,⟨⟨Z985,Z6170,Z985,Z985⟩,⟨Z2326,(R Z6883 u68 68),Z2326,Z2326⟩,⟨Z3264,(R Z7664 u116 116),Z3264,Z3264⟩,(R (R Z4951 u86 86) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5202 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1070 u86 86) u93 93),Z6219,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u38 Z2365 38),Z6916,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3355,(R Z7765 u98 98),Z3355,Z3355⟩⟩,⟨⟨Z349,Z5499,Z349,Z349⟩,⟨(R u90 Z1328 90),Z6436,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u49 Z2610 49),(R Z7083 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3644⟩,⟨⟨(R Z612 u68 68),(R Z5958 u68 68),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R Z1788 u36 36),(R Z6618 u116 116),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2883 u40 40),(R Z7249 u98 98),(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3866⟩,⟨⟨(R Z886 u26 26),Z6088,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z2144,(R Z6762 u68 68),Z2144,Z2144⟩,⟨(R u108 Z3109 108),(R (R (R Z7528 u88 88) u98 98) u116 116),(R u108 Z3109 108),(R u108 Z3109 108)⟩,(R (R (R Z4552 u32 32) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5266 u32 32) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1102 u30 30),Z6270,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6957 u88 88),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3443,(R Z7850 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5657 u32 32) u93 93) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1377,Z6480,Z1377,Z1377⟩,⟨(R u49 Z2717 49),Z7117,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3706⟩,⟨⟨(R u78 Z710 78),(R (R Z5991 u68 68) u98 98),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u38 Z1929 38),Z6670,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2947 113),(R Z7291 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R (R Z4005 u32 32) u96 96)⟩,⟨⟨Z941,(R Z6115 u88 88),Z941,Z941⟩,⟨(R u108 Z2178 108),(R (R Z6805 u68 68) u88 88),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3199 u30 30),(R (R Z7565 u88 88) u116 116),(R Z3199 u30 30),(R Z3199 u30 30)⟩,(R (R Z4802 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5345 u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1183,Z6336,Z1183,Z1183⟩,⟨(R u113 Z2526 113),(R Z6995 u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3528⟩,⟨⟨(R u78 Z496 78),(R (R Z5739 u32 32) u96 96),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u90 Z1422 90),(R Z6554 u98 98),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u38 Z2765 38),(R Z7170 u116 116),(R u38 Z2765 38),(R u38 Z2765 38)⟩,Z3761⟩,⟨⟨(R u79 Z743 79),(R (R Z6020 u68 68) u116 116),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z2006 104),(R Z6708 u116 116),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u90 Z3001 90),(R Z7410 u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩,Z4234⟩,⟨⟨Z973,Z6148,Z973,Z973⟩,⟨(R u108 (R u100 Z2282 100) 108),(R (R (R Z6845 u68 68) u98 98) u116 116),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u127 Z3250 127),(R Z7630 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R Z4888 u126 126)⟩⟩,⟨⟨⟨(R u78 Z275 78),(R (R Z5402 u86 86) u126 126),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨(R Z1260 u26 26),(R Z6380 u88 88),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u49 Z2544 49),(R Z7034 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3575⟩,⟨⟨(R u79 Z550 79),Z5833,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6579 u99 99),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 Z2834 127),(R Z7203 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3827⟩,⟨⟨(R u15 Z765 15),Z6050,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2108,(R Z6736 u68 68),Z2108,Z2108⟩,⟨(R u127 Z3057 127),(R Z7497 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R (R Z4470 u32 32) u93 93) u96 96)⟩,⟨⟨Z989,Z6184,Z989,Z989⟩,⟨Z2330,(R Z6891 u98 98),Z2330,Z2330⟩,⟨(R u63 Z3269 63),Z7684,(R u63 Z3269 63),(R u63 Z3269 63)⟩,Z4989⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5007 u32 32) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z1019 u68 68) u88 88) u116 116),(R Z6196 u98 98),(R (R (R Z1019 u68 68) u88 88) u116 116),(R (R (R Z1019 u68 68) u88 88) u116 116)⟩,⟨Z2347,(R Z6898 u116 116),Z2347,Z2347⟩,⟨(R (R Z3316 u96 96) u126 126),(R (R (R Z7738 u98 98) u99 99) u116 116),(R (R Z3316 u96 96) u126 126),(R (R Z3316 u96 96) u126 126)⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z5443 u32 32) u93 93) u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1316 90),(R (R Z6391 u88 88) u116 116),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u49 Z2549 49),(R Z7043 u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3589⟩,⟨⟨Z562,Z5853,Z562,Z562⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6590 u99 99) u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2847 127),(R (R Z7212 u88 88) u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3832⟩,⟨⟨(R u79 Z789 79),(R Z6063 u98 98),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2121,(R Z6747 u68 68),Z2121,Z2121⟩,⟨Z3073,(R (R Z7503 u88 88) u99 99),Z3073,Z3073⟩,(R (R Z4527 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5209,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1079,Z6227,Z1079,Z1079⟩,⟨(R (R Z2395 u102 102) u126 126),(R Z6932 u88 88),(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨Z3393,(R Z7793 u99 99),Z3393,Z3393⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z5600 u32 32) u96 96),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u94 (R u90 Z1333 90) 94),(R Z6455 u98 98),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨Z2656,(R (R Z7092 u88 88) u116 116),Z2656,Z2656⟩,Z3671⟩,⟨⟨(R u79 (R u78 Z646 78) 79),(R Z5964 u68 68),(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,⟨(R u38 Z1875 38),Z6626,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z7256 u98 98),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z3876⟩,⟨⟨(R u90 Z905 90),Z6096,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z2155,(R Z6777 u68 68),Z2155,Z2155⟩,⟨Z3124,(R Z7542 u88 88),Z3124,Z3124⟩,Z4769⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5307,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1154,Z6290,Z1154,Z1154⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6970,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,Z3489⟩,⟨⟨(R u65 Z452 65),(R Z5699 u93 93),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1389,Z6490,Z1389,Z1389⟩,⟨(R u113 Z2733 113),(R (R Z7134 u98 98) u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3721⟩,⟨⟨(R u78 Z715 78),(R Z5998 u68 68),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u38 Z1934 38),(R Z6692 u116 116),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2958 113),(R (R Z7317 u88 88) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4060 u86 86)⟩,⟨⟨Z952,Z6122,Z952,Z952⟩,⟨(R Z2214 u44 44),(R (R Z6815 u68 68) u116 116),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3232 63),(R (R Z7588 u98 98) u99 99),(R u63 Z3232 63),(R u63 Z3232 63)⟩,(R (R Z4851 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R Z5366 u32 32) u86 86) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1192,(R Z6354 u88 88),Z1192,Z1192⟩,⟨(R u113 Z2531 113),(R Z7007 u99 99),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3542⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R Z5745 u32 32) u96 96),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1434 90),(R (R Z6560 u98 98) u116 116),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R (R Z2800 u102 102) u126 126),(R Z7178 u98 98),(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩,Z3767⟩,⟨⟨(R u79 Z748 79),(R Z6027 u68 68),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z6715 u68 68),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨Z3018,(R (R Z7444 u98 98) u99 99),Z3018,Z3018⟩,(R Z4254 u86 86)⟩,⟨⟨Z978,(R Z6159 u116 116),Z978,Z978⟩,⟨(R u108 Z2291 108),(R Z6862 u68 68),(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u127 Z3256 127),(R Z7646 u98 98),(R u127 Z3256 127),(R u127 Z3256 127)⟩,Z4924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5011 u32 32) u96 96) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,Z6202,Z1023,Z1023⟩,⟨Z2351,(R Z6903 u88 88),Z2351,Z2351⟩,⟨Z3320,(R Z7746 u98 98),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z5458 u32 32) u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R Z6410 u98 98),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u113 Z2574 113),(R Z7050 u116 116),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3620⟩,⟨⟨(R Z588 u44 44),Z5864,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6596 u99 99),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2859,(R Z7218 u99 99),Z2859,Z2859⟩,Z3848⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6068 u99 99),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2133,(R Z6752 u68 68),Z2133,Z2133⟩,⟨(R Z3094 u44 44),(R (R Z7509 u88 88) u116 116),(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R (R Z4538 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5236 u32 32) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1086,(R Z6238 u88 88),Z1086,Z1086⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6947 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3413,Z7813,Z3413,Z3413⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z5604 u32 32) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1343,(R Z6460 u99 99),Z1343,Z1343⟩,⟨(R Z2670 u36 36),(R Z7108 u98 98),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3682⟩,⟨⟨(R u78 Z702 78),(R (R Z5976 u68 68) u88 88),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1911,Z6660,Z1911,Z1911⟩,⟨(R u49 Z2921 49),(R Z7269 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3881⟩,⟨⟨Z922,Z6102,Z922,Z922⟩,⟨(R u108 Z2165 108),(R (R Z6793 u68 68) u88 88),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u63 Z3128 63),(R Z7553 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4784 u86 86)⟩⟩,⟨⟨⟨Z158,(R (R (R Z5316 u32 32) u86 86) u96 96),Z158,Z158⟩,⟨Z1171,Z6302,Z1171,Z1171⟩,⟨(R u49 Z2509 49),Z6976,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3498⟩,⟨⟨(R (R Z482 u14 14) u26 26),(R (R Z5730 u32 32) u96 96),(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨Z1394,(R (R Z6536 u98 98) u99 99),Z1394,Z1394⟩,⟨(R u113 Z2744 113),Z7150,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3735⟩,⟨⟨(R u15 Z726 15),(R Z6007 u68 68),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u38 Z1944 38),Z6698,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2976,Z7341,Z2976,Z2976⟩,(R (R Z4209 u32 32) u96 96)⟩,⟨⟨Z965,(R Z6132 u98 98),Z965,Z965⟩,⟨(R Z2241 u99 99),(R Z6821 u68 68),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u63 Z3237 63),(R (R Z7594 u98 98) u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R (R Z4856 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R (R Z5370 u32 32) u86 86) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1201,(R (R Z6364 u88 88) u98 98),Z1201,Z1201⟩,⟨(R u113 Z2536 113),Z7014,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3553⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5749 u32 32) u96 96) u126 126),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1464,(R Z6566 u98 98),Z1464,Z1464⟩,⟨(R (R (R Z2805 u86 86) u102 102) u126 126),Z7190,(R (R (R Z2805 u86 86) u102 102) u126 126),(R (R (R Z2805 u86 86) u102 102) u126 126)⟩,Z3793⟩,⟨⟨(R u79 Z752 79),Z6032,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z6721 u68 68) u98 98),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u63 Z3025 63),(R Z7460 u99 99),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R (R Z4271 u32 32) u86 86) u96 96)⟩,⟨⟨Z982,Z6164,Z982,Z982⟩,⟨Z2315,(R Z6880 u68 68),Z2315,Z2315⟩,⟨(R u127 Z3260 127),(R Z7651 u98 98),(R u127 Z3260 127),(R u127 Z3260 127)⟩,(R (R (R Z4941 u32 32) u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5193 u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1037,Z6211,Z1037,Z1037⟩,⟨(R u38 Z2359 38),Z6913,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3351,(R Z7758 u98 98),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z5462 u32 32) u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u94 (R u90 Z1325 90) 94),Z6418,(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R u49 Z2596 49),(R Z7079 u116 116),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3639⟩,⟨⟨(R u108 Z604 108),(R Z5954 u68 68),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1783,Z6608,Z1783,Z1783⟩,⟨Z2874,(R Z7235 u116 116),Z2874,Z2874⟩,Z3860⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6079,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2141,(R Z6758 u68 68),Z2141,Z2141⟩,⟨(R u108 Z3100 108),(R (R Z7523 u88 88) u98 98),(R u108 Z3100 108),(R u108 Z3100 108)⟩,(R (R Z4546 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5263 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1095,(R Z6256 u98 98),Z1095,Z1095⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6953 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3432,(R Z7841 u116 116),Z3432,Z3432⟩⟩,⟨⟨(R u65 Z434 65),Z5628,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1367,Z6472,Z1367,Z1367⟩,⟨Z2700,Z7114,Z2700,Z2700⟩,Z3699⟩,⟨⟨(R u78 Z706 78),(R Z5983 u68 68),(R u78 Z706 78),(R u78 Z706 78)⟩,⟨(R Z1920 u102 102),Z6666,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2940 113),(R Z7287 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3885⟩,⟨⟨Z935,Z6110,Z935,Z935⟩,⟨Z2172,(R (R Z6802 u68 68) u88 88),Z2172,Z2172⟩,⟨(R (R Z3175 u93 93) u126 126),(R Z7562 u88 88),(R (R Z3175 u93 93) u126 126),(R (R Z3175 u93 93) u126 126)⟩,(R Z4795 u86 86)⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R Z5326 u86 86) u126 126),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R Z1179 u88 88),(R Z6314 u99 99),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u49 Z2515 49),Z6981,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3517⟩,⟨⟨(R u78 Z486 78),(R (R Z5735 u32 32) u96 96),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1414,(R Z6546 u98 98),Z1414,Z1414⟩,⟨(R u38 Z2756 38),(R Z7167 u116 116),(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3758⟩,⟨⟨(R u15 Z739 15),(R Z6016 u68 68),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1998 u40 40),(R Z6703 u116 116),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z2989 u26 26),(R Z7407 u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z4222⟩,⟨⟨Z970,Z6138,Z970,Z970⟩,⟨(R u108 (R u100 Z2277 100) 108),(R (R Z6840 u68 68) u98 98),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u63 Z3247 63),(R Z7620 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩,Z4884⟩⟩,⟨⟨⟨Z247,(R Z5399 u86 86),Z247,Z247⟩,⟨Z1235,(R Z6372 u88 88),Z1235,Z1235⟩,⟨Z2541,(R Z7031 u116 116),Z2541,Z2541⟩,Z3561⟩,⟨⟨(R u79 Z543 79),Z5819,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1471 u30 30),(R Z6571 u99 99),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u63 Z2814 63),Z7200,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3800⟩,⟨⟨(R u79 Z757 79),(R Z6046 u88 88),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2104,(R Z6730 u68 68),Z2104,Z2104⟩,⟨(R u127 Z3050 127),(R Z7489 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R Z4328 u32 32) u96 96)⟩,⟨⟨Z986,Z6174,Z986,Z986⟩,⟨Z2327,Z6884,Z2327,Z2327⟩,⟨(R u63 Z3265 63),Z7665,(R u63 Z3265 63),(R u63 Z3265 63)⟩,Z4953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5204 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1071 u86 86) u93 93),Z6220,(R (R Z1071 u86 86) u93 93),(R (R Z1071 u86 86) u93 93)⟩,⟨(R Z2371 u14 14),(R Z6918 u88 88),(R Z2371 u14 14),(R Z2371 u14 14)⟩,⟨Z3357,(R (R Z7766 u98 98) u116 116),Z3357,Z3357⟩⟩,⟨⟨Z353,(R Z5502 u126 126),Z353,Z353⟩,⟨(R u90 Z1329 90),(R Z6438 u116 116),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u113 Z2633 113),(R (R Z7085 u88 88) u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3645⟩,⟨⟨Z618,(R Z5959 u68 68),Z618,Z618⟩,⟨(R Z1789 u36 36),(R Z6620 u116 116),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2884 u40 40),(R Z7251 u98 98),(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3868⟩,⟨⟨Z887,(R Z6090 u116 116),Z887,Z887⟩,⟨Z2145,(R Z6763 u68 68),Z2145,Z2145⟩,⟨Z3110,(R (R Z7529 u88 88) u98 98),Z3110,Z3110⟩,(R Z4735 u86 86)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),(R (R (R Z5267 u32 32) u96 96) u126 126),(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨Z1129,Z6278,Z1129,Z1129⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6958 u88 88),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3460,Z7851,Z3460,Z3460⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5659 u32 32) u93 93) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1381,(R Z6482 u116 116),Z1381,Z1381⟩,⟨(R u49 Z2719 49),(R (R Z7128 u98 98) u99 99),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3710⟩,⟨⟨(R u94 (R u78 Z711 78) 94),(R (R Z5992 u68 68) u98 98),(R u94 (R u78 Z711 78) 94),(R u94 (R u78 Z711 78) 94)⟩,⟨(R u38 Z1930 38),Z6671,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2952 113),Z7292,(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R (R Z4006 u32 32) u96 96)⟩,⟨⟨Z948,(R Z6116 u88 88),Z948,Z948⟩,⟨Z2181,(R Z6806 u68 68),Z2181,Z2181⟩,⟨(R Z3200 u30 30),(R Z7566 u88 88),(R Z3200 u30 30),(R Z3200 u30 30)⟩,Z4810⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z5346 u86 86),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1185,(R Z6338 u116 116),Z1185,Z1185⟩,⟨(R u113 Z2527 113),(R Z6997 u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3531⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R (R Z5740 u32 32) u96 96),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u90 Z1423 90),(R Z6555 u98 98),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u38 Z2767 38),(R Z7171 u116 116),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3762⟩,⟨⟨(R u79 Z744 79),(R Z6022 u68 68),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z2007 104),Z6710,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u90 Z3006 90),(R Z7414 u99 99),(R u90 Z3006 90),(R u90 Z3006 90)⟩,Z4238⟩,⟨⟨Z974,Z6154,Z974,Z974⟩,⟨(R u108 (R u100 Z2283 100) 108),(R (R Z6846 u68 68) u98 98),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R u127 Z3251 127),(R Z7631 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩,Z4894⟩⟩,⟨⟨⟨(R u78 Z284 78),(R Z5404 u86 86),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R u90 Z1264 90),(R Z6386 u88 88),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u49 Z2545 49),(R Z7035 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3578⟩,⟨⟨(R u79 Z551 79),(R Z5846 u126 126),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6580 u99 99),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 Z2837 127),(R (R Z7205 u88 88) u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3828⟩,⟨⟨(R u15 Z767 15),Z6054,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2109,(R (R Z6738 u68 68) u98 98),Z2109,Z2109⟩,⟨(R u127 Z3061 127),(R (R Z7498 u88 88) u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R (R Z4472 u32 32) u93 93) u96 96)⟩,⟨⟨Z990,Z6186,Z990,Z990⟩,⟨Z2338,(R Z6892 u99 99),Z2338,Z2338⟩,⟨(R u63 Z3270 63),(R Z7685 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩,(R (R (R Z4991 u32 32) u93 93) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5008 u32 32) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1020 u68 68) u116 116),(R Z6198 u99 99),(R (R Z1020 u68 68) u116 116),(R (R Z1020 u68 68) u116 116)⟩,⟨Z2348,Z6899,Z2348,Z2348⟩,⟨Z3317,(R (R Z7739 u98 98) u99 99),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z315 15),(R Z5447 u93 93),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u90 Z1318 90),(R Z6394 u88 88),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u49 Z2550 49),Z7045,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3591⟩,⟨⟨Z565,Z5857,Z565,Z565⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6591 u99 99) u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2850 127),(R Z7213 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3842⟩,⟨⟨(R u79 Z793 79),(R Z6064 u98 98),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2122,(R Z6748 u68 68),Z2122,Z2122⟩,⟨Z3082,(R Z7504 u88 88),Z3082,Z3082⟩,(R (R Z4528 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5211 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1080,Z6230,Z1080,Z1080⟩,⟨Z2401,Z6934,Z2401,Z2401⟩,⟨Z3395,(R (R Z7794 u99 99) u116 116),Z3395,Z3395⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z5601 u32 32) u96 96),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u90 Z1334 90),(R Z6456 u98 98),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2658,(R Z7093 u88 88),Z2658,Z2658⟩,Z3672⟩,⟨⟨(R u79 (R u78 Z648 78) 79),(R Z5966 u68 68),(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨Z1885,Z6627,Z1885,Z1885⟩,⟨Z2912,(R Z7263 u99 99),Z2912,Z2912⟩,Z3877⟩,⟨⟨(R u90 Z910 90),Z6098,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z2156,(R (R Z6779 u68 68) u88 88),Z2156,Z2156⟩,⟨(R u63 Z3125 63),(R (R Z7543 u88 88) u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R (R Z4773 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5311 u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1155,Z6292,Z1155,Z1155⟩,⟨(R u104 Z2494 104),(R Z6972 u98 98),(R u104 Z2494 104),(R u104 Z2494 104)⟩,Z3493⟩,⟨⟨Z455,(R (R Z5725 u32 32) u96 96),Z455,Z455⟩,⟨Z1390,Z6492,Z1390,Z1390⟩,⟨(R u113 Z2738 113),(R Z7135 u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3722⟩,⟨⟨(R u94 (R u78 Z716 78) 94),(R Z5999 u68 68),(R u94 (R u78 Z716 78) 94),(R u94 (R u78 Z716 78) 94)⟩,⟨(R u38 Z1941 38),Z6694,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2961,(R Z7333 u98 98),Z2961,Z2961⟩,(R (R Z4080 u32 32) u96 96)⟩,⟨⟨Z960,Z6124,Z960,Z960⟩,⟨(R u108 Z2218 108),(R Z6816 u68 68),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3233 63),(R Z7589 u98 98),(R u63 Z3233 63),(R u63 Z3233 63)⟩,(R (R Z4852 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R Z5367 u32 32) u86 86) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1194,(R Z6356 u88 88),Z1194,Z1194⟩,⟨(R u113 Z2533 113),(R Z7008 u99 99),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3545⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R (R Z5746 u32 32) u96 96) u126 126),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1435 90),(R Z6562 u98 98),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z7185 u116 116),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3771⟩,⟨⟨(R u79 Z749 79),(R Z6028 u68 68),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R (R Z6717 u68 68) u88 88),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u63 Z3019 63),(R (R Z7450 u98 98) u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R Z4256 u86 86)⟩,⟨⟨Z979,(R Z6160 u116 116),Z979,Z979⟩,⟨Z2295,(R Z6873 u68 68),Z2295,Z2295⟩,⟨(R u127 Z3257 127),(R Z7648 u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R (R Z4926 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5032,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1025,Z6203,Z1025,Z1025⟩,⟨(R u38 Z2353 38),Z6905,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3324,(R Z7747 u98 98),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z5459 u32 32) u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1322 90),(R Z6411 u98 98),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u113 Z2576 113),Z7051,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3632⟩,⟨⟨(R Z590 u44 44),(R Z5915 u98 98),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u38 Z1730 38),(R Z6598 u99 99),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨Z2860,Z7219,Z2860,Z2860⟩,Z3854⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6071,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2134,(R (R Z6754 u68 68) u98 98),Z2134,Z2134⟩,⟨(R Z3095 u44 44),(R Z7510 u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩,(R (R Z4540 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5247 u32 32) u93 93) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1088,Z6242,Z1088,Z1088⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6949 u88 88) u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3417,(R Z7815 u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z5605 u32 32) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1357,Z6462,Z1357,Z1357⟩,⟨(R Z2671 u36 36),(R Z7109 u99 99),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3684⟩,⟨⟨(R u94 (R u78 Z703 78) 94),(R Z5978 u68 68),(R u94 (R u78 Z703 78) 94),(R u94 (R u78 Z703 78) 94)⟩,⟨Z1917,(R Z6662 u116 116),Z1917,Z1917⟩,⟨(R u49 Z2927 49),Z7270,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3882⟩,⟨⟨Z925,Z6103,Z925,Z925⟩,⟨(R u108 Z2166 108),(R (R Z6794 u68 68) u88 88),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u63 Z3140 63),(R (R Z7554 u88 88) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4786 u86 86)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z5320 u86 86),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1174,(R Z6310 u98 98),Z1174,Z1174⟩,⟨(R u49 Z2510 49),Z6978,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3500⟩,⟨⟨(R Z483 u26 26),(R (R Z5732 u32 32) u96 96),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1402,(R Z6538 u98 98),Z1402,Z1402⟩,⟨(R u113 Z2745 113),Z7151,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3739⟩,⟨⟨(R u15 Z730 15),(R Z6008 u68 68),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R u38 Z1948 38) u40 40),Z6699,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨Z2977,(R (R Z7359 u98 98) u116 116),Z2977,Z2977⟩,(R (R Z4210 u32 32) u96 96)⟩,⟨⟨Z966,(R Z6134 u99 99),Z966,Z966⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z6825 u68 68),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u63 Z3238 63),(R Z7596 u98 98),(R u63 Z3238 63),(R u63 Z3238 63)⟩,(R (R Z4857 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R (R Z5371 u32 32) u86 86) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1203 u32 32),(R (R Z6366 u88 88) u99 99),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u113 Z2537 113),Z7015,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3555⟩,⟨⟨(R u15 Z525 15),(R (R Z5750 u32 32) u96 96),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1466,(R Z6567 u98 98),Z1466,Z1466⟩,⟨Z2806,(R Z7192 u98 98),Z2806,Z2806⟩,Z3794⟩,⟨⟨(R u79 Z753 79),Z6034,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2083,(R Z6723 u68 68),Z2083,Z2083⟩,⟨(R u63 Z3037 63),(R Z7486 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R (R Z4272 u32 32) u86 86) u96 96)⟩,⟨⟨Z983,Z6166,Z983,Z983⟩,⟨Z2318,(R (R Z6881 u68 68) u116 116),Z2318,Z2318⟩,⟨(R u127 Z3261 127),(R Z7658 u99 99),(R u127 Z3261 127),(R u127 Z3261 127)⟩,(R Z4945 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5197 u32 32) u86 86) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1046,Z6212,Z1046,Z1046⟩,⟨Z2360,(R Z6914 u116 116),Z2360,Z2360⟩,⟨Z3352,(R (R Z7763 u98 98) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z5463 u32 32) u96 96) u126 126),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z6434,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u49 Z2597 49),Z7080,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3641⟩,⟨⟨(R u108 Z607 108),(R Z5955 u68 68),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1786 u36 36),Z6615,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2880 u40 40),Z7236,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3861⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6080,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2142,(R Z6760 u68 68),Z2142,Z2142⟩,⟨Z3101,(R (R Z7525 u88 88) u98 98),Z3101,Z3101⟩,(R (R Z4548 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5264 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1100 u30 30),(R Z6260 u99 99),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6955 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3434,Z7842,Z3434,Z3434⟩⟩,⟨⟨(R u65 Z437 65),Z5643,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1375,Z6478,Z1375,Z1375⟩,⟨(R u49 Z2706 49),(R Z7115 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3703⟩,⟨⟨(R u94 (R u78 Z707 78) 94),(R Z5984 u68 68),(R u94 (R u78 Z707 78) 94),(R u94 (R u78 Z707 78) 94)⟩,⟨(R Z1922 u102 102),Z6667,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2943 113),Z7288,(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z3986 u86 86)⟩,⟨⟨Z939,Z6112,Z939,Z939⟩,⟨(R u108 Z2174 108),(R (R (R Z6803 u68 68) u88 88) u116 116),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3194,(R Z7563 u88 88),Z3194,Z3194⟩,(R Z4796 u86 86)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5341 u32 32) u86 86) u96 96),Z194,Z194⟩,⟨(R Z1180 u88 88),Z6320,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u49 Z2524 49),(R (R Z6992 u98 98) u99 99),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3519⟩,⟨⟨(R u90 Z488 90),(R (R Z5736 u32 32) u96 96),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R (R Z1415 u26 26) u32 32),(R Z6547 u98 98),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨Z2757,Z7168,Z2757,Z2757⟩,Z3759⟩,⟨⟨(R u15 Z741 15),(R (R Z6018 u68 68) u116 116),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z2001 u40 40),(R Z6704 u116 116),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2990 u26 26),(R (R Z7408 u88 88) u116 116),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z4226⟩,⟨⟨Z971,Z6140,Z971,Z971⟩,⟨(R u108 (R u100 Z2279 100) 108),(R (R Z6842 u68 68) u98 98),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R u127 Z3248 127),(R Z7627 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩,Z4885⟩⟩,⟨⟨⟨(R u38 Z263 38),(R Z5400 u86 86),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1247,(R Z6378 u88 88),Z1247,Z1247⟩,⟨(R u49 Z2542 49),Z7032,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3572⟩,⟨⟨(R u79 Z544 79),Z5824,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1553,(R Z6572 u99 99),Z1553,Z1553⟩,⟨(R u63 Z2815 63),Z7201,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3823⟩,⟨⟨Z758,(R Z6047 u88 88),Z758,Z758⟩,⟨Z2105,(R Z6731 u68 68),Z2105,Z2105⟩,⟨(R u127 Z3051 127),(R (R Z7491 u88 88) u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R Z4426 u32 32) u96 96)⟩,⟨⟨Z987,(R Z6178 u88 88),Z987,Z987⟩,⟨Z2328,(R Z6887 u88 88),Z2328,Z2328⟩,⟨(R u63 Z3266 63),Z7677,(R u63 Z3266 63),(R u63 Z3266 63)⟩,(R (R Z4955 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5205 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1074 u86 86) u93 93),(R Z6222 u116 116),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u78 Z2378 78),Z6920,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3359,(R (R Z7767 u98 98) u116 116),Z3359,Z3359⟩⟩,⟨⟨Z365,Z5506,Z365,Z365⟩,⟨(R u90 Z1330 90),Z6442,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u113 Z2635 113),(R Z7087 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3649⟩,⟨⟨(R u15 Z634 15),(R Z5960 u68 68),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1871,Z6622,Z1871,Z1871⟩,⟨(R Z2885 u40 40),(R Z7253 u98 98),(R Z2885 u40 40),(R Z2885 u40 40)⟩,Z3873⟩,⟨⟨(R Z888 u26 26),(R Z6091 u116 116),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2146,(R (R Z6765 u68 68) u88 88),Z2146,Z2146⟩,⟨(R u108 Z3113 108),(R (R Z7530 u88 88) u98 98),(R u108 Z3113 108),(R u108 Z3113 108)⟩,(R (R Z4740 u32 32) u96 96)⟩⟩,⟨⟨⟨Z88,Z5288,Z88,Z88⟩,⟨Z1130,Z6280,Z1130,Z1130⟩,⟨(R Z2477 u44 44),(R Z6961 u98 98),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3465,(R Z7852 u116 116),Z3465,Z3465⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5660 u32 32) u93 93) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1382,(R Z6483 u116 116),Z1382,Z1382⟩,⟨(R u113 Z2727 113),(R Z7129 u98 98),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3716⟩,⟨⟨(R u78 Z712 78),(R (R Z5994 u68 68) u99 99),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R u38 Z1931 38),Z6672,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2953 113),(R Z7293 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R (R Z4007 u32 32) u96 96)⟩,⟨⟨Z949,Z6118,Z949,Z949⟩,⟨(R Z2187 u98 98),(R (R Z6808 u68 68) u98 98),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R Z3201 u30 30),Z7574,(R Z3201 u30 30),(R Z3201 u30 30)⟩,(R (R Z4827 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R (R Z5352 u32 32) u86 86) u93 93) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1186,Z6346,Z1186,Z1186⟩,⟨(R u113 Z2528 113),(R (R Z6998 u98 98) u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3533⟩,⟨⟨(R u78 Z498 78),(R (R (R Z5742 u32 32) u96 96) u126 126),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u90 Z1424 90),(R Z6556 u98 98),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2768,Z7172,Z2768,Z2768⟩,Z3763⟩,⟨⟨(R u79 Z745 79),(R Z6023 u68 68),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z2029 u99 99),Z6711,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R u90 Z3007 90),(R Z7424 u98 98),(R u90 Z3007 90),(R u90 Z3007 90)⟩,Z4242⟩,⟨⟨Z975,Z6155,Z975,Z975⟩,⟨(R u108 (R u100 Z2285 100) 108),(R (R Z6847 u68 68) u98 98),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u127 Z3252 127),Z7632,(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R Z4897 u126 126)⟩⟩,⟨⟨⟨(R (R Z296 u86 86) u102 102),(R Z5408 u86 86),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u90 Z1265 90),(R Z6387 u88 88),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u49 Z2546 49),Z7036,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3579⟩,⟨⟨(R u79 Z555 79),Z5847,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6586 u99 99),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 Z2840 127),(R (R Z7206 u88 88) u99 99),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3829⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z6055,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z2110,(R Z6742 u68 68),Z2110,Z2110⟩,⟨(R u127 Z3063 127),(R Z7499 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z4522 u32 32) u96 96)⟩,⟨⟨Z998,Z6188,Z998,Z998⟩,⟨Z2343,Z6893,Z2343,Z2343⟩,⟨(R u63 Z3272 63),(R Z7686 u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩,(R (R Z5004 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25583 ok25583)
