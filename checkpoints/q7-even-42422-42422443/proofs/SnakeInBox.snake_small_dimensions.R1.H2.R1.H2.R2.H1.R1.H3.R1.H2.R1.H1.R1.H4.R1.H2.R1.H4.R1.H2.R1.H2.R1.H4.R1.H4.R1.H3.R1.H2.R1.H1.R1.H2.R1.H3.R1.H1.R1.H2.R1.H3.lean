import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s28779 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244397) (lf 57349) (lf 57349)) (node (lf 1071961176664260774) (lf 864783492532666408) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7852499029) (lf 12819152934) (lf 7852499029) (lf 7852499029)) (node (lf 16712114419) (lf 107764756545596) (lf 16712114419) (lf 16712114419))) (node (node (lf 9664831626) (lf 13087604776) (lf 9664831626) (lf 9664831626)) (node (lf 136902151184567) (lf 131948912214060) (lf 136902151184567) (lf 136902151184567)) (node (lf 138553499295962) (lf 1098986074036666436) (lf 138553499295962) (lf 138553499295962)) (node (lf 114852675792889672121417788) (lf 8117504248913009967172) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51129237069837) (lf 16912769148) (lf 51129237069837) (lf 51129237069837)) (node (lf 141300197728441) (lf 13825065036) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047274567) (lf 6567779557548658819084) (lf 7047274567) (lf 7047274567)) (lf 3187075)) (node (node (lf 6715398561535624495238) (lf 1116985074618007580) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535388872717) (lf 9150666042126304673878) (lf 44535388872717) (lf 44535388872717)) (node (lf 131957302051044) (lf 8560054952304818077732) (lf 131957302051044) (lf 131957302051044)) (lf 3375425))) (node (node (node (lf 4630814725) (lf 3449251) (lf 4630814725) (lf 4630814725)) (node (lf 16443187379) (lf 1116985074618302504) (lf 16443187379) (lf 16443187379)) (node (lf 6510272597) (lf 13557555274) (lf 6510272597) (lf 6510272597)) (node (lf 16712130775) (lf 114362497499206) (lf 16712130775) (lf 16712130775))) (node (node (lf 13892706439) (lf 123156241842220) (lf 13892706439) (lf 13892706439)) (node (lf 32439015923739) (lf 8265105211006091182126) (lf 32439015923739) (lf 32439015923739)) (node (lf 141302345474257) (lf 945870277333106768) (lf 141302345474257) (lf 141302345474257)) (lf 139104127525053)) (node (node (lf 1319063) (lf 1135026963804553306) (lf 1319063) (lf 1319063)) (node (lf 11953940561512599404548) (lf 14630469716) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 66528037642281) (lf 8707628891700623392780) (lf 66528037642281) (lf 66528037642281)) (lf 3408145)) (node (node (lf 10920940896786378440740) (lf 105558753935388) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 114912858267791) (lf 882810539452432392) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040911023) (lf 8707709969688055742500) (lf 16040911023) (lf 16040911023)) (lf 3260743))) (node (node (node (lf 1188959098322862084) (lf 756694357259911184) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1098981675520901284) (lf 1008906378532012076) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 121510733373595) (lf 882803389875388466) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905775554793) (lf 134155183489116) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 720655664502898824) (lf 12483584058) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9224227823600260169882) (lf 8855401025763917086774) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876131) (lf 6124949611188743929864) (lf 1876131) (lf 1876131)) (lf 2105567)) (node (node (lf 1319057) (lf 9664036880) (lf 1319057) (lf 1319057)) (node (lf 1035945575395639430) (lf 136355548954736) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1117024664621449384) (lf 8707691942095406694412) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3309861)) (node (node (lf 1044936279962468488) (lf 963883575726948380) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 62128917192781) (lf 846753702135431180) (lf 62128917192781) (lf 62128917192781)) (node (lf 1153054011731837160) (lf 134151559610406) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3195219))) (node (node (node (lf 11476770955) (lf 100066497314844) (lf 11476770955) (lf 11476770955)) (node (lf 135801968320663) (lf 13825065004) (lf 135801968320663) (lf 135801968320663)) (node (lf 51133398229021) (lf 990895278490615868) (lf 51133398229021) (lf 51133398229021)) (node (lf 16980599019) (lf 7748569360841078079544) (lf 16980599019) (lf 16980599019))) (node (node (lf 1515671) (lf 1080969474624847936) (lf 1515671) (lf 1515671)) (node (lf 16980123837) (lf 113262583201856) (lf 16980123837) (lf 16980123837)) (node (lf 7315693605) (lf 7231889363602151653384) (lf 7315693605) (lf 7315693605)) (lf 8658034785)) (node (node (lf 10773348923201055662114) (lf 9664364560) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 981897982089117834) (lf 1117015860944044108) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 68727060930667) (lf 8117477196528920117260) (lf 68727060930667) (lf 68727060930667)) (lf 3457327)) (node (node (lf 33538124898317) (lf 92364077367336) (lf 33538124898317) (lf 33538124898317)) (node (lf 1080987069898670224) (lf 882810541331480612) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16577880243) (lf 8707709972986590625834) (lf 16577880243) (lf 16577880243)) (lf 3408225)))) (node (node (node (node (lf 155655) (lf 3375473) (lf 155655) (lf 155655)) (node (lf 1466419) (lf 113260972589096) (lf 1466419) (lf 1466419)) (node (lf 5839151175) (lf 882798991828877354) (lf 5839151175) (lf 5839151175)) (node (lf 16712114405) (lf 115461338054716) (lf 16712114405) (lf 16712114405))) (node (node (lf 1179789) (lf 1116985077504344104) (lf 1179789) (lf 1179789)) (node (lf 12953526441) (lf 1080987063388209196) (lf 12953526441) (lf 12953526441)) (node (lf 1826911) (lf 990900782491205702) (lf 1826911) (lf 1826911)) (node (lf 139105067245789) (lf 9002956971651933814852) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10478164998020239958042) (lf 123156241842252) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1153027620231151776) (lf 15033172044) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 6912794663) (lf 8560027917512914272268) (lf 6912794663) (lf 6912794663)) (lf 3326211)) (node (node (lf 8486322024707295297670) (lf 5637505052) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59929625468997) (lf 107764958093380) (lf 59929625468997) (lf 59929625468997)) (node (lf 1957999) (lf 103365099356196) (lf 1957999) (lf 1957999)) (lf 3506497))) (node (node (node (lf 4765048839) (lf 3375485) (lf 4765048839) (lf 4765048839)) (node (lf 1466533) (lf 1116985074618368040) (lf 1466533) (lf 1466533)) (node (lf 1549304248956272724) (lf 13959422032) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16577781975) (lf 127556905664586) (lf 16577781975) (lf 16577781975))) (node (node (lf 10035172900632860393480) (lf 136352529055788) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 94905178124558541550600218) (lf 105565330604086) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1013431976714698912) (lf 990907373118521426) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 9445872513899808129212)) (node (node (lf 1269903) (lf 1135039058432458864) (lf 1269903) (lf 1269903)) (node (lf 15302435010) (lf 16912449620) (lf 15302435010) (lf 15302435010)) (node (lf 136905372803303) (lf 111060070252556) (lf 136905372803303) (lf 136905372803303)) (lf 3391773)) (node (node (lf 128104447402149) (lf 688156) (lf 128104447402149) (lf 128104447402149)) (node (lf 8781650092566125297862) (lf 945860934235734024) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129722695761) (lf 6789167522324991524902) (lf 62129722695761) (lf 62129722695761)) (lf 3195211))) (node (node (node (lf 1188972292932182020) (lf 864780748316999696) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 31339772698647) (lf 102259682132012) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956933029675210) (lf 891817741928415288) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153058410315284712) (lf 7748479285549995622450) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 936836693155217544) (lf 981886984287633466) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 68723839311931) (lf 12482871354) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990891) (lf 90169080578056) (lf 1990891) (lf 1990891)) (lf 2056383)) (node (node (lf 15100813457) (lf 1008885487811002384) (lf 15100813457) (lf 15100813457)) (node (lf 58829174317131) (lf 117653516222540) (lf 58829174317131) (lf 58829174317131)) (node (lf 7181262891) (lf 8117414146134136815628) (lf 7181262891) (lf 7181262891)) (lf 3326247)) (node (node (lf 58827831894059) (lf 1008923970718318620) (lf 58827831894059) (lf 58827831894059)) (node (lf 12396716473473078771788) (lf 909804096918732812) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 1153054011597586640) (lf 101166478721066) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 3424599))) (node (node (node (lf 11476885643) (lf 1597468) (lf 11476885643) (lf 11476885643)) (node (lf 9076653869361651826838) (lf 15033172012) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555767837) (lf 909834889686761540) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846315707) (lf 9002956965054864048184) (lf 16846315707) (lf 16846315707))) (node (node (lf 1515657) (lf 1597516) (lf 1515657) (lf 1515657)) (node (lf 516155) (lf 123158187999296) (lf 516155) (lf 516155)) (node (lf 15906709733) (lf 103363220307976) (lf 15906709733) (lf 15906709733)) (lf 8657838145)) (node (node (lf 15369314469) (lf 131951059927056) (lf 15369314469) (lf 15369314469)) (node (lf 44535388921925) (lf 9298122896727891165262) (lf 44535388921925) (lf 44535388921925)) (node (lf 68727060930661) (lf 8707800028486463782924) (lf 68727060930661) (lf 68727060930661)) (lf 3227955)) (node (node (lf 59927477723173) (lf 1008898681950535720) (lf 59927477723173) (lf 59927477723173)) (node (lf 102158438020456222141603906) (lf 909832139095752740) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 9224480056519836713138) (lf 114361155321906) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3539297)))) (node (node (node (node (lf 1335435) (lf 3506545) (lf 1335435) (lf 1335435)) (node (lf 11289920813158002606098) (lf 123156577386536) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 135804116164807) (lf 12819251250) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147507) (lf 134153036005436) (lf 8121147507) (lf 8121147507))) (node (node (lf 5301985295) (lf 105564055535660) (lf 5301985295) (lf 5301985295)) (node (lf 16711622825) (lf 105564793733166) (lf 16711622825) (lf 16711622825)) (node (lf 778319) (lf 936859779543466058) (lf 778319) (lf 778319)) (node (lf 141304224719085) (lf 8117504252211544850506) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 270363) (lf 1008919577168183374) (lf 270363) (lf 270363)) (node (lf 614467) (lf 13825114190) (lf 614467) (lf 614467)) (node (lf 15638257831) (lf 6936723446222775697420) (lf 15638257831) (lf 15638257831)) (lf 3227913)) (node (node (lf 57727112241189) (lf 864791188308672540) (lf 57727112241189) (lf 57727112241189)) (node (lf 1695823) (lf 860264503768612872) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 114360215797796) (lf 7449731119) (lf 7449731119)) (lf 3195205))) (node (node (node (lf 13355786375) (lf 3539325) (lf 13355786375) (lf 13355786375)) (node (lf 1548473) (lf 9150666016837537234984) (lf 1548473) (lf 1548473)) (node (lf 67626206978123) (lf 14967079004) (lf 67626206978123) (lf 67626206978123)) (node (lf 2039929) (lf 120960238452816) (lf 2039929) (lf 2039929))) (node (node (lf 10035389081661512712200) (lf 864791194952532022) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 138001394393259) (lf 12214501430) (lf 138001394393259) (lf 138001394393259)) (node (lf 876645) (lf 1062964968028889170) (lf 876645) (lf 876645)) (lf 1056879)) (node (node (lf 1564815) (lf 6715371526736136437776) (lf 1564815) (lf 1564815)) (node (lf 12027664488512300269574) (lf 136353804124246) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 132506789388457) (lf 127552744914956) (lf 132506789388457) (lf 132506789388457)) (lf 3522845)) (node (node (lf 101716168319113) (lf 16107044892) (lf 101716168319113) (lf 101716168319113)) (node (lf 8781650092016033906830) (lf 1098983321566609416) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192107241) (lf 107763280150566) (lf 132507192107241) (lf 132507192107241)) (lf 3342667))) (node (node (node (lf 92368641532038) (lf 927831143100301328) (lf 92368641532038) (lf 92368641532038)) (node (lf 93696104730989123407855638) (lf 12885426220) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956382669815962) (lf 1044940129259290680) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153058410315186360) (lf 7453367412465659838520) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 5838921751) (lf 1135009371618508858) (lf 5838921751) (lf 5838921751)) (node (lf 35738221912093) (lf 131953878499386) (lf 35738221912093) (lf 35738221912093)) (node (lf 8929278100447367282850) (lf 7674584199774221926408) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 1958079)) (node (node (lf 319523) (lf 9150404794865009737744) (lf 319523) (lf 319523)) (node (lf 99739700883462732043010058) (lf 138546787287116) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906726059) (lf 7674728317161321299980) (lf 15906726059) (lf 15906726059)) (lf 3162411)) (node (node (lf 837765199679471754) (lf 1080987063388209180) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 132506252353743) (lf 1044912086343999500) (lf 132506252353743) (lf 132506252353743)) (node (lf 7986896947) (lf 111062083518506) (lf 7986896947) (lf 7986896947)) (lf 3391835))) (node (node (node (lf 1155085) (lf 123156241842204) (lf 1155085) (lf 1155085)) (node (lf 66524816023607) (lf 113254932774956) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718556749) (lf 1004417079266902084) (lf 68725718556749) (lf 68725718556749)) (node (lf 9298289549712696230074) (lf 8707908141265799938108) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3959660571) (lf 14362894422) (lf 3959660571) (lf 3959660571)) (node (lf 1564859) (lf 927847081589702720) (lf 1564859) (lf 1564859)) (node (lf 16443613413) (lf 129751499767816) (lf 16443613413) (lf 16443613413)) (lf 17249050817)) (node (node (lf 88859811084653856798556166) (lf 8265105194513416765456) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132458688581) (lf 1117010363385823316) (lf 51132458688581) (lf 51132458688581)) (node (lf 68726792233005) (lf 6272640672762163413028) (lf 68726792233005) (lf 68726792233005)) (lf 3309881)) (node (node (lf 1433647) (lf 95668786282536) (lf 1433647) (lf 1433647)) (node (lf 119861130453186) (lf 945846088077295652) (lf 119861130453186) (lf 119861130453186)) (node (lf 66528306045013) (lf 108863999754296) (lf 66528306045013) (lf 66528306045013)) (lf 3309923)))) (node (node (node (node (lf 2483101701) (lf 3277173) (lf 2483101701) (lf 2483101701)) (node (lf 16308986035) (lf 92364614500392) (lf 16308986035) (lf 16308986035)) (node (lf 999917328870719638) (lf 13154902084) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7986896951) (lf 120959433146436) (lf 7986896951) (lf 7986896951))) (node (node (lf 13892722831) (lf 113260637044780) (lf 13892722831) (lf 13892722831)) (node (lf 16711688377) (lf 117659421818926) (lf 16711688377) (lf 16711688377)) (node (lf 1827023) (lf 1044946171204460618) (lf 1827023) (lf 1827023)) (node (lf 141304224522429) (lf 9003002015344788996178) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 221199) (lf 1008923977362178134) (lf 221199) (lf 221199)) (node (lf 1663171) (lf 131955220676686) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 6789167508031340363788) (lf 16577781927) (lf 16577781927)) (lf 3244301)) (node (node (lf 31338833158153) (lf 102259682131996) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912858300615) (lf 860280996443275272) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194287) (lf 129753378816036) (lf 16175194287) (lf 16175194287)) (lf 3342661))) (node (node (node (lf 13355901063) (lf 3506559) (lf 13355901063) (lf 13355901063)) (node (lf 1548453) (lf 1008901980485435436) (lf 1548453) (lf 1548453)) (node (lf 121510733439179) (lf 15838576735) (lf 121510733439179) (lf 121510733439179)) (node (lf 66528306077753) (lf 120960372670546) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 88520417976457) (lf 1008906383028650038) (lf 88520417976457) (lf 88520417976457)) (node (lf 7010609527555859234970) (lf 136351656640566) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892581) (lf 1062977062656868447) (lf 1892581) (lf 1892581)) (lf 115457138689183988937637950)) (node (node (lf 6509830173) (lf 8264898028930557345808) (lf 6509830173) (lf 6509830173)) (node (lf 127008023109831) (lf 138553095848026) (lf 127008023109831) (lf 127008023109831)) (node (lf 9150666052579048063144) (lf 7231952416195958210572) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3178789)) (node (node (lf 828755251310133384) (lf 117653516156956) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 44535523155985) (lf 12818939916) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507057856721) (lf 115459861659686) (lf 132507057856721) (lf 132507057856721)) (lf 3539279))) (node (node (node (lf 2885902347) (lf 1080953530431176720) (lf 2885902347) (lf 2885902347)) (node (lf 101717107859607) (lf 981890277923356716) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555816989) (lf 882808887433527356) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615675) (lf 8707746009480191049784) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159239) (lf 107215269232704) (lf 12282159239) (lf 12282159239)) (node (lf 11658900734477227884572) (lf 8265123232001670463546) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 7047258181) (lf 7674593206973476683784) (lf 7047258181) (lf 7047258181)) (lf 8658067569)) (node (node (lf 1368227) (lf 8265006115321614434320) (lf 1368227) (lf 1368227)) (node (lf 129207314800843) (lf 1135024762163740748) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250155) (lf 9002893890470824935436) (lf 16846250155) (lf 16846250155)) (lf 3391789)) (node (node (lf 8633913991695749628042) (lf 819747494782402600) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 131956429430990) (lf 860280998322323492) (lf 131956429430990) (lf 131956429430990)) (node (lf 16846332147) (lf 127554758180906) (lf 16846332147) (lf 16846332147)) (lf 3277149))) (node (node (node (lf 42334217707533) (lf 819747502097350696) (lf 42334217707533) (lf 42334217707533)) (node (lf 12953526455) (lf 136347495530540) (lf 12953526455) (lf 12953526455)) (node (lf 105181121531399715726983244) (lf 1044942878508122180) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 68727329366077) (lf 7674755369545411149892) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12550627467) (lf 15033983072) (lf 12550627467) (lf 12550627467)) (node (lf 11806208975238779568160) (lf 1135012667535818816) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443547813) (lf 8560226073697495678984) (lf 16443547813) (lf 16443547813)) (lf 17248952545)) (node (node (lf 100616656707719) (lf 92361929850908) (lf 100616656707719) (lf 100616656707719)) (node (lf 51132458688525) (lf 8265123247394833252438) (lf 51132458688525) (lf 51132458688525)) (node (lf 139104396091627) (lf 8560036937906308562980) (lf 139104396091627) (lf 139104396091627)) (lf 3506491)) (node (node (lf 11142328850567594819598) (lf 9150404808059149271080) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5704933445) (lf 1044925280483532836) (lf 5704933445) (lf 5704933445)) (node (lf 13724918087124272316500) (lf 120958627840056) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3309929))))) (node (node (node (node (node (lf 90117) (lf 3309933) (lf 90117) (lf 90117)) (node (lf 1071961176664260750) (lf 9150449844055423057960) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7852433477) (lf 882796792805621798) (lf 7852433477) (lf 7852433477)) (node (lf 16980549875) (lf 108864268189756) (lf 16980549875) (lf 16980549875))) (node (node (lf 9664831626) (lf 92369916166184) (lf 9664831626) (lf 9664831626)) (node (lf 12416639145) (lf 138546787287084) (lf 12416639145) (lf 12416639145)) (node (lf 138553499295962) (lf 909835982755938374) (lf 138553499295962) (lf 138553499295962)) (node (lf 114852565098911132447113276) (lf 8707800059272789360708) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 51131384569869) (lf 16913031292) (lf 51131384569869) (lf 51131384569869)) (node (lf 869299194305118368) (lf 688204) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7047274535) (lf 6789140486433576091660) (lf 7047274535) (lf 7047274535)) (lf 3219847)) (node (node (lf 8486322024707362447522) (lf 1134999473395925020) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 59929625501773) (lf 9298239994716249522262) (lf 59929625501773) (lf 59929625501773)) (node (lf 138554573168874) (lf 8707628904894762926116) (lf 138554573168874) (lf 138554573168874)) (lf 3408193))) (node (node (node (lf 1105927) (lf 3539321) (lf 1105927) (lf 1105927)) (node (lf 12685041829) (lf 1134999473396219944) (lf 12685041829) (lf 12685041829)) (node (lf 8120885333) (lf 13556768842) (lf 8120885333) (lf 8120885333)) (node (lf 16712130743) (lf 129755660517446) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892968591) (lf 123158389325868) (lf 13892968591) (lf 13892968591)) (node (lf 67623924949035) (lf 102266795671606) (lf 67623924949035) (lf 67623924949035)) (node (lf 123709890896033) (lf 990906273606893648) (lf 123709890896033) (lf 123709890896033)) (lf 9445872513900345131228)) (node (node (lf 1319055) (lf 1080987066810892384) (lf 1319055) (lf 1319055)) (node (lf 11953940565910645915652) (lf 15033172052) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 108807751488355205487820840) (lf 101164465455116) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3457297)) (node (node (lf 10920940896786378440712) (lf 1116998268757737500) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 131405532717255) (lf 891817738707189768) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040714415) (lf 8560226089090658467876) (lf 16040714415) (lf 16040714415)) (lf 3293511))) (node (node (node (lf 9740061023700435124228) (lf 89619861700624) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1499191) (lf 1116992771199516716) (lf 1499191) (lf 1499191)) (node (lf 138003542139035) (lf 891817741525762098) (lf 138003542139035) (lf 138003542139035)) (node (lf 136905775456441) (lf 129757942218856) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 936828446616682632) (lf 13087752250) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1548349) (lf 105565599039546) (lf 1548349) (lf 1548349)) (node (lf 1925351) (lf 76974940848136) (lf 1925351) (lf 1925351)) (lf 2105535)) (node (node (lf 1581217) (lf 79169937834000) (lf 1581217) (lf 1581217)) (node (lf 8486466157489704943750) (lf 138554572243056) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742795) (lf 9002839847275296391180) (lf 7315742795) (lf 7315742795)) (lf 3326245)) (node (node (lf 1044936279962452104) (lf 1117005965339246620) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 53331750395921) (lf 882782499154460684) (lf 53331750395921) (lf 53331750395921)) (node (lf 1085498367919587536) (lf 6936804525309719674918) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3227987))) (node (node (node (lf 13624254603) (lf 102265520603164) (lf 13624254603) (lf 13624254603)) (node (lf 7010591510958326464662) (lf 688172) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718605853) (lf 1062952873400983612) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599003) (lf 8707800052675719594040) (lf 16980599003) (lf 16980599003))) (node (node (lf 12416376969) (lf 1116998271643877440) (lf 12416376969) (lf 12416376969)) (node (lf 138551351550138) (lf 12885590080) (lf 138551351550138) (lf 138551351550138)) (node (lf 7852564549) (lf 7453250292487068925960) (lf 7852564549) (lf 7852564549)) (lf 8658034753)) (node (node (lf 88255274378863047984037892) (lf 117657408552976) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1053955576127045770) (lf 1117024657037197388) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129722712141) (lf 8707773006888699510796) (lf 62129722712141) (lf 62129722712141)) (lf 3506479)) (node (node (lf 59927477723179) (lf 927833887449907240) (lf 59927477723179) (lf 59927477723179)) (node (lf 131956429430928) (lf 882795693293994020) (lf 131956429430928) (lf 131956429430928)) (node (lf 16846315731) (lf 101167015591986) (lf 16846315731) (lf 16846315731)) (lf 3473761)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408241) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 63225610002451) (lf 11274977320) (lf 63225610002451) (lf 63225610002451)) (node (lf 7986667591) (lf 891817740988891178) (lf 7986667591) (lf 7986667591)) (node (lf 16980549861) (lf 120958896275516) (lf 16980549861) (lf 16980549861))) (node (node (lf 1171471) (lf 1134999476013858856) (lf 1171471) (lf 1171471)) (node (lf 1581241) (lf 1117015860944044076) (lf 1581241) (lf 1581241)) (node (lf 794719) (lf 1062958376529264710) (lf 794719) (lf 794719)) (node (lf 139105067180253) (lf 9003002007648207601732) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 85837127663781805736280076) (lf 131952334995532) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1153027620231119008) (lf 16107044940) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040927463) (lf 8707601870102859120652) (lf 16040927463) (lf 16040927463)) (lf 3350935)) (node (node (lf 1384489) (lf 136347495268380) (lf 1384489) (lf 1384489)) (node (lf 51132458639373) (lf 108864469721158) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584211051) (lf 107763145932836) (lf 7584211051) (lf 7584211051)) (lf 3522881))) (node (node (node (lf 9597689991) (lf 3391869) (lf 9597689991) (lf 9597689991)) (node (lf 16443138213) (lf 9150548923247225389096) (lf 16443138213) (lf 16443138213)) (node (lf 189122443133012) (lf 14094426194) (lf 189122443133012) (lf 189122443133012)) (node (lf 16577781943) (lf 129755928952906) (lf 16577781943) (lf 16577781943))) (node (node (lf 10035389073414974177288) (lf 138549404860460) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 103916399648939) (lf 864791189114060854) (lf 103916399648939) (lf 103916399648939)) (node (lf 1153045214564941984) (lf 1044950575089516626) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 9335178535360133824700)) (node (node (lf 1564827) (lf 1135043456478969976) (lf 1564827) (lf 1564827)) (node (lf 15302435010) (lf 119861129461846) (lf 15302435010) (lf 15302435010)) (node (lf 132506789404841) (lf 114358605185036) (lf 132506789404841) (lf 132506789404841)) (lf 3440925)) (node (node (lf 101716168335497) (lf 14362001436) (lf 101716168335497) (lf 101716168335497)) (node (lf 8191291231262545068174) (lf 990896930509520904) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577380161132323242088) (lf 8560054953404329705510) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3244363))) (node (node (node (lf 9731907719) (lf 10939924496) (lf 9731907719) (lf 9731907719)) (node (lf 30239992635415) (lf 102260219002924) (lf 30239992635415) (lf 30239992635415)) (node (lf 8191345281055680184474) (lf 909828286174543928) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445854497302812360888) (lf 8117414167024857743410) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3422740499) (lf 1008908582051905594) (lf 3422740499) (lf 3422740499)) (node (lf 33539064438813) (lf 117660227125306) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925315) (lf 6789140484234552836104) (lf 1925315) (lf 1925315)) (lf 2023663)) (node (node (lf 15101075617) (lf 95667175669776) (lf 15101075617) (lf 15101075617)) (node (lf 58829979639883) (lf 119852807913548) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040960235) (lf 8560136003903971360780) (lf 16040960235) (lf 16040960235)) (lf 3375401)) (node (node (lf 90068884532266470469812234) (lf 1080981565829988380) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12396644407632502292496) (lf 936825694683004940) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1990771) (lf 103365502009386) (lf 1990771) (lf 1990771)) (lf 3211609))) (node (node (node (lf 13624369291) (lf 10939367452) (lf 13624369291) (lf 13624369291)) (node (lf 9076653868811560468630) (lf 16107044908) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057741) (lf 909834883244310596) (lf 68725987057741) (lf 68725987057741)) (node (lf 16846250203) (lf 7453367414664683094076) (lf 16846250203) (lf 16846250203))) (node (node (lf 12416458889) (lf 13825761358) (lf 12416458889) (lf 12416458889)) (node (lf 516151) (lf 131954281152576) (lf 516151) (lf 516151)) (node (lf 16443580645) (lf 107761266884616) (lf 16443580645) (lf 16443580645)) (lf 17249050873)) (node (node (lf 125355601207458) (lf 136349106503696) (lf 125355601207458) (lf 125355601207458)) (node (lf 51132727140427) (lf 9150666037728258162766) (lf 51132727140427) (lf 51132727140427)) (node (lf 68727060930637) (lf 8707809035685718540300) (lf 68727060930637) (lf 68727060930637)) (lf 3424567)) (node (node (lf 59926403915789) (lf 1080956277062205480) (lf 59926403915789) (lf 59926403915789)) (node (lf 102158438002440724053245970) (lf 909817291058266148) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2007157) (lf 120958225186866) (lf 2007157) (lf 2007157)) (lf 3162467)))) (node (node (node (node (lf 1597579) (lf 3539313) (lf 1597579) (lf 1597579)) (node (lf 11289920815357025861650) (lf 131952670539816) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 118211661586583) (lf 12819300408) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147479) (lf 111063828348996) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731956875) (lf 1335340) (lf 9731956875) (lf 9731956875)) (node (lf 2039993) (lf 11677564974) (lf 2039993) (lf 2039993)) (node (lf 1843423) (lf 1004417079669555274) (lf 1843423) (lf 1843423)) (node (lf 141304224719069) (lf 8707800062571324244042) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 270351) (lf 1080977171206242382) (lf 270351) (lf 270351)) (node (lf 680003) (lf 117661569302606) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 8560036924712169029644) (lf 16040911047) (lf 16040911047)) (lf 3293449)) (node (node (lf 31338833174537) (lf 12214255644) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535523139655) (lf 630578720997998600) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194347) (lf 115459727441956) (lf 16175194347) (lf 16175194347)) (lf 3227973))) (node (node (node (lf 11208351879) (lf 3359103) (lf 11208351879) (lf 11208351879)) (node (lf 16443220153) (lf 9298239969427482083368) (lf 16443220153) (lf 16443220153)) (node (lf 51133398212635) (lf 15570821224) (lf 51133398212635) (lf 51133398212635)) (node (lf 66528440393833) (lf 127557308317776) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 79724190736521) (lf 100066497495094) (lf 79724190736521) (lf 79724190736521)) (node (lf 102816351084699) (lf 117659958689846) (lf 102816351084699) (lf 102816351084699)) (node (lf 942181) (lf 1044956066809110620) (lf 942181) (lf 942181)) (lf 1056863)) (node (node (lf 8191210140627507527822) (lf 7084306408210998558736) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12027736546106338197510) (lf 123159932829786) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136904835899561) (lf 129751768203276) (lf 136904835899561) (lf 136904835899561)) (lf 3359007)) (node (node (lf 128105521160357) (lf 16643981340) (lf 128105521160357) (lf 128105521160357)) (node (lf 1712209) (lf 738667311078342668) (lf 1712209) (lf 1712209)) (node (lf 132507192107217) (lf 108862791794726) (lf 132507192107217) (lf 132507192107217)) (lf 3359055))) (node (node (node (lf 1138699) (lf 89619862028304) (lf 1138699) (lf 1138699)) (node (lf 93696104730989123407757334) (lf 105558217064492) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810525) (lf 1062954527768805432) (lf 1810525) (lf 1810525)) (node (lf 1153058410180968632) (lf 7674728341350577111096) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1237127) (lf 12886237248) (lf 1237127) (lf 1237127)) (node (lf 68723839311917) (lf 136351925076026) (lf 68723839311917) (lf 68723839311917)) (node (lf 1876069) (lf 8560027915313891016712) (lf 1876069) (lf 1876069)) (lf 9445859000902036996286)) (node (node (lf 352291) (lf 102264245534736) (lf 352291) (lf 352291)) (node (lf 99740291179273090748661770) (lf 1008923970718318668) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943819) (lf 7748515293456293724172) (lf 16040943819) (lf 16040943819)) (lf 3244331)) (node (node (lf 1053944579064422562) (lf 1117015860944044060) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 123709085573265) (lf 1062926485121916940) (lf 123709085573265) (lf 123709085573265)) (node (lf 8255332403) (lf 114360618450986) (lf 8255332403) (lf 8255332403)) (lf 3490139))) (node (node (node (lf 15944059559941) (lf 131952334995484) (lf 15944059559941) (lf 15944059559941)) (node (lf 66524279136297) (lf 5637767212) (lf 66524279136297) (lf 66524279136297)) (node (lf 51132995575837) (lf 945863686705791044) (lf 51132995575837) (lf 51132995575837)) (node (lf 2072701) (lf 9003056046445689634876) (lf 2072701) (lf 2072701))) (node (node (lf 6107144219) (lf 14631067738) (lf 6107144219) (lf 6107144219)) (node (lf 1564855) (lf 963875879145537600) (lf 1564855) (lf 1564855)) (node (lf 15906676933) (lf 134149546344456) (lf 15906676933) (lf 15906676933)) (lf 17249018097)) (node (node (lf 88859811120682653817520134) (lf 8855401004873196158992) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59928551710789) (lf 1135024762163740756) (lf 59928551710789) (lf 59928551710789)) (node (lf 110016824881924623630434348) (lf 91270471270436) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3359035)) (node (node (lf 25841409253391) (lf 9150368779262130241576) (lf 25841409253391) (lf 25841409253391)) (node (lf 133055269986498) (lf 990896932388569124) (lf 133055269986498) (lf 133055269986498)) (node (lf 112434676557187077582389332) (lf 111063023042616) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3342691)))) (node (node (node (node (lf 4630585349) (lf 3309941) (lf 4630585349) (lf 4630585349)) (node (lf 1089973376620322978) (lf 963862685006004264) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1108007568553951382) (lf 13154115652) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986667575) (lf 127556503011396) (lf 7986667575) (lf 7986667575))) (node (node (lf 11745222795) (lf 10939433004) (lf 11745222795) (lf 11745222795)) (node (lf 16711622825) (lf 123156980039726) (lf 16711622825) (lf 16711622825)) (node (lf 1843297) (lf 1062960575552520266) (lf 1843297) (lf 1843297)) (node (lf 139104664527069) (lf 9003074072938827055186) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 778267) (lf 1080981569252753494) (lf 778267) (lf 778267)) (node (lf 1728707) (lf 136353267253326) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 6936741460621285212172) (lf 15503777959) (lf 15503777959)) (lf 3293453)) (node (node (lf 57728185999397) (lf 1116994970222805020) (lf 57728185999397) (lf 57728185999397)) (node (lf 131405666967755) (lf 12818907144) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040943823) (lf 134151425392676) (lf 16040943823) (lf 16040943823)) (lf 3162439))) (node (node (node (lf 13356032135) (lf 3539327) (lf 13356032135) (lf 13356032135)) (node (lf 16443220133) (lf 864791188308672556) (lf 16443220133) (lf 16443220133)) (node (lf 138003542139091) (lf 16376127604) (lf 138003542139091) (lf 138003542139091)) (node (lf 8121131065) (lf 129756465823826) (lf 8121131065) (lf 8121131065))) (node (node (lf 114908697043081) (lf 1080963977066709046) (lf 114908697043081) (lf 114908697043081)) (node (lf 9224227824150620029098) (lf 138550679928886) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925349) (lf 1099005865245966440) (lf 1925349) (lf 1925349)) (lf 2105595)) (node (node (lf 4362346513) (lf 8855193839290336739344) (lf 4362346513) (lf 4362346513)) (node (lf 1035945575865442498) (lf 131956428636256) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1080992019110461608) (lf 7453313345080875483148) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3195173)) (node (node (lf 1044936279962468516) (lf 119852807847964) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 62128917192783) (lf 9396019212) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419347153) (lf 120957419880486) (lf 141303419347153) (lf 141303419347153)) (lf 3211601))) (node (node (node (lf 5033517067) (lf 1134996725959720976) (lf 5033517067) (lf 5033517067)) (node (lf 135802102669479) (lf 1116998268757737516) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398294605) (lf 891817742196850748) (lf 51133398294605) (lf 51133398294605)) (node (lf 8255332443) (lf 9002893914660080746552) (lf 8255332443) (lf 8255332443))) (node (node (lf 14429642887) (lf 927847087293972544) (lf 14429642887) (lf 14429642887)) (node (lf 12953559227) (lf 9150566947541339553850) (lf 12953559227) (lf 12953559227)) (node (lf 7047258149) (lf 8560036922513145774088) (lf 7047258149) (lf 7047258149)) (lf 8658067553)) (node (node (lf 1400995) (lf 9150449830861283524624) (lf 1400995) (lf 1400995)) (node (lf 120410416439435) (lf 1008926169741606988) (lf 120410416439435) (lf 120410416439435)) (node (lf 15772246187) (lf 7453376395475658784780) (lf 15772246187) (lf 15772246187)) (lf 3457325)) (node (node (lf 33538124898341) (lf 837761893560320040) (lf 33538124898341) (lf 33538124898341)) (node (lf 123159329751184) (lf 12819136548) (lf 123159329751184) (lf 123159329751184)) (node (lf 16443662547) (lf 129753781469226) (lf 16443662547) (lf 16443662547)) (lf 3342685))) (node (node (node (lf 42334217805837) (lf 837761900606865448) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416639145) (lf 138546787221548) (lf 12416639145) (lf 12416639145)) (node (lf 105181121517887267174711324) (lf 1044942872669577284) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 68727329235005) (lf 7748542345840383574084) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698111115) (lf 16107462768) (lf 14698111115) (lf 14698111115)) (node (lf 96718788228421268288241696) (lf 8265105220901695832128) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15369543845) (lf 6125057699778824273932) (lf 15369543845) (lf 15369543845)) (lf 17248952513)) (node (node (lf 127005875314855) (lf 819747494782369820) (lf 127005875314855) (lf 127005875314855)) (node (lf 59928551710733) (lf 8855446079352376918102) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104396091621) (lf 93469494558756) (lf 139104396091621) (lf 139104396091621)) (lf 3522875)) (node (node (lf 131403384971431) (lf 102265856147496) (lf 131403384971431) (lf 131403384971431)) (node (lf 7852433491) (lf 1062954526426628132) (lf 7852433491) (lf 7852433491)) (node (lf 13724936101522781798484) (lf 127555697705016) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3342697))))) (node (node (node (node (node (lf 155653) (lf 3342701) (lf 155653) (lf 155653)) (node (lf 1071961176664227982) (lf 9298023796645367906344) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327672045637) (lf 12819185706) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104933028069) (lf 111063291478076) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9664831626) (lf 981877088682983464) (lf 9664831626) (lf 9664831626)) (node (lf 136901614297257) (lf 1008923970718318636) (lf 136901614297257) (lf 136901614297257)) (node (lf 16913244378) (lf 945864786217418822) (lf 16913244378) (lf 16913244378)) (node (lf 114852675792886373586534460) (lf 8117513256112264724548) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10478020867438799962124) (lf 113260637044812) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1153027620231151800) (lf 14362001484) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986798663) (lf 6936714439023520940044) (lf 7986798663) (lf 7986798663)) (lf 3285391)) (node (node (lf 8486285992611741450374) (lf 360476) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 51132727140365) (lf 9298276023513268551766) (lf 51132727140365) (lf 51132727140365)) (node (lf 138554371817700) (lf 97867541135396) (lf 138554371817700) (lf 138554371817700)) (lf 3440961))) (node (node (node (lf 2617319431) (lf 3187075) (lf 2617319431) (lf 2617319431)) (node (lf 1548467) (lf 8265069178910537269288) (lf 1548467) (lf 1548467)) (node (lf 8120967255) (lf 14966931530) (lf 8120967255) (lf 8120967255)) (node (lf 16577880279) (lf 114362765934666) (lf 16577880279) (lf 16577880279))) (node (node (lf 1187857) (lf 131952334995500) (lf 1187857) (lf 1187857)) (node (lf 94902964506261946789871642) (lf 837769591349788726) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 141302345474209) (lf 1062963868517261392) (lf 141302345474209) (lf 141302345474209)) (lf 9445872513900345131196)) (node (node (lf 1564833) (lf 1135030262339436640) (lf 1564833) (lf 1564833)) (node (lf 97926681115943859833552900) (lf 16107044948) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282160193960349040680) (lf 103363488743436) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3490065)) (node (node (lf 101716168335525) (lf 622620) (lf 101716168335525) (lf 101716168335525)) (node (lf 113813078204559) (lf 909832137216704520) (lf 113813078204559) (lf 113813078204559)) (node (lf 8855513644349823500462) (lf 93469628776486) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3342663))) (node (node (node (lf 1188972292462395396) (lf 819744752043212816) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 31339772796967) (lf 864793387331960876) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003407855819) (lf 909824987639660594) (lf 138003407855819) (lf 138003407855819)) (node (lf 141303956283625) (lf 134155988795496) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 936836693155233932) (lf 102265520750650) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 35738222026797) (lf 864793388137316410) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990887) (lf 8559919828922833928200) (lf 1990887) (lf 1990887)) (lf 2056439)) (node (node (lf 1843361) (lf 927820693310373904) (lf 1843361) (lf 1843361)) (node (lf 1663051) (lf 138555109113976) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 7231970430594467725324) (lf 7315742763) (lf 7315742763)) (lf 3162407)) (node (node (lf 1400875) (lf 119852807913500) (lf 1400875) (lf 1400875)) (node (lf 62127843418129) (lf 1004410478438940684) (lf 62127843418129) (lf 62127843418129)) (node (lf 1153054011731837136) (lf 8560118003799113007142) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3277139))) (node (node (node (lf 11476787339) (lf 105564055535644) (lf 11476787339) (lf 11476787339)) (node (lf 9076653869361651925158) (lf 14362001452) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555767885) (lf 891820491177246788) (lf 53332555767885) (lf 53332555767885)) (node (lf 16980598971) (lf 9002947957855609290808) (lf 16980598971) (lf 16980598971))) (node (node (lf 1319049) (lf 1135012670153392192) (lf 1319049) (lf 1319049)) (node (lf 1564735) (lf 117660629778496) (lf 1564735) (lf 1564735)) (node (lf 7852564517) (lf 97865662087176) (lf 7852564517) (lf 7852564517)) (lf 8657969249)) (node (node (lf 10773348921001831055364) (lf 119856431841296) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1053962173196812426) (lf 963883575726997582) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 68726792478797) (lf 9002920912068589207564) (lf 68726792478797) (lf 68726792478797)) (lf 3522863)) (node (node (lf 59926403964941) (lf 92364614238248) (lf 59926403964941) (lf 59926403964941)) (node (lf 50033618231379) (lf 891817740586237988) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315699) (lf 103366038880306) (lf 16846315699) (lf 16846315699)) (lf 3490145)))) (node (node (node (node (lf 1138823) (lf 3457393) (lf 1138823) (lf 1138823)) (node (lf 63225878437907) (lf 117659019165736) (lf 63225878437907) (lf 63225878437907)) (node (lf 5839052823) (lf 909820589593149482) (lf 5839052823) (lf 5839052823)) (node (lf 1135043461982863588) (lf 127555966140476) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3154255887) (lf 100066497314860) (lf 3154255887) (lf 3154255887)) (node (lf 16711688377) (lf 1117024657037197356) (lf 16711688377) (lf 16711688377)) (node (lf 778331) (lf 1062958370959122502) (lf 778331) (lf 778331)) (node (lf 139105067180221) (lf 9003074065242245660740) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10478164998020038606860) (lf 138549404860492) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 565315) (lf 16643981388) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 6272640659568023879692) (lf 16577798375) (lf 16577798375)) (lf 3178761)) (node (node (lf 31338833174565) (lf 11677319196) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928551661581) (lf 120959097626716) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584211023) (lf 108862657576996) (lf 7584211023) (lf 7584211023)) (lf 3547567))) (node (node (node (lf 10134560903) (lf 3416479) (lf 10134560903) (lf 10134560903)) (node (lf 2007219) (lf 9150566937645734903848) (lf 2007219) (lf 2007219)) (node (lf 1794139) (lf 14093639762) (lf 1794139) (lf 1794139)) (node (lf 16577650871) (lf 134153975529546) (lf 16577650871) (lf 16577650871))) (node (node (lf 10035389081661512728588) (lf 11678277678) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 138001394393267) (lf 12214435894) (lf 138001394393267) (lf 138001394393267)) (node (lf 9445746397716005126304) (lf 1044950569250971730) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 9445872510601273245884)) (node (node (lf 1237135) (lf 9663905808) (lf 1237135) (lf 1237135)) (node (lf 1630279) (lf 123159664394326) (lf 1630279) (lf 1630279)) (node (lf 136904835915945) (lf 115458116829196) (lf 136904835915945) (lf 136904835915945)) (lf 3473693)) (node (node (lf 128105521160359) (lf 14630469660) (lf 128105521160359) (lf 128105521160359)) (node (lf 8781650092566125297806) (lf 1062954524547579912) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13577380161132323242064) (lf 101166210285606) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3260747))) (node (node (node (lf 11342520455) (lf 13087408144) (lf 11342520455) (lf 11342520455)) (node (lf 65424633258023) (lf 1116994970222805036) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029675162) (lf 936849883938816056) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058410315284664) (lf 8560136028093227171896) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5570453523) (lf 1080966176089964602) (lf 5570453523) (lf 5570453523)) (node (lf 68723570860077) (lf 119859250413626) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925283) (lf 7305649318299359805448) (lf 1925283) (lf 1925283)) (lf 2023615)) (node (node (lf 1335331) (lf 7084369458605781860368) (lf 1335331) (lf 1335331)) (node (lf 50033081278475) (lf 123151745450060) (lf 50033081278475) (lf 50033081278475)) (node (lf 16846266603) (lf 8707709956493916209164) (lf 16846266603) (lf 16846266603)) (lf 3424553)) (node (node (lf 129205167055019) (lf 1117012562409111580) (lf 129205167055019) (lf 129205167055019)) (node (lf 12396716465226540220432) (lf 945832893937762316) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 7852679251) (lf 107763548586026) (lf 7852679251) (lf 7852679251)) (lf 3277145))) (node (node (node (lf 13624500363) (lf 113260637044764) (lf 13624500363) (lf 13624500363)) (node (lf 1515577) (lf 16643981356) (lf 1515577) (lf 1515577)) (node (lf 53332555702301) (lf 1004413780731969604) (lf 53332555702301) (lf 53332555702301)) (node (lf 16846250171) (lf 7748515319844572790844) (lf 16846250171) (lf 16846250171))) (node (node (lf 101165808402568) (lf 13826023502) (lf 101165808402568) (lf 101165808402568)) (node (lf 516143) (lf 136352327729216) (lf 516143) (lf 516143)) (node (lf 15638241477) (lf 114358336749576) (lf 15638241477) (lf 15638241477)) (lf 17249050865)) (node (node (lf 1368103) (lf 138548129792016) (lf 1368103) (lf 1368103)) (node (lf 59928820162635) (lf 1008923970718318676) (lf 59928820162635) (lf 59928820162635)) (node (lf 68727060930605) (lf 9002956940865608237068) (lf 68727060930605) (lf 68727060930605)) (lf 3522871)) (node (node (lf 59927477723149) (lf 1116985074618040360) (lf 59927477723149) (lf 59927477723149)) (node (lf 102158438020456222074355730) (lf 936838888822538276) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66528306159701) (lf 103366441533496) (lf 66528306159701) (lf 66528306159701)) (lf 3195235)))) (node (node (node (node (lf 106663500660870) (lf 3178869) (lf 106663500660870) (lf 106663500660870)) (node (lf 12550856883) (lf 136350717116456) (lf 12550856883) (lf 12550856883)) (node (lf 135804116066455) (lf 12819333180) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147447) (lf 114362363281476) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731956871) (lf 1597484) (lf 9731956871) (lf 9731956871)) (node (lf 12953526441) (lf 113261375242286) (lf 12953526441) (lf 12953526441)) (node (lf 1827035) (lf 945866978798223434) (lf 1827035) (lf 1827035)) (node (lf 141304224653533) (lf 8707809069770579001418) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 778273) (lf 1135020366734786638) (lf 778273) (lf 778273)) (node (lf 1614019) (lf 119860592590926) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 93467883945996) (lf 16040911015) (lf 16040911015)) (lf 3326217)) (node (node (lf 57728185999399) (lf 1116992771199516700) (lf 57728185999399) (lf 57728185999399)) (node (lf 100949364644900102929465358) (lf 860277697908342792) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194343) (lf 120957285662756) (lf 16175194343) (lf 16175194343)) (lf 3260741))) (node (node (node (lf 13355835527) (lf 3383707) (lf 13355835527) (lf 13355835527)) (node (lf 1515685) (lf 11677319212) (lf 1515685) (lf 1515685)) (node (lf 104576584825608357357961242) (lf 15570108511) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926621122665) (lf 129756331606096) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 114908697059469) (lf 927841589735833654) (lf 114908697059469) (lf 114908697059469)) (node (lf 138001260109995) (lf 123157516910646) (lf 138001260109995) (lf 138001260109995)) (node (lf 942183) (lf 1062970471157170268) (lf 942183) (lf 942183)) (lf 1007727)) (node (node (lf 2214830097) (lf 92368640737296) (lf 2214830097) (lf 2214830097)) (node (lf 12027736550504384708614) (lf 131956025983066) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136905372803241) (lf 134149814779916) (lf 136905372803241) (lf 136905372803241)) (lf 3473695)) (node (node (lf 128104447385737) (lf 16912449564) (lf 128104447385737) (lf 128104447385737)) (node (lf 53331750412365) (lf 747674510333100044) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192074449) (lf 111061815083046) (lf 132507192074449) (lf 132507192074449)) (lf 3408207))) (node (node (node (lf 2885787659) (lf 981874338628845584) (lf 2885787659) (lf 2885787659)) (node (lf 101717107957927) (lf 927847081589604396) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555817037) (lf 1098983324787834936) (lf 53332555817037) (lf 53332555817037)) (node (lf 2056315) (lf 7748515317645549535288) (lf 2056315) (lf 2056315))) (node (node (lf 1499287) (lf 13087801408) (lf 1499287) (lf 1499287)) (node (lf 68723839311901) (lf 138550948364346) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315726437) (lf 91268592222216) (lf 7315726437) (lf 7315726437)) (lf 2105473)) (node (node (lf 417827) (lf 105562780467216) (lf 417827) (lf 417827)) (node (lf 99740291233316286277107722) (lf 1080981565829988428) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943787) (lf 8117450174931155845132) (lf 16040943787) (lf 16040943787)) (lf 3309867)) (node (node (lf 1053937981793255562) (lf 1135043453861691420) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 132505178595473) (lf 1062972117002059788) (lf 132505178595473) (lf 132505178595473)) (node (lf 7718199347) (lf 115460130095146) (lf 7718199347) (lf 7718199347)) (lf 3178845))) (node (node (node (lf 24740957921293) (lf 138549404860444) (lf 24740957921293) (lf 24740957921293)) (node (lf 66524816023593) (lf 123151745384492) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725718556701) (lf 945863680263340100) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727732019293) (lf 7453376426261984362564) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 3959644179) (lf 14631329882) (lf 3959644179) (lf 3959644179)) (node (lf 1564847) (lf 1116998268757835840) (lf 1564847) (lf 1564847)) (node (lf 15906676901) (lf 6936804508817045258248) (lf 15906676901) (lf 15906676901)) (lf 17249018081)) (node (node (lf 100617059377319) (lf 9150548910053085855760) (lf 100617059377319) (lf 100617059377319)) (node (lf 42336231399437) (lf 1135026961187029076) (lf 42336231399437) (lf 42336231399437)) (node (lf 110016824868412175078228012) (lf 6789149506826970382372) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3391803)) (node (node (lf 61026049810471) (lf 100066832859176) (lf 61026049810471) (lf 61026049810471)) (node (lf 133055538421954) (lf 990882084351082532) (lf 133055538421954) (lf 133055538421954)) (node (lf 13724936103172250681444) (lf 114361557975096) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3178857)))) (node (node (node (node (lf 2483134469) (lf 3342709) (lf 2483134469) (lf 2483134469)) (node (lf 12685090995) (lf 1008898681950797864) (lf 12685090995) (lf 12685090995)) (node (lf 1108007568553853078) (lf 14966882372) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712130803) (lf 129755526299716) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892706443) (lf 117658683621420) (lf 13892706443) (lf 13892706443)) (node (lf 1531963) (lf 131953073193006) (lf 1531963) (lf 1531963)) (node (lf 6510321745) (lf 1062960569982378058) (lf 6510321745) (lf 6510321745)) (lf 139104664527037)) (node (node (lf 86441664369572614215221262) (lf 1008926174237950042) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1613893) (lf 138552290541646) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 7453250294686092181516) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326221)) (node (node (lf 57727112224777) (lf 12885426204) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912858300559) (lf 860285394489851912) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040943791) (lf 8560118002699601379364) (lf 16040943791) (lf 16040943791)) (lf 3211591))) (node (node (node (lf 1122313) (lf 92369916026920) (lf 1122313) (lf 1122313)) (node (lf 2007229) (lf 12214255660) (lf 2007229) (lf 2007229)) (node (lf 121510733439131) (lf 16375513183) (lf 121510733439131) (lf 121510733439131)) (node (lf 8121032761) (lf 127558113624156) (lf 8121032761) (lf 8121032761))) (node (node (lf 114909770817677) (lf 1135007172595253302) (lf 114909770817677) (lf 114909770817677)) (node (lf 9224227824150620029082) (lf 1116992771199696950) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990885) (lf 1099008064269221996) (lf 1990885) (lf 1990885)) (lf 2105591)) (node (node (lf 6509830161) (lf 9150341744470226436112) (lf 6509830161) (lf 6509830161)) (node (lf 963883583311200390) (lf 136354475212896) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1117020816129425576) (lf 7674674273965792755724) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3227941)) (node (node (lf 1044928033423917192) (lf 136347495530524) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 53331750412305) (lf 801717705861644300) (lf 53331750412305) (lf 53331750412305)) (node (lf 141303419314385) (lf 127554489745446) (lf 141303419314385) (lf 141303419314385)) (lf 3244369))) (node (node (node (lf 9597722763) (lf 92369915805724) (lf 9597722763) (lf 9597722763)) (node (lf 100617327796375) (lf 1135012667535654956) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398294557) (lf 909830485197799484) (lf 51133398294557) (lf 51133398294557)) (node (lf 8255135803) (lf 7674755362948341383224) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429905047) (lf 981890282822516800) (lf 14429905047) (lf 14429905047)) (node (lf 139101174472891) (lf 8855446063959214129210) (lf 139101174472891) (lf 139101174472891)) (node (lf 7852630117) (lf 93467615510536) (lf 7852630117) (lf 7852630117)) (lf 8658067521)) (node (node (lf 1466531) (lf 9664299024) (lf 1466531) (lf 1466531)) (node (lf 129206509461643) (lf 1135026961187029068) (lf 129206509461643) (lf 129206509461643)) (node (lf 9224444023324234301610) (lf 7674755338759085572108) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359023)) (node (node (lf 24741897609229) (lf 864783491727196200) (lf 24741897609229) (lf 24741897609229)) (node (lf 131955422773392) (lf 860288694903832612) (lf 131955422773392) (lf 131955422773392)) (node (lf 16443662515) (lf 134151828045866) (lf 16443662515) (lf 16443662515)) (lf 3318163))) (node (node (node (lf 81000834017446539126980612) (lf 864783498371137576) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1515703) (lf 1008919572671741996) (lf 1515703) (lf 1515703)) (node (lf 139103322218715) (lf 1062957271447494724) (lf 139103322218715) (lf 139103322218715)) (node (lf 68726792364093) (lf 8117477227315245695044) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698373275) (lf 16107724912) (lf 14698373275) (lf 14698373275)) (node (lf 11806492703664705601568) (lf 8855401031261475225664) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 9003074085041038983332) (lf 6272631652368769122316) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 17248821441)) (node (node (lf 100617059360903) (lf 864783491727163420) (lf 100617059360903) (lf 100617059360903)) (node (lf 51132727140421) (lf 9150593984532266614870) (lf 51132727140421) (lf 51132727140421)) (node (lf 1135039063399416036) (lf 6936741473815424745508) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3277117)) (node (node (lf 131403384938639) (lf 9150422822457658785832) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135158341) (lf 1062939679261450276) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724936103172250566740) (lf 129754720993336) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 3178861))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 286725) (lf 286725)) (node (lf 8781505959233624260750) (lf 11274911784) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1761367) (lf 882810541734133802) (lf 1761367) (lf 1761367)) (node (lf 16980582645) (lf 114361826410556) (lf 16980582645) (lf 16980582645))) (node (node (lf 1155210) (lf 1008898686447255592) (lf 1155210) (lf 1155210)) (node (lf 16711622839) (lf 1008926169741606956) (lf 16711622839) (lf 16711622839)) (node (lf 16913268957) (lf 945864779774967878) (lf 16913268957) (lf 16913268957)) (node (lf 139105067245805) (lf 8707809066472044118084) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10478164982626875817996) (lf 119857706909772) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 9445602264933595545760) (lf 14630469708) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7986798631) (lf 7674584201973245181964) (lf 7986798631) (lf 7986798631)) (lf 3318163)) (node (node (lf 8486322021408760414342) (lf 5100634140) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59928820162573) (lf 9150666047623862812768) (lf 59928820162573) (lf 59928820162573)) (node (lf 138554573168868) (lf 101166076067876) (lf 138554573168868) (lf 138554573168868)) (lf 3473729))) (node (node (node (lf 4764803079) (lf 3219847) (lf 4764803079) (lf 4764803079)) (node (lf 16443220147) (lf 8855364989270316662824) (lf 16443220147) (lf 16443220147)) (node (lf 8120967253) (lf 13960208464) (lf 8120967253) (lf 8120967253)) (node (lf 16577880247) (lf 120959835799626) (lf 16577880247) (lf 16577880247))) (node (node (lf 44531361882121) (lf 136350381572140) (lf 44531361882121) (lf 44531361882121)) (node (lf 94905178124558541550665754) (lf 8043618185729653817398) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1153045214564942032) (lf 1062972121565462608) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 9445872513900345000124)) (node (node (lf 1269911) (lf 1117024659922944112) (lf 1269911) (lf 1269911)) (node (lf 1614018) (lf 16643981396) (lf 1614018) (lf 1614018)) (node (lf 13282196222757368004648) (lf 107761535320076) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3522833)) (node (node (lf 92919941079177) (lf 13825064988) (lf 92919941079177) (lf 92919941079177)) (node (lf 131405532684431) (lf 909801897895477256) (lf 131405532684431) (lf 131405532684431)) (node (lf 1974385) (lf 6567806593440074252326) (lf 1974385) (lf 1974385)) (lf 3162443))) (node (node (node (lf 1188972292932182022) (lf 837759150552727568) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 31339772796951) (lf 12482723884) (lf 31339772796951) (lf 31339772796951)) (node (lf 120410684874907) (lf 1044940128856637490) (lf 120410684874907) (lf 120410684874907)) (node (lf 141303956185273) (lf 134156257230956) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 936836693155233928) (lf 927843788759089210) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 35738222026781) (lf 9150449853951027707962) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892515) (lf 6125057697579801018376) (lf 1892515) (lf 1892515)) (lf 2056431)) (node (node (lf 12953329809) (lf 79170474704912) (lf 12953329809) (lf 12953329809)) (node (lf 50033081294923) (lf 1080977167783411788) (lf 50033081294923) (lf 50033081294923)) (node (lf 8255266859) (lf 7453331359479384997900) (lf 8255266859) (lf 8255266859)) (lf 3309863)) (node (node (lf 32438747504683) (lf 138546787287068) (lf 32438747504683) (lf 32438747504683)) (node (lf 62128917192721) (lf 891789698409218060) (lf 62128917192721) (lf 62128917192721)) (node (lf 1153054011731804368) (lf 8560226090190170095654) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3342675))) (node (node (node (lf 13624270987) (lf 1335324) (lf 13624270987) (lf 13624270987)) (node (lf 9076653869361651925142) (lf 14630469676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057749) (lf 891820484734795844) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846315739) (lf 8117513249515194957880) (lf 16846315739) (lf 16846315739))) (node (node (lf 1515681) (lf 1335372) (lf 1515681) (lf 1515681)) (node (lf 532543) (lf 119859653066816) (lf 532543) (lf 532543)) (node (lf 6778560549) (lf 101164197019656) (lf 6778560549) (lf 6778560549)) (lf 8657969217)) (node (node (lf 10773348923200854310916) (lf 123154966773776) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8634058124478159274122) (lf 9150548944137946316878) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 59930564993069) (lf 8117504218126684389388) (lf 59930564993069) (lf 59930564993069)) (lf 3162419)) (node (node (lf 33538124849165) (lf 981877083783659560) (lf 33538124849165) (lf 33538124849165)) (node (lf 63227757748243) (lf 891802892548751396) (lf 63227757748243) (lf 63227757748243)) (node (lf 16309182643) (lf 107764085456946) (lf 16309182643) (lf 16309182643)) (lf 3514795)))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 1335431) (lf 1335431)) (node (lf 11289920815357227327522) (lf 119858042454056) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 103367511432038389123694614) (lf 936842187357421610) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023543) (lf 129754989428796) (lf 2023543) (lf 2023543))) (node (node (lf 5301739535) (lf 102265520603180) (lf 5301739535) (lf 5301739535)) (node (lf 1515689) (lf 1135043453861691436) (lf 1515689) (lf 1515689)) (node (lf 778327) (lf 1098987173548294214) (lf 778327) (lf 778327)) (node (lf 139105067049149) (lf 8707773038774536716358) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10478164998020239958028) (lf 981897979403911246) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 581699) (lf 16912449612) (lf 581699) (lf 581699)) (node (lf 15638257863) (lf 91268860657676) (lf 15638257863) (lf 15638257863)) (lf 3211529)) (node (node (lf 22542605918217) (lf 95662612267036) (lf 22542605918217) (lf 22542605918217)) (node (lf 59929625468941) (lf 129755190755423) (lf 59929625468941) (lf 59929625468941)) (node (lf 7584210991) (lf 111061680865316) (lf 7584210991) (lf 7584210991)) (lf 3178821))) (node (node (node (lf 11208302727) (lf 3506557) (lf 11208302727) (lf 11208302727)) (node (lf 12685090981) (lf 8855446054063609479208) (lf 12685090981) (lf 12685090981)) (node (lf 67626206978131) (lf 14765514844) (lf 67626206978131) (lf 67626206978131)) (node (lf 9150697582724241866934) (lf 115462680232016) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10035389081661512728584) (lf 837769597188259894) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 103916399583387) (lf 113261912113206) (lf 103916399583387) (lf 103916399583387)) (node (lf 1153045214564843680) (lf 1062964973599031378) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 1056891)) (node (node (lf 1564823) (lf 756683905188560912) (lf 1564823) (lf 1564823)) (node (lf 12027736550504854511682) (lf 131955757547606) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136905372803301) (lf 120955675049996) (lf 136905372803301) (lf 136905372803301)) (lf 3490077)) (node (node (lf 128104447402121) (lf 15033171996) (lf 128104447402121) (lf 128104447402121)) (node (lf 8781650092566125265038) (lf 1062924286098661384) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13577380161132323209296) (lf 103365233573926) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3293515))) (node (node (node (lf 11342585993) (lf 89619861962768) (lf 11342585993) (lf 11342585993)) (node (lf 65424633159703) (lf 1135009369000722476) (lf 65424633159703) (lf 65424633159703)) (node (lf 9224371956933029609626) (lf 945860937456959544) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1121531563521933496) (lf 9002857885863061717048) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1237015) (lf 1116994973108994106) (lf 1237015) (lf 1237015)) (node (lf 68723570860061) (lf 123157785346106) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990819) (lf 7453223270889304653832) (lf 1990819) (lf 1990819)) (lf 1958111)) (node (node (lf 303139) (lf 100065222246416) (lf 303139) (lf 303139)) (node (lf 99740291233317385855918146) (lf 136347495596108) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 15906726091) (lf 7453367388276404027404) (lf 15906726091) (lf 15906726091)) (lf 3457321)) (node (node (lf 129204361715851) (lf 1135026961187029020) (lf 129204361715851) (lf 129204361715851)) (node (lf 12396716473473078755344) (lf 990868890211549196) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 7852679219) (lf 108863060230186) (lf 7852679219) (lf 7852679219)) (lf 3359067))) (node (node (node (lf 7453250302387237781643) (lf 119857706909724) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 35737953558569) (lf 16912449580) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725987057693) (lf 936856481008582724) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846119099) (lf 7748542341442337062972) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269787) (lf 1597524) (lf 1269787) (lf 1269787)) (node (lf 1581247) (lf 138551351017536) (lf 1581247) (lf 1581247)) (node (lf 15638241445) (lf 127552476479496) (lf 15638241445) (lf 15638241445)) (lf 17249050849)) (node (node (lf 30239724216359) (lf 963849490866536464) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535388921869) (lf 1080981565829988436) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129722466349) (lf 8707854071681992327180) (lf 62129722466349) (lf 62129722466349)) (lf 3178809)) (node (node (lf 11068532865973856059404) (lf 1134999473395957800) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 133605361377491) (lf 945860936114782244) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867093) (lf 107764488110136) (lf 68727597867093) (lf 68727597867093)) (lf 3260771)))) (node (node (node (node (lf 872488965) (lf 3195253) (lf 872488965) (lf 872488965)) (node (lf 16308953267) (lf 138549740404776) (lf 16308953267) (lf 16308953267)) (node (lf 1108007568553951430) (lf 12617244732) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7986896983) (lf 115461874925636) (lf 7986896983) (lf 7986896983))) (node (node (lf 11745239183) (lf 10939367468) (lf 11745239183) (lf 11745239183)) (node (lf 136902151184553) (lf 11677630510) (lf 136902151184553) (lf 136902151184553)) (node (lf 1827031) (lf 990902975072010314) (lf 1827031) (lf 1827031)) (node (lf 141304224653501) (lf 9002956974950468698186) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 221207) (lf 1008923975214694486) (lf 221207) (lf 221207)) (node (lf 1630403) (lf 123159127523406) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 6567806579146423091212) (lf 16577781959) (lf 16577781959)) (lf 3178765)) (node (node (lf 57727112241161) (lf 12482723868) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644900102929432590) (lf 738665112055087112) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194319) (lf 127554355527716) (lf 16175194319) (lf 16175194319)) (lf 3293509))) (node (node (node (lf 11208417415) (lf 3408255) (lf 11208417415) (lf 11208417415)) (node (lf 2007225) (lf 95663149137964) (lf 2007225) (lf 2007225)) (node (lf 104576584825608357357895706) (lf 15839256684) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8121131113) (lf 134154378182736) (lf 8121131113) (lf 8121131113))) (node (node (lf 114908697059465) (lf 963870386754863158) (lf 114908697059465) (lf 114908697059465)) (node (lf 138001260044443) (lf 131953610063926) (lf 138001260044443) (lf 138001260044443)) (node (lf 106994141370981130044981282) (lf 1062970465587028060) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1007711)) (node (node (lf 4362346525) (lf 7600815242275805528080) (lf 4362346525) (lf 4362346525)) (node (lf 98531217821735768159698950) (lf 136354072559706) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1117024664621465828) (lf 6936777489418304241676) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3490079)) (node (node (lf 128105521160329) (lf 5637767196) (lf 128105521160329) (lf 128105521160329)) (node (lf 62127843434573) (lf 765688908842614796) (lf 62127843434573) (lf 62127843434573)) (node (lf 141303419347177) (lf 114360350015526) (lf 141303419347177) (lf 141303419347177)) (lf 3490127))) (node (node (node (lf 5033271307) (lf 1008895936393117712) (lf 5033271307) (lf 5033271307)) (node (lf 135802102669491) (lf 105558753935404) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057755) (lf 882810542942093372) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389615707) (lf 8117450199120411656248) (lf 8389615707) (lf 8389615707))) (node (node (lf 1761431) (lf 105564055633984) (lf 1761431) (lf 1761431)) (node (lf 68723570745373) (lf 8265105217603160948794) (lf 68723570745373) (lf 68723570745373)) (node (lf 7852597349) (lf 6789149491433807593480) (lf 7852597349) (lf 7852597349)) (lf 8658067577)) (node (node (lf 1351843) (lf 864770298393133072) (lf 1351843) (lf 1351843)) (node (lf 99740291233317385788735498) (lf 1117010363385823308) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846250187) (lf 8707745985290935238668) (lf 16846250187) (lf 16846250187)) (lf 3375405)) (node (node (lf 1053944578863022218) (lf 783718697226567720) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 132506252353681) (lf 1098983321835044876) (lf 132506252353681) (lf 132506252353681)) (node (lf 16577896691) (lf 120957688315946) (lf 16577896691) (lf 16577896691)) (lf 3244381))) (node (node (node (lf 42333143965709) (lf 92369915838504) (lf 42333143965709) (lf 42333143965709)) (node (lf 1405189058262908968) (lf 131948912148524) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 68725718491165) (lf 990899676537126980) (lf 68725718491165) (lf 68725718491165)) (node (lf 68727329366109) (lf 8707755023276515573828) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6107389979) (lf 15033720928) (lf 6107389979) (lf 6107389979)) (node (lf 1581121) (lf 7896134310629814681664) (lf 1581121) (lf 1581121)) (node (lf 16443547845) (lf 8560117987306438590472) (lf 16443547845) (lf 16443547845)) (lf 17249018049)) (node (node (lf 96218610196615) (lf 9298122862643030704144) (lf 96218610196615) (lf 96218610196615)) (node (lf 59929625469003) (lf 1135043453861691476) (lf 59929625469003) (lf 59929625469003)) (node (lf 110016824881924623227781164) (lf 7674593222366639472676) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3473723)) (node (node (lf 11142328850567594852366) (lf 819747496258879528) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 6241820755) (lf 1044940127917113380) (lf 6241820755) (lf 6241820755)) (node (lf 13724936103172250681428) (lf 115461069619256) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 3211625)))) (node (node (node (node (lf 4630618117) (lf 3252619) (lf 4630618117) (lf 4630618117)) (node (lf 1515699) (lf 1080956277062467624) (lf 1515699) (lf 1515699)) (node (lf 9076798001593970114710) (lf 13289119814) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130791) (lf 134153572876356) (lf 16712130791) (lf 16712130791))) (node (node (lf 11745222791) (lf 119857706909740) (lf 11745222791) (lf 11745222791)) (node (lf 33539064487979) (lf 136351119769646) (lf 33539064487979) (lf 33539064487979)) (node (lf 106390194929471084095471648) (lf 1062972121162809418) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 139104664395965)) (node (node (lf 1319067) (lf 1080983768276009050) (lf 1319067) (lf 1319067)) (node (lf 11953940565911115702338) (lf 14362001492) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1908841) (lf 7674611223571009454092) (lf 1908841) (lf 1908841)) (lf 3375377)) (node (node (lf 57728185999369) (lf 105558217064476) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405666967751) (lf 860288693024784392) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040911055) (lf 8560136017098110894116) (lf 16040911055) (lf 16040911055)) (lf 3227975))) (node (node (node (lf 9740061023700435124228) (lf 89619861569552) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 2007205) (lf 100061195714604) (lf 2007205) (lf 2007205)) (node (lf 138003542139083) (lf 882810542271004722) (lf 138003542139083) (lf 138003542139083)) (node (lf 113643749955258445950943288) (lf 129757136912476) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 114909770817673) (lf 864793393975787578) (lf 114909770817673) (lf 114909770817673)) (node (lf 9224227824150619963546) (lf 7896134305132256542774) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876163) (lf 6051162634893771505672) (lf 1876163) (lf 1876163)) (lf 2105583)) (node (node (lf 6510092321) (lf 864770297587662864) (lf 6510092321) (lf 6510092321)) (node (lf 1035941177349128326) (lf 138553498501216) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1117024664621465768) (lf 8560117989505461846028) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3260709)) (node (node (lf 8560118005452542083208) (lf 138546787221532) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 62127843434513) (lf 828739303625916428) (lf 62127843434513) (lf 62127843434513)) (node (lf 9445818464107210014928) (lf 129753513033766) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3162451))) (node (node (node (lf 10403029131) (lf 10939105308) (lf 10403029131) (lf 10403029131)) (node (lf 135801968418983) (lf 622636) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605901) (lf 945859282216828988) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980599027) (lf 8707773031077955321912) (lf 16980599027) (lf 16980599027))) (node (node (lf 1237129) (lf 1008911880586788928) (lf 1237129) (lf 1237129)) (node (lf 16980091067) (lf 12885524544) (lf 16980091067) (lf 16980091067)) (node (lf 7315693637) (lf 6789167505832317108232) (lf 7315693637) (lf 7315693637)) (lf 8658034801)) (node (node (lf 1351717) (lf 113259361976336) (lf 1351717) (lf 1351717)) (node (lf 1053962173398212802) (lf 1080987063388209228) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1941613) (lf 7748542315054057996300) (lf 1941613) (lf 1941613)) (lf 3408175)) (node (node (lf 59926403964965) (lf 11274649640) (lf 59926403964965) (lf 59926403964965)) (node (lf 1080987069898670224) (lf 846766896274964516) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16577880275) (lf 6789203553321033809962) (lf 16577880275) (lf 16577880275)) (lf 3375457))) (node (node (node (lf 81000834017453136196747268) (lf 11275624488) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16711622839) (lf 123151745450028) (lf 16711622839) (lf 16711622839)) (node (lf 15034196186) (lf 1062972120760156228) (lf 15034196186) (lf 15034196186)) (node (lf 114852675792889672658288700) (lf 8707773037675025088580) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 119859250946186) (lf 16644595832) (lf 119859250946186) (lf 119859250946186)) (node (lf 11806492703664705568800) (lf 9298276011418640646208) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892455) (lf 90169349013516) (lf 1892455) (lf 1892455)) (lf 3162371)) (node (node (lf 127005338427527) (lf 11274616860) (lf 127005338427527) (lf 127005338427527)) (node (lf 59928820162629) (lf 9298167937122211463254) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135039063399416036) (lf 7674611236765148987428) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3350935)) (node (node (lf 855780147877691534) (lf 105564391079976) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6241820741) (lf 1098983323445657636) (lf 6241820741) (lf 6241820741)) (node (lf 139104933028083) (lf 134152767569976) (lf 139104933028083) (lf 139104933028083)) (lf 3195245))))))
set_option maxRecDepth 524288 in
private def p28779 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbcc131426785e6099a10dc15d043507660ad81d8867f0c5c19f433b862e0cea19ec31706790d8e18c836286cb0c641b243f586360fd220bc497082d106624b8418860b0bbc182430785de0c1a181c2ef060512ae24984aa88a31254228444d892a1132225c4950895113e24a844e8953124c25444a78926129a256c49309590d0e18b83429f830a1c7e04fd789ea05aa7c4c15b1f113ba624b8ee89de30bcc778457382b215ca7eac5990b8d3f4e06380330309080e0c081870a2a080a3a6c8210e991dae410876a9fa316642e04fcf8282031a7e6c5f91f970c8c7e4c79710353f1e0a183089f8b15e42bd84d09dbf03ec76f41fd8da607f409943438076146c1a14fc3813e026c00a4323861a0c8a7e0c2f30c46035413343f386360fca7dfc2f5012e3b827dec4b902d53eee07d809302653ee6274853c8e631e343984fb78cca0aea7dacf35020d3ece288853c9f6316542c984d09f5f0bcc06a826289f713ec0b54fad8d7a1b1435143f38bce0fca7d5ca4d1346266c162898a9f53125c7498f9f0c5210727d3cfa713a611944de4fa788d211cc5b04ac78632156c2684a4d958e296c1638a4c9f4b124c0a286ef09550af617882bc9f4705142554fa19f3a3e7e01781869f3b146428a86d2842305541084ac785960b445634f9b83da33fa7ccc66505793c763768f1c9f2f1bc41834f9586360fca7c9c501004e149c0228f918ff21c4e3ee87129f1f03541344f8d82b214440c14ecf85de050c17083068ebb3b3c3ae45d1811a07e2283c5070ba2093425b81730e161fca15fc2f1057d3e2e1788665057d3e262ad806d03ad081617a82049f0f345469281e31a653e1626c85269f0708047c0c5a10b3a13427bec15300aa072a7bdc95d134a01d452f430b8dfa0c2a6b7cf7b1efa35541b98d6e9efb3dec7be83711aad3dfe26c83229efb0ddc7bdcd631ac20e246a74e7d870a0e041b78e7c9ef3339c0538d229eef1b1435d86509eeb1b6433f4f7381ae106a7b8c01f1edf137c19247978fba1e5a7b6c11f024e03b2749c51b1d253dae27485111e7905fe36486c702fe081a1d6c49307a602641d64f6985de1bf40a583069ecf1bf40a583089ecb163c176808d03ed202e415882d10153d8e04b80c49ec31bc41844f5f8b1e15b42d64f5d8dba0bea7adc48b0dca0f1c24f4f59828e0c227abc30d06fe137c1904f5589ba19e42ba4f3b9e7a1bac369476782923cea257c6fd095d191e32186470da5032641287668187032409180c2895f124c0a584ae84a30bac128404180360c84020870f8e1e1e42791c2e71e453d4e00d83209ea30c5c01a80a306853d3e12a8e929e9b13bc0b54f4b80c60d827a4c7811e8f20d43ae4f458fc21ca641687289e87050c7a0c0d701d93cfe372848b0b1a0e5c2d78ecf0f653cf6330865f09a13cee04b80c69e6336446db818f19d905ae0ab816a830b05640c24ebb80c60d8a749c1591d753a0e71a83731c490a0617786f705020c2a6b4cd691d063cc473c4d699d260dd41b98d689d273a4c1c68d5c9e73155c1b1835f0022199c2684f3785de0c2a79ac11901593cce07984369e630dec1b98d509e5f163c2d74ed78932028c76b4f2d80c60d92795c4e90a9e1602794c48b027e3c8c24f8f278f121f963f387e49e4b0bac1378f23827e0bfa790c65d01ee0a9a78fc2f10cda3c762c986d29e37052c1854f19812e051c0604efb896e3bec2ba416589b6059278bc50900520cd278ac14101d93c4e75680431e231cec387c8270e1d3c3e2cc85c49e1b07a40b34f0b829e1ce40b246538cca1b4a327c6530d7a193a784c6ed0d453c1e0a781649e0b200439e4f038cee0e3c2ba4f018e021e3a77fc6a10b053bf625f84b9067d3bee3fe88250fd53bce0a7801d1de53be615781329def1e4c400c81f10013bd633c85fa9de707ac0b34ef18c5a037413347a78f4e20943c74eef8f4e209439c432980260ca20b1c01f02a6077427381629ddb039406f81329dd716dc2d886d29dd318b406e841a9dcf01fc3d388250e2d3b9632086450da53b8e2cb85c49dc316641024edf8cc6113276dc0610101172624984ae8aef0c6476d45738a2206b412c8037030d12c62bb84b10ae5170e2e186bf0b913b762a183770ae93b6e2ad806d06c53b4e33682ba800f001c0028ed29db30c5427983289daf168c1d64ed585ea080a356c4990b460ec2355c6ab0d761ab2769c5cf04211d2624c83ac8e171c2c3a447a38fba1e8a768c6b90b5e20cc767c83510111e6e41287a68e031c043cd432b862a0caa3a8c8250ea13b363ce87a8864f0c5419347c581ae04ca382c7050f893b2e28083328fef149c381c7030fed1e76381879c9d9313ec3d74ec78f4e20943fe432b89ee0caa762c31509da0ca20ffc2f503fd1ebe18a83288e0f1c1c3d74745904a1d123b4c7690ea7207c3a947238fc6161e40787228b07161c25d85829d87036400a4ec181a60052184c2ef06113afe04680ae9d7b171427485c69d7700ec0c342fd85ce0bf275cc07501513ade68a81eb1bb53ad667f8d9903ca35ea759c1eb1a693ac61fb83ff1ca93abe7578e5f071a3942757c37b06ea3962756c14f02c53aa67548ea51d572c241e3895c9d532c2c753cb3b078625a2752c3c1076e2c5a751c033006e04ca750c1ed03c6345274fc1e303d235ea74ec13f05f5) (q (ReplayFast.packedGroup 6 0x1bec7ac506181e24182848c0d70839418616790609ec3051c7b047338b0e1cca3dac7d10f69423e40485aca0eb163c04687b90f661c9c3b2880920e942362c7808d0fbe1f8c7a38587101a41d67b290750159422e35e86c50d51201638e8804a1131b741699054a10f34bc69383711a5142163d98394a1070dd470e50818c4a1b4a83fc34720fb16441ca507b8cd20af42f0c5e10da541e637d8308a0ef16440fb507583ca16b2839c5270e061cea383c7070e6941c6838838b06f2384a838ce1906ea389a837c66308fa1aa2836c08d0b1e3dfa835c0f1058e042a834c2d50dba0bf281cc13520ca0b3c81c5067811a02b2832c46f0db6127a7e3c6f11f8d3cbe3f1880d0b0e1f7c7a3808d0b1e3cbc2e88197015d418e07890618cb20aa282fc55103a51f1624b87c4a0bb1b7482c505b8df6171a82cc2fd0d02415e40c8782a0ab04ec03c902ca0a7071c1544fa98dca3ea47ad505180ea412a814c6e72051413e08c902ca09b1d0c3cc504b811a071c0568f6520933d1c38f504788fa12aa822c65d068e10da761cec304d1410e0488396a0830ecc253503f8cde114281ec14320770a5479b503981e211bc09c87e10e52042281bc04f206b05040605033878e4002818c0d504cd3ffe2c68ffea05f0234816c2fd201202b2815c58f2053403c7f985aca04f1a04398c7311061347e0f58d1ea04b03dc32e82a8a047063c05450218e5a02b280fc02f030940767d4849e9e6b3cd4085501b8a22061280cd00905f9405e2c68394a02b146c1a04feb8cb23c6c2c781c710123d1c3b98feb03ed404e40885aea0231b2c20e500f826e403637382fca017026406250098e4a1e22803c0971da9401637482fca007025c7f150018dd20bf4793cf27093d3ffe04783949ffb20342d74ffb9c320e046974ff980c6021a7fbc37f1a4d3d160858f45093d3fd635782fc9fe71e2c4094ff1829212aa7f7c4031bdd3fb60a485c89fd704641544fe9893e3f9e3f288109fcb1ecc38f4fe38b323b527f0c5a31da933ce2c881f899d733ac2018cf29fbf02bc7b8cf710b5d1cb62c3872c9f9b1c143ca480b90161a027ddc12d01d93ea634088190fc13e867ad8723015d3e6e0cb8d9686170bbc185402d805600b40994f8f82863cda7c1c11d0fe13dfe05685ad1ee31c9c4094f6f8b2e0eba7b5c4e31f993d7e2cb85be9ebb023c0574f538b2e171a79fc09b03fd3ce640685ac8fd31664100477b8ef61fa2785c4e31e1507f617a81fc840705641014f3385e63e3a283c1510a0d3ca617a8f829e4b05647d04041861a010278ec1591f513c6e36c8f5e9e07139477a4ecb89ba3c0a75fc2e71e513ae61dd8f3e9d3b04d475c483b892a3eea41cc38d1ee120de00d8f7e8cc3198478e483583d23e6a2e8c2ed0ba120ce0ac8f6a905b0b9c7ae482b861a3dba413c30d1ea5209637d85c490431234799481f8df23c6a407c30f1d9505960a781648fcf1ba479247dd86323ce217fc2e705fd07de17681f68397054c0e5435786220d5a3e9c13b1d7d127e245849e865f0c3c1974335861e0cd2129c2eb04a505ce0a8817282e305440b841f985da07e21a9c31106a505860a7816082cf053c0b3421382aa084a107c155041d1e361738e9c85f70b9c17d42f985ce0be2190c30d06410c7e186831e864b0c3419243eb86260faa198c30f06610cce1878332866f0c3c19b43e986260fa21f6c31307d910de2468436872b12441ca478b8f1a1e2a3bdc78d0ef51db63c6876c8ecb1e343b247278f1a1c9a08ec7e702391cbe3f3872e8f6f1f9c3db477f8fce1f4a392c7e70e49002e3bf800a8e871dfc3a1471d8efe1c7238ac77f0e291c6e3ee871a901b203c4064761901e1d823adc80f0eb51d3e407874e8f9320843e44819905a20aa3e8c82d0fa11dd641687748eb320b43ac47ef906a1fba384c8350e111f3e41a87ce8f6720d43d94773906a1dca403c80710311f6640387d88f9b201c3e6477d900e1df23ebc81f0fad1ef640f87bc8f57207c3d54719903e1c623e5c8270f951eee41387ba8fd720943f546ff904a1bfa3dfc8250f7d1ae641d86b88fe720dc35c47f190721ae23f7c8330d7112de3f784b68fdb1fb425b47eb8fd612da39bc7f3096d1cd63f884b6823b1cdc08e47338e6a0472384c7330239002e384800a8dff1bfc0054f0d829e137478642a585d20a92153c2e9054d0aa617482a8886b123421a440f891e103a1cbc491072d0d46188835086ab0c441aa434f86220d3a76fc4951dbd3f760d48f4c9f6f0bc47db4f9785de3e5a185c14b06153e8e2498fa29f3f05647cf4f73892e3dca563c15b158d3e661788f989fb70a2c7674f4f8a363d3a7adc13d1eb53c8e3748f229fb3051c7b1417f813e05fa7a5c3191e953cb618c8f2c9de713847794efd80623bf2790c2e91e413aee18c8eba9e2f0c3c78b4ee185ea3b82769c2f11da5080617a8200840f0bd410343b189320ec20e8c15b03a107560ad81d483a7056c0e94449892a11221b3c31906cd0d8618c836086bf0c641af43ab89320eaa1d4c49907510ebe24c83ae84cb0bcc132426985e609a2135c2f304d50b0617882c085770bc415d42b985e20ae20c3c159030d060e0ac8182831305640c441d782b6075a1f8c31b07e106060ac818086830c5c1a0441f892e107a20ec4970839106e24b841a84c7) (ReplayFast.packedGroup 6 0x322c89a81ab0316314c0b2873b0e0618f48a0420d954a30848bb820d0a8a3012106caa518421cdc2e585d500420bcc17a820d031606040c19135101e00342618ba90e020d943c7843906420e245d5420da2ee00841068b991752077c75687410f2e0c841c491831755083601082f305ea00bc0c484c3041a3ab43a0879718560c841c4838d185e45645dc4737954a00841868bf302aa1fb439b879d0e86203c0c58164901f32ec17982f50302060c89a8023001a130c5d18ba506c60e444074aa5868a2fa45524bf399760bcc17a84ff0a0206240178ba297d31b2417886d105e60bd410684c30aba062400681d0954b0dcc01081670e6b1d043cb8320841b0bc417a81df03a63012105c15519760bc417982f50e6a062c0ce818103062f845f28bfb0046003426184c509fe0c3400d81d917b215141058be906c60e4440787010f3a1e3c3f688270baa2fcc5f7420b8a8a0c340aa82f105e60dcc02d83210f1e1fac37f820d04162a9239ac73522fb32ec60f4735a2fa2f845fd917f0e6a2fa28bfc01b004e0dcc8c2473580361404013830f02aa45dc5ec854522fe1cd42e585d517de2fcc8c2c3210f321c540224bf387122fcc8c1c43907e946062618188a2ff006c0139170a2f7006c8bd517d804e00647888164a2db00648b6517b804e3c428bcc0190e7205928bbc2f105ea45d62ad806d03b145b68b68798a2e7140418787010fd6203c2a4854507220d8c64d51718e2601128b4c5270ff61d0c8b4516f8a920d4a8b6c74302c945ae262821a8f431c143d0507389b641cc0b2516980320592788cf110089459e26b86371f254596248809102392d8e5b18b170772259a65dc2f305ea315628d803b03113146628863d0c7632ea628cc510c6e31528b1c2f305ea0d7c1b09161898600340c44f2d8a9e3cb28afc00d010545768508108a2b70084273909d02cd0cbe280832ea2b310e4796515780620d028aac05b0a920d52522c2cf1489452617882f30bce086a3b4c54f0af901f68a4807c800b13a43d74003800600140e587690425454e3b286b8a2a30f54063514f85e20bd48a3514d85e20bd482f514b80aa01fa8a4c7190e79451e03081d0a28b14040138334a2871b0c3668650a28314047c2513f8a1e0d021f5c5d5019a0faa89ec6c30d9a193289dc8070e7d44e62e785f8a26f176c1fa513585e60bd4899c02f030144c62c785aca12b0f4484a4f6f87aa3dba174c2e90cb21fba897c6e7205b04ec816512da09a3ab2895c15b02b2080281ec6fb207917862f285e0a25301dc09a810a895b1be40a483d70959449e0a280d709561af420e51258d7e1722891c14907ae4252890c5510af9447e0938450a0fb024483e511d8d7a1b2c2e0430382860c0a88dc0190332139488cc045222f3c44783511581fa19bc22651138dea1932888c093012a0052887c04b0029402680482fea21b03c432c82a6a2171b6c22b849ea2070f742e450fd827a0ef484f50e78c3603441294297852e440a831c2d7038e418a78cc14705de025c78c90fd1daa07fc35f8f370512439a884c1991b2d441e2738322a20b0a34881c6f71e6d44066738dfb033a361a79cc2cf1e7143fe030815b002943f678c90fb80c2021a87cc3bb13613c6604b90371e3143de69881eb1b2d43d669181eb1b0d43be41a8e42a03b195c80e4eb39b363acc72350ed88d611b422a89ce9fb30ec41ec4f199e32051c04b90ed1fb23e2416d828b06053f6614590ef0dfa3f6437d80970d7e081435e814706060f641d88e9321e7089481850f188d611b423289c6a1df051c1458f369adf41c46b750ed9daa07fc35f85a11e6e0a2413c8f9ea1d70a2435f8f36a1d30b847b050e784f2080c872c00d010d416636e865708be4162871c6bb0cd219b475e84d0a00b04fc3c09004a1c3168c05183aea1bf07745ed50dd9b1234940ee8dcaa04b0b140e39024a1b70aa486b82fca1b3071c162865d01ee401415490d78eea1e0a86ac0610eb542be85783208eb715440ea47578b1e0b140e381ef0eae1d6c7a3878703ee044c80650d39e9207da868c13f20092dae0e382c503de1d5c3ad8f470f0e07dc35882fc96c70ed41e1895e96c32d8c5c38ea516c12d8e8688b63076a2daa868c3c11619433e03a8cfea12f19747d4508f826a1b6403b90968a831fbc847453f8a7e12e42a04f35826a1c943978f34a19b01dc09a83c32191432e0478135077a432683287238e4602b284dc6e5027a426a399c733015942de2d190b6a18f07fc862c12d04d5430e37e84aaa18315640eb50bf8cae1a0285ec5831a653ce62b58f3893a742f44e9847716c142f6237846b137942ee06e841ca03b1b6c80e50b99f86081285bc0a304093ea60e38f651f520aa285aced71f123f82859c6d9026a15b403a8f7ea16304a43a450278d7a1afc8584fa98eea1d7a79cc0f10cb2409c08547078ada0f1c36d8f5b1f521f8c35a8f38872b0e5c1ca85010e0e0d52858c175040a04b41344fe181463f82857c5270e061e4283dc2f120f542b60168014a15704a406350a985a24292853c51706814006394810a9d0704fc8004cf98126031266cce831c29334667c8cd10322336221bc77f086d429617e90a3821642863978788a13f023c056509da09a0c8a84dc58d011e3dfa84cce3503d2364284bc56b20d9425637c85c8a127))) (q (q (ReplayFast.packedGroup 6 0x14241994c8f9dce0d520aac4b902a9322e1ba83248b1707942c54c8984721aa2642c38b0649320635482330d4531e61338269042e31ce0bd84d098d3024483b4c658f961e4262dc0910b22434a388c7190e21315e62882fe98a71b941e38f5b1fce16ba628cffd0f0d312624a8499188f153c1af4c4380620cf261fc477078a01dc09a86d905aa413c8524c2b8cde03f415f4c1fa0e2421a605c14305323cda603c03b2029300616f8f9897f743e44d34bf78de61942329c6ed0ca52fce141826897df136431e81950a4d2fa6287833e97cb18dc2144be18cc611225ecc5510b092ec62a88580974b153c1b14ba38ab60d925d0c7431de52e6602b854317312e762a281e51ef92e661bd8352972315ac5924b8b81ae1062527c38d064120de30586a48e7300341b14213819a084c39c81669047176c8c1480f8042441a39cc0c90e71201609b90a48ff70c943cc874302cd1df6273802102cd1db63c588228eab1b8c17f473585aa293a31ac389105518ce7e585fa829f13a40a745ed8b9a3bd22eec1eb1d59162e2a28eca8a4b010c7c8852480070a7c00145478a021492291c07f100a3b7227fcecd06a50d263aa871b22950c3e39a8f068197300417982f5064e032c7c681a9035e3064187802100362e52187c2f305ea3e340d48bdb09ce0bcc17a85110312008c7c6818b035e3c1c3a08713008a2e6a172c54f05b313a42dc8580841b008410641a5825e0494076414f8b7214da065c3271802032c6198c191976069416c814f0316006c1058c1e829f053c5cd42d985e60bd4107cfbd0305069665d820f02d6062c0d2823f05e21b0c36682ef0c96304c16c8c8f0c7208e47d58c5a85b31c5460987fb228218e461d420f85e60bd425c816903050556261858482a70bc417982f503a645840e8414f834e44d2065c3270196053c26d84d917c1053e63c84e717ed032e6198c01064e2f6c0a986c30d9a032c31881550c9613c4303820f061e083c17982f500423c1c1a4873b0e060b6401e814f09fe070c0c142d999760bcc17a8bf31746148c01785a70312094e261857c841f062c0cd819d226a2e7a0aacc01064e083c31882f305ea0554148818309fe094c0a7819d1761053e010814e84a70bd460082f30522060c25c8155064e32045d08607033a0c3a107c6310d860bcc36682f50bd6192c0aa8291030613fc1078ba1033a45a2107c0210bba053e783873b0e063e12065cc01064e2f6c0a7815305b21df418680210bba3c1c39c87410e76032438987970e06203c41b8b9117323e1429286330c6a17b43f5858b041609b46008cbb05ca2e2c8a68c0b043e08c42a38c4318b61ae414f876d0426083c0658252973332ec2808c1e972332ec17982f5172213fc28081891892008c88d4b918bd631447c2480f82a62f6c01085dd1e0e1cec38182f305ea2fcc407802f031212e426185250b4e1602407ccbb174618dc1a445dd80420c340a782f105e60bd40c5819d0302060c89a85dd17e600342618b9d03b2173c5cc8b910e721c043f58549101d2e4617882f503b22e640b381dd010e2e423bec32718311cfe5d48240861f300465d832718ca1404187873b0e0614942d38582861f0bcc17a8f0700322e842c2802f23010b66600832717b6054c18782d90ff61d0c7838161004232048a6823d180e076c62b430f8316066c0ce913517622e7a16ccc01064e32ec16c8c650a021494600832717b6054c64084f10b4e1594301869b0d3a315c2c08cbb18ca0c3c0a786c905e204ac17982f50986153c2a8818918d2113c6038023005e016c0ed83f504362e840b08c73187e006439c80cd0dfd1596278860d099215f216ccc01064e2f6c0a98cbb00423c1c3a0873f0f2e1df41918321174a323c8a68c0b045a08f42b28c4318b6322414f81db08e611c416c4ba58a021494600832702a62f6c0108f070e821e5c19087130e721c041058ba502aa2ec611b8bb0974b169c17982f5174a00bc0c48bad89722eae261858097530bc4179821a974b2ec42b28bab06e2070c4074aa5a2621d742e847ed880618dc59347378a9e3aea2b2c4f105e60bd411b869b0c1a13140c18189005e070a2b1c4f10d3618321a4c02106923c1a105c027008906ae2ed8f9482ab06ac89a41539832082c0a9917d1866158c5fd802102aa2eb489a81ab0316314c783863906931cec381914082ab008428085cf02aa0c34013819d22f245b438087eb06460c84199840507fa0e441a48cb5195e326c21c91628ac730cc5ed85cf05e20bcc17a8563031606740c08183226a1cdc00684c30a8a07645cc41538416054c5fb8c47004245242ee8cab03161fb20a9c30d1976054c5f28c431916053c01091490bba32140c585cd07fa3c1c39c87410e7e1e5c4038837105617ec5f985650fd5054e60891490bba062c0a98bfb195e00843f6c3fd041b427478341538bba062c8a482f105e60bd42b18bef0b9a0ff4106830d05e20bcc17a8023001a00bc10d8b95099220dc0ec878f17b2054c8b945dd85e20bcc17a916b0305158e010814f0a020c347838f0b0e821cec3cb870306460c848a085250bda158c3f5420b99760bc417982f5041630443f6802f043613142ee81831902323c5d88bff0316006c8bd8f068fdb304417882f305ea08368b58188841730cc1058bdb183232ec010820d175a) (ReplayFast.packedGroup 6 0x2b6e07980f115b52d6e23b846316b5497e1b9919989be4662926c6d10d8e1b3c35f924ca4bb154c1b147d18dc61f4292dc6150fa1496636886cf24af017c02e81329df31b44367923723fe3be292ac035067d494e2aa81d4a363463c8d8525180d204ca927c423164949367ce8188a49742445a08425165d492628585150381491e2ca85970d960a3c9085245a45e013c14785950b3249142da81c1031200340438095206d4916027828f24873f3c0968f14a157047c8555241824e099a91fc5531d7548f68728188a3eb2ba48fa8adea47704a416048dd82b6057446e91c7117d488e0909222a473033c13552378aaa074a863c47d214922560ad815902ba431a449c8951126134291ac28d061548ce285853aa463003c19f522f809e03541418f14a45b29b4531842714d148ae0ac81570371481613e920494b3131426485a48fa31244822865d0fa1295652a8a53068e2962914c3b520fd0366133826501b20612913c0f903a9489609680c6a44704b4062473188ea1cc2910c6070c99487e2a5857ea43b05640ae82648fe7155477a42e985d2196416788290cfd1f463e887f2a437142c29b52198a961602869c59f21a5086610c82bca42f004c043521585221804889521394ca29b42118a62a42342448c79180a41f08c4352520d8d7e1b2c14886010c95482e20d841701b60cfa767c31b062e105a144c2891d9d22a645388a909a1228e45088a309a1482613e9030842f085c133520785261932902c2172061480e0ad8159232d473e14791cea4030fd420b51ff80ca07528fed0450f6a41fa8fdc451024e107a8fcca9b152a0ed454951f78cae03cc398c67f02131cc408451f5876a2b828f9c4f10c9147c677a81d500ca03027e9ca6914c20ed452f4949a03e3f4a4a2c94512860ed44a4481f8512207a8f7c2ab03a5263e03c8075131d47a68f48a7d077229d28f6c7250ef147ae03b8984a3d30ef41e18a70a3cf085477851e581ba09aa8f1c28b1f1d478610a8c01024e09aa793cf9508911e363748f270f19445e14491a2807f445c01f51df80420c927c8c0271f22151a8eec2b302653abe1e98fec9a773abc6a08d3906e634ea19bc509066d476e07e83f4a3b3037413451d780423c1a8eac60b09f9474e01091d299c300640108ce09e170a348d141719e1605c2416c13705aa20b28dcc0c12372030a8e9d12d22fd44960a486bf09553bbe0a49124821f3bbc1aa410d821a04440874f518766172241bc6c70d7e20da1a1c3431ea207fa8e8c33f013e07fa49dd1c30076168c8b44937927624dc49cc3bb1271473e0b481c2a39b061c8cb51cb806e061a8ddc141237502160318084a39315b42b78b0ea38f03f416051c5968615c458551c3807606128e0c70f0091096601b8258944715b42b78a22a37f00948cc51bd8b460f628ddc3d9018d46e60a483d8a36f1afc3658650a36b035478a51b38ae604ca12cc259030d46c6071841ca35f017c04351ad8f0a1dac87351ab828a17228d4c6bf0d96182432647a38f1e1c0419a47478e8e1e8c78b51a7855e075a79fc39b0aee3cfa8cfd19f234b04b40604f919f22010a8d1c1471e6d468635f86cb0c912fce0ba8bf2a33f12ec25c86d1232a030487c80970b49466600d9198a33b00c45f4519b94d629bc2b58a5ea333010c3878826a32f025c0ff5195823e04a40604f3f8b4a3cfc1b14a33857e03e40434a1f93d6287c2b88a32a3270e6c75d51918b9e3daa8c7c031067d281650282d712f9463600681d4a31707ec0e94f1380323c4a21bc6dd086d42be26c90ae8427175410950e38d8e438a8c4c01f149d407622b901c954b163c55250f7a1ee390a84dc3bf213543ce13e90f2a11f0f14847502b8dce40aa7f5c2cd1fd540be09d902e9e4b44d47925187880645e285fc13d217d1fee27387faa043116481045dd803a1772645c01f1915194e178865297df140c5f74c85803e32128b2c2ed22c941fe048907ea08b03dc82251858276419a819c13d206545fe273917e97e703545f9510d859e4432834c13720d1419609c9064a30305147a0481f85de207a3c6c6e90f193dbe04c8f6e9fb71bc47ed517f80420c828bec11f025203128bdc4d9104d45e62718322a17718b485d51778a1614343695173837213bc0e0516d80c2017476a516b80720cf28b4c513067d458e01a8132a2c34404884c19f221145260da8f4c9e27063c789511b8196063c5cd51199f3a3a8c0c350f9893202640994b7d8916123c5be50d38b361342861c6c70e9142fe04683c70e463d6a854c1390dd242a275fc6e91d7d0e5e04783bf0b1a0e5a852c14b21854276035844106c91fee01087faa10f01840eb50778dd61922838c1411076443a605c6f7181541660a483d7018910de22f8657217e41644178111086d41ae2c68c52a04303cc810504f827a0ef488550218272042a80ac13720d53ff609b8075011e40848354b4786da0e4c5a34fe788120faa7dec1a700a13e1600083229efb069c0b54f0b8e8a1c3277bc4c9097a161277ac06103a92dc6012911890730fec5b845f38c6e17ca2c5c30d080a162c77b88389937079c64d4ee787b231c2765c3d919250cce1c983329d5b124c24a847e82e3140c012819702e132ee11f82390d4932d626d8eac995f15440eb4cab9366116459e4c9b89b600740b343338052)) (q (ReplayFast.packedGroup 6 0x5ac56682df1b8e3bbc3b38f8115b63f4c74d8ad10c062fec07886a308a642a2777c14f03de48943ac8a8921ca20dc0b58dc721d242ac56682df0fe644947e98ad123f233448fd81c71af6067466e4dc79c6a33b46c88e33033a35da566d227242e1b1c7d387f322e61ddc5358a5f14c2291c1db8e06906f053c36584b9097620dc93091d505be08bc111908704ce4732544c0991f9d27361cf899ba1ca45a23acd25b0f5d07be3638dc70b6642ac2cc90d50eee152c2cb8ebb0b6216540a78fd70abe43a403880a51dde0b0c35084ad089e43940c29169151247d47e991f919a2273486887890f021e0c39787730eb2266c0f79021038e2b32668ca07197728241da8a10951333b46c88e3319a22a2465d4eef9b8e16c42d986c72156166486a8777029e3f5c87480a50b32165c2ca922721ca485c523818522d2338c7088ce91b123bbc7065125829226f2777cdaf09ae2a240c7803e9b8f48648928dc707b2496a6e3c14f253a3bbc34e86cb20ee16240a790e90abe3bbc161912501323f3c1d9839f253e1b2c6e3909124961b942d688130f164344932d26515d9449677786a122494a7e4ff8a13205225fa94ec50b09d214ea94dc6cb20ed4a665918b3d24cf108c5964eef9dde499c1ec839f0a96464c94c85809bb3376470681db1b2d4a6636386bf0c161a9c25e847f0d9642443638f95235e1142933d21924b7050491290ab0da2031c87c809724c1405691290ab018e43e492a4f13804a3c4a777c1490a963bbc1e98581029e12e425f926121ca40540c380d51379405687f91969ae309d456f4ce38c1640524e6cb09162e27345998d71068e338a475c8eb11ee0ed4473522f84ea09bc55c51c18d8e1afc3528837202b180c7d84ad195a23a945644e9ba02a2c22441c883110e109c4444e8d942a28442128a0c9aef281c509856f13bd33466bb8cd09b8f2ba459e8b3b135e04dc29085aa9b570ed458c4da38c0e41da6c0ca151416109c5084d719b02065c0ce8d709b0336040c78daa9aef368c0cb819d1aed368e6d1818f1b8d337e012803e9977136c01f4c8983f6494a640c6bf0d96488201fc019007d2dde413801b23812b065608e8d07f63a1a560c3f908063a6a544c027004a36ca110c2210d4927462f383f4932f1b1c35f8cba8fa3337c0ef8cca829f013c0a7859924cd184e54489d0829f0a3c02781410d7e445c0a786cb01da48bc7a091a5244a48841d9828f1eda1b1c2c48c8908a632040ac8ac10b4607ec1ec877708fa4a6428f8b77058649ac17386130dce2a9c4cb89b3134e264c4d6925b1349184e1738b410c262c645858b350fa22b4294cc28f0386485c11c8fa6a52f36440f58d2a968f16a45a34fa78d8e1afc35288371f4d45ce74f9172a3f7365c6ec81df1c85322636386bf0d46314464491faa4ef0db41bf8e12a4c737340ef8d8aa49336340ef8dce948f291c4ce8a5105962b0a74fce9f1bb6076c6cc52459b9607947074ea183c23a846ed51fba4ee070a8b9cdcb1c1e077c6c44add8d8e1afc352883715b9322636386bf191132068b9921b0381314636386bf19012d7e3058add8c06434a56dcaeb15be0f045744aa78dce31448074a8996be2a2403d8adc8eff291c3ab81370efe2e1c373880515b609c45534b87968209c455b4757934a26344d889850eae265a523cb8705a20b1c5234b87930a0b144cb4add970e2b7437180f1100937860ab80149b431b443e2843d23f50eae2cf925900c6035c1d54d9f8d8e1afc16f8c2b08fe1aa23bbc2df057d1d863bb876118d1352e6a581eb1b3d35366a68de103ba3682524c2c705a22922562c2cb15891d5e2b78756a44f004404350458ade40aa80acea516751dfe17c87890f021cbc3bf87730dc6266c402901501e62b320a7c54b029e1664027828f208a1afc365922124c5474e27391d2a39f0eec58050619a6218e469a4aa781e603c45534adb95b626ca2d2c6e70b59053e92286bf0a961b2c027828f2492169404c8fcf208a48840a75045a39e160263cc6bf0d96181c32545ab8dce16ac639cff32019085e13d921d18f1037613d921d01ba476410b8c72939b2a6c0e38ace93873edc9138f98937b4964043499b935a265c4c690251309042632c80f102121a023bfc77f0e5e41844e1899b137a41144e6506195b6042a7d3c6031f012dde36386bf24c649dc352477ba0ca1dec83049d393a63e9c5bb52958766170a949c127025a01bc760527b8aa60e6c1af41d98da21b3c2aa81d924f601940994117822e0a9a7a2c13d00ee11b47a25291877a2b82947c02902e52dd623b846108e62dd2946c1c3037601340c4528b9d8203b2944c1af01d94a1e5b1895c958303545605241842a490415e433780520cda942c5b124c54a0e0088082a3f71b1c36591faa5031a6c2b2527f89e215f293ec14901320f4c062527b80d249ea1d5c34107550bee37182fa85930b244cb4ac1806e4932309c6130c2a2b0293dc55503b149e622c8469164149de275921aa4eb144c19d51a582424692930c4b924c148960909224a4e711b456f5271851e070a937c6e30dce2d02936c28f01d949ae5728aed08462b8a54cc4251531499e1479266a4d3109458283b51625499e9178f15025a034c7e7924d0b6a0702932c42515c92bc65758ae907760f04578526389d2486a930c4bb0b49) (ReplayFast.packedGroup 6 0x53c36886cf0d7e16242af8fd719fa31e41a991231fda3fc45fd9219076602dc05d86a10d3612fc2608e451c86443c7768aed168226cc07c8a4d20510d4e6d1814f19fa31e40f78cc50d960d4c0258e7f2122220428a8f33051a355c49dcab904de2bb228ac5b30a2a46f480f488199fa31e473f86cb21223f5c6c38dfb1d1a064467c8dac86a7368c0a78cfd18f207bc7eb8cc50d963b641a988810b2e16646bb8f33051a296491791f49103368c0a78cc51fae33f463c8ed906a6050436588811e6624ec805814f03de368c6628fd719fa31e476c835311021b2c799893b0096050405983ab010d24ee1468af114b122060f7804b0282368c63c8cc5029e1b1c36786bf1e4a342444080d524b10d4e6d1814f19fa37d40f78fd7009605046f7893b19a2024c1d5806100c6370c6f9836906a52bc65b0827515e139fe1cf91689103056400a88ff110209d446a4cfd8b624a7267cc5b3237a2b32668ccf91b0e37d46fd8d231bde136c00e83811cfe33f43cc8c890e8637240ee8166927737ec6fa8fd71b0e24ec2cb85991aee3344752c1911b5924ee6fa8dfb1b0e24ec6d681911b8d24ee6fa81590a2a24ec5668c89002a168c18c88fd1d4a0d4a75bceb71ddf37f46f7838d1a453b7e28984d099ef05ac3058cf69d6f37f46f78d231b0e137c73f8eb5a09a3bca6a0cd411d6a0dfc1c38d389d6b34f41c68e529a83398c72c83811a8139fe190917f003e340a728c36d1ca12d1e2e18dfd1bea37ec6f88b471be533de6ff8dfb1bde348c26b86370806007c67b4cfd9bf6361c6d68cfd1bdd39166ff8d871bda348c6f781e70806456a721c63b0c7a39121a9cdef1be2361c6e48df51be645fc2a4805b07260d4a6a6ca491a9935a61be836b1c25344e6b492771a25358e75a8d751d6e07746994d579a36109c9334d1b96462c9c2128b1e9a0b28fc0b78a368e9b1d343c24cfd83220c3a524ccfd1a09261e5298a49130d344e689836f070239fa689cd5706d2358a67ec1ed03c607a467e4d059a2634140ef8d1a9a2707ac6894dc7942628441e08a069b8b01a415980fe9b8700c48b44da381d207ba6d0cd9122b638526cec4e90b0135de0178acc9abb11e43ebc7d70f25347e1b88d5c861f139c010830e9a133d8c5664cf79f9617f2665c01f232107f60fe8e0c98a30e141c58e1494b3364471981911b6d07f66c481911b5d07be0f791a51e2a07bc0fe8a590d8e1afc11b920e94b316cc0614a21a49e2cba500c9b3084626aa4fac5150305265e3728fe90b590a364ff8a1504e227d2110cce71bf6065c6d641fd99ee265c110814903fa33140f7814f0d8e16240619195233e03041d98093012a025c9298acd0eee48cc5538a20844307f41108c8103fa053c29f87668443053c4ef814f03de030c1d981fd198a33dc2c489ff1426284409f8d771b3234cc0f385a483fb07f4110814903de053c3658a58844307bc0fe8cf714020a34665826d18a2114c1d98d9f1aea46f41104d079a0e077c68f4d079a0e07946bf41fda1d23424665814f0a7e280467b8c5104da07bc36386cf0d7e1b2c8ca91a50c2636746ba8da1029203040fe8095159936861d984531b3f294475f8a689b3b07ec1104d7d93fe3afc5084d09829e35dc500c6c70d7e33dc5008607241d29668cf92331b4528066658cf703de053c29f8d09140128865238a58940302946cc8cf11c8600fc7118513073e49548dc403f89b6009c01f49f79442280413889f69af30504060809723e135d675a81df1d6d342667b8d091c85088636386bf0441344e0f281ed1af908862aa923705be08844e14d0999e206746cc4cf599ea370c0cb8e4c99f7469478a4cf783de05048cf921899bf27fc4ef82d112fd16962d2900c99b7473c58545a59fe6169266bc05b22dd292e52b8989058e292a669cedf1749332e0f780c2998f34240c78d12998b051c660c2e11f2d2fee279921896bf33040c88cc495b734240cb8cfa947709d41398a3a95a3066466a477d8efa41348bf4aa795a22a9c6698cc7032a332a553caa70336063466d4aa7954e33da568cad1033e064c0cc8d7895a32b446ba81971b392b460ce818f1b892b3628a8184954f064466b4a89831e337a4e6c37f2331184e4de8cef0c2633224dec9bd1f3635ca4dec19d031e36f23b3d101221233bc0cd8cc88c2706740c88cd48bf717342fd43538f4e0d4a0f7c61303de16d49128766933733c466481df19b91d9e0a089bc8eb3181c29e461383de053c29f86070d7e1b2c90345a19c6a077c6e941ef8b4207bc90b922719c507be35f86c703de1a8c87485a10b860ecc1eb80b5017a164c8c986130d4a0b0c229929b08fe36849358e832531184e2cb899a8b4307bc0a79217244e4394309859d0b423e9c16f9087232e061c7d386cb21e5184e913921703de1d6405e89cd016a0ecc8748071029e16243f9876707b2367c1cd8a4714b22d7c36386bf0c261a8a3abd26515d1184e2298a470b124a6c23f8da124d61d5c7418613154e1dfe2908b3c8ecf1fcc0f78759139a053c35f86cb07a649840b587670c0e42443bf883694b335dc94f4837a2e6484a3bfc69f1fe11d9e3ac83d314b207bc4e690e900e21b1c35f86cb0d4a1a8c16f845308fa41dc90090f30efe49aa3acc7591512489485581ef21d201c40a786c70d7e485c91390e5106e)))) (q (q (q (ReplayFast.packedGroup 6 0x122c59950b1880631ea225c12908a11126224844b0d8e42c281fc0fd207d32ce248848f19654ac664c836918f52dbe4b783c516dd2d265ab8b590bde2d22957cb1b0bde2c72333c6670cd61342952c5970e914a7e2b58cb699672d945b385ef16d1326e27192b2991b123c2458b2c98bf25dc2f78974985b01ac1b24b3996422ce42f78b369847143431284d097cb100463b44fd89fa0f2c3d7481785aa41723e5c54f09a11ef63de879e89fb306c61e8c2307020da45dd8ff90806135c3e584fd004208a45f547cb89ae31142e7863717ca17e43e58816984730f426b8c2c86af1244246805b0a920d5a5fac6ef094d2fc61a792a525550f26248848b06da0d3c1e48be78f761ea21e5c32707952f96247848b17c91f06248848b253d0f2e60d8c3d09a632cc1e587c117ce0df46164be789a632dc1bf8c2c975f0df465b4b978922122c1bf85a907911f0626984f518be0df45fa802109fb123c24584030c6e308c19143cb996630f426983cb070230b21e5c3cb196630f426084bf09a613f45f883fd25660fa400d87c10e0a1e743ca832f063e0dfc1b48b9709ea2ebc64e8c8d25512e5e26084bf172e2f9c5f5803125512fc661e8cb3079613f425d84d3193613d45f8915917d60da46164c9b987a32cc22984bb18be0dfc1b492b098bf134c616c48f0916100c31b831f1847319421444fd89a612442458bb309ea2f4c1bf85a907921eec3c892ae879732cc28f8c3d02be13f462f83cb06d2134c01092b3097a308c6169183179930b62698021256612ec8ac8c2c87970f2c05280891775317e269802125660e0419081cb0f1e1e642d3879b0e86326c1a88c231dfe123462f8439160d0d46248848d06a132ce6598c3ca55f100c18f4cb399660dfc2698403063e10ae3ca87cd091e122c21552ab891a122c9554cb389a64abc01092b319664ad2646c491091e008c018833119194ad6957917f0f2a1f34247848b080610aa659c37d19654ace1fe92b299670e041b48cb2a5670c8c7e683e8996712ec95884e917a232cc64c915919594ac665b8bd3193a456465843e9891a123c2e683e8a55f30d427484ef17f94ab60c58160a553018c00a482b891a123c1fe85cd255220aa955c67708f14aa67e683e8a54f01740318748869f12442468543069d0cbe248848f065d0d4602b8350a54b1e6c3ea52a38df2129a950c6211ee54a7e5858b011612481637c8f5e8ea3009c19843cb8922122c8bf87930795072e248848b240901663a88059039603d437f46f18de20c1294ec43d07ea0fc43129090a5370394856529980963c52943c54306a949d623782d52065499e37a8fa29b4702446d1478d827e1e327dec02f1f792d8e9438b6316120ef4580526585e6188c3695059a0b245b68b68086974701b45d1525980764962930c1450951496e297852909a13a8e7518188a3d701e48f552598a360cfa927c6290839430615890c0a41f1664770920f0401492e26184bb0a7946ce8d98ee08137003404d81871dc148c671f8e2706f634ba917c5e30bbe1b4a90bc6250da6178c20f520f8136075a902d17f0f260f228fdcbe90a1e495401d8ee0a3f314440c347938f7a1e4a2ecc5d90bae1b4a8fac1ad1f6547c609a82d700ea042a8ecc6f31e1d33ce0488cf2a39f16440b785d0a39b05143778ef11dd212ac23e89d0a38713a429b51bd8c3e18742685189827646228dcc6231f820a1c1169112a33f04ec04786e70b1a0efc7ef519384fa27da8c8c293051e14fa8c5c2871e65462680480aea30f0f442cb916f8df2171a8b4c6f72345454e1ad83b0a24b00441b251098826440601c83408093188420e4047809200040235059812e4162752ca5104ea29b2440cea51102066c0ca8d72a1b7145c3694f9b9f3614fa86cc5110371044632e8110a153301c10285a324e9413637a84aaa08744ac00a8fc3005e081280cc159040d402e00780509fe704ec2d24fe982760bf26d1c59120fa368c0fc4fcb89220bb42c8915303f13e9e80480ac9f3706e428885369f2f131c9184f63a03202c2792c4c524a9094e25c82529dbf0efc8974ea59bf63a946c34035868200d43a44eb780620142128c55706bd045e3c287810ed61dcc08b82509c8b1b1c35d85c09c531b1c35d85c49c3714bc2948f3c82230b140e386e70b1e04440fb81130232436a088c75f1e8e1dd43c082a9022240326d1c7b70ec5355e29585311e79346e0a28d098dea172267cc5350de6171a67bc50f0a75334618b8ede98f307ec6bb4bfb967e2ba416a89ae96c33b048384b479c3634c41ba8e289663137c8c44af5827e43623bbc6650eed0a26378828895e316448214abd8aaa462a555c01b230d177627085dc949b189c90249f78c5a47621a9c51b238507be36386bf0a1633f43ac86a4829f368c0a78c8106a6142c29f853d0b6a12fc26081ef0282444406241ef83de1b4436780b3235e3bb21a9c32706a50eae68d8d57167a108459843539b460d4c4fb8c81198a053c14683aa93ef1b1c35f86cb206243cc11686a48757368c1d58353029e19cc67b8eb6875707bc02580bb06a602e40598da3198a053c64080870756018c92c8dc301aa0a345a3493b93ee293449d8af4949b09bc13a8abc927709cc55547598c161d62440cdbd031a365a146c28d0a2b24ec139827515510d4e6d18cc503de) (ReplayFast.packedGroup 6 0x114c066848d13522c84571847d16062ca41e283ca87e703341d98fed12c1033662f80cc87472d5c4ba40cd8b5218c40668149091e122c1d983a307e62724247848b16fe122423a8b8d088e165c2ec841f0c19111e247848b16fe2dec5a98565253d0fb61f683ac87e70e8c24343ed8ad625d21d1c48d0916123c0668b79029212241d9866307460fcc1f684470e920ea409892bf0bb23e52223c48f0916052434d83a3122e246456e43ed819a0ecc0a483a307e61a6c1f684f709f213ac8ea43ed891a122c24780cd16f20d641d9814907460fcc5a9869b0cc6245c48c860315ba1344195848d0916123c5bc848907660fb43ac91770a2e16fc1d78b7b01320f144b843f3891a122c2478b790cc611245a989c908e631841f991150ed90fce630848d0916123c5bc866307e6111c15e876d95ae0b1c7ed8afa8747122c24781490d3e1a745a9832b0745112679385db08910c1607e866f05790a6614c83048b53317c24780cd091627245be81490c0e0a4c5bf84750b521db416a830515f51db60668c5f16fa122c24789c90292181c5bf84750b52121c63045a9891e122c0a4860716fe17ac35b811b0d660b0c33f882f105220c439787730f1641a457d82db150a2b5c8f8906312e23c6455043a58a1e455a066c3a5091a122c0668b32883f13c427585be819b03340918f50874b033409183b30b920e921d3c38117a50e960668131091205241d385d909160ecc1d2841f07520c6447b85a9258118fe3b6863e8f972c244b383c51675107e3628411257d0e96098812d09120ecc369841f062e0ce41d2848b11ee199c3e0c3ad1611107e20f844507510e9e066812d0d960e9c20e44b78982133c30643a3874612da3acc48907460fb4369843f096f31dc1bf8cb687db2e241bf8b8e87470df41c18c7c839713ac30640cd8292123424583b3019a12dc36581cb0bb6106c09085c91665072e3658ecf029248041d1832b0b2e052424687c121a613e427884eb075a0fb40e58b49166912de066814909120ecc3a483af096e0ce40a4832b0eb2157c24683b325663fb477192b48f8312344794759863205241f684f10a9e44921f6cc7d07f20fd465843c9863213c43e540cd829212241d983c90e920ebc18c8359067216a43d783ed019a12dc2688c1b0d6e045424583b306fa23dc25784a708fa234c4338817120112de2ec85db096d03361e483b30e9216a41f6814906fe03321f6c3b3075e0ce43a4835906320524244848b07da239c2688839096f175c097841a87db0c642ed843909a2129c48440cd8e920ebc3d78339063212245c485d910722b1c0ac814d02ae05746048c0317c631040ef854509c2033463a8411088a1b4a066c48917121764246848f06260fdc2ea80cd18ee0fb421f87c70e0a1b4c3a184b70c42140c3068c7b255a1d622d4c14909160ecc27b84f109d616fc4ba87c118f616a48d58b3a8f83052427b84f112ea13ac24583b306fe1f0458485a9094e10e41fc8cac92eb31f41fc83ff196210e465b43c98292122c1d98597167225d427b84f109d60f2421c84a716762c245ab8baf18f92d5e1bf8b498b5231ea4bac14907662ce42ed86cb1d9e166c2cf897509a10f260a484f709f213ac1d68b49039631ac63d85a90791072e5ab834f19322fac2d481ca96af1e6c3c787a90f762e5c8bf8bf8969305242788c38875b052427884f7075a32741b48c7c96731b2c95e841b0746430a4bac5970d960ecc47387af2586129c7f685c908fa4a0c090921f083a0e8c68948398cce1b4c3a4862506b213421e5c6b702361acc16a91290e5e20bc340855f1dc62c920a4d11f076605248d543ad86da0dfc6354149a23e052437786f5187a12449578b1082930ecc1e58b3902921af476784fd223e1be437a8537075913f626284c706724b021d6c3cb223e1be459c86ef10721da41d98c3d09fa052435f86f5075a32e45948b91160520e61d98c3d079613f459c81490d7e447c37a86f9075a0ea419c87af0a6e4ac458143ad96de0ea419c87af0a6e42c20a4d11f16720f2c61e8491091e0ecc5a48cb30d7e1bd437c86ef16ce2e145c08b57078a15ac4ba8149075a12a421c8769107232c2659d11f18bf0ecc8d54b49a23e2ce41e58c3d0922123c1d98b49163e17bc62f84a70b9211f40918b6916de1d2262fcc3d163e17bc5a4911f16720f2c248848f0df21bbc5b48b5918be0eb45b7c7af24152c7e2478b1e969318c488f8b39187a123c1d986bf094e3fb423e8b491966165c5b78c5f8c6217bc62f83c51705482e201840107f631dc21c8c74a40f1bac903511f8922122c88f8b1687df0fbc312920aa23f2ce41e58c3d0912122c1d9911f063632341f788f71646434c96084110672199c26883590e9204c404c86d312ce4b1459d83c516114b16244848b0cc21bcc59f85ef16794b0686983a9075e0d64096924f09a1447e247848b223e2cb2861c127025a430c228511f96720ecc95e92c10d961b1c1d1911f08354b0606b92c0a587122c47b52c187664af419c831716720f2c245841b0d8a189495f874906b223dc26852bf82520e9422852bd8832105c09686cb075d449689284d0a5770ecc95cc6ef23552cae246848f16554ade16a807710092ce624683b3187a4acc59c91aaa56b2cd495a8b0696731bd43778b38a56b0f144b252b3891a)) (q (ReplayFast.packedGroup 6 0x102473a502183ce456a56ec3c515b940668ae8fe8a02f01dc85f500f833208327f6d0d72219201603a88049fbf139c8eb42658c4609927e4c01301053dd636286bb0c993d8e37592209ea314249474f458d8a1a92793c0711aeb157c6ba445588aa47f2663c59920b1208623e882097c3023c1df858d0a423f7a461c3190636230c81f88f495b72b6c0ce8cc68e5b1cb4810482186320c6c5f047b5a02e1ed44104ad180ee2b4278cc62317ed3b7e18b831b17153b3e0e38e5a9d43165c1d44e5ba1fa412463446ad81461ab227bc21509ed0fb627183ec9cab12e42628529096d37761e0856b132d35b674990b69a430f0c56f4d0b8d2a1a2c3694281828e0a023c9c793079934262138b3a9a0b1bec8f14cb9a12a463a659c6ed02a932a628b862d22ad3216346815498f70f5c8b74c6181320f540624c5f9a0a2792620c5170c42455a604c5971b85300e2a5854d0da50c8e273832292671664499427984fa09e40a186bd1e6d2fe67c084d10aa23b5212ec25d23b928be37586508603430418086d2839f073c2ce9006944f289c1de8a2e8c0b0dcc72e45ff8bfe18142684323804244b4191422b8456193a5d7ce5507f6396a5cbc3f91ad50c861c0801f06412e4611f864e874f1bcc1d34b898aa22e225c7c09901260d8a499c6ed0b8d0f262ed83c8926324cc1388930971b1af436585c6971332bc0e9806504090836273820c84f309e48798302970b1bd43108650970738dc2018e149703025c1024b7f8132165c1ea874896fb188420d4b7b8272116424f4b798a222da25b9c56f078211b44cb4b6f8aa2421a5b6c6ed1fa12da606a91ca8013173c0044b6785863a847c34835906a36640f38d3296cb18b48f24b59887227421a4c34917391bfe7238d3503ca37721f3c02516b10c4e01383130e021bfc1f3914496b3064c0224b57a3d625025aac4f902d52d4e29791bc9693131425e8536967310fc1284b2b830e3e340198ed4963f0e6419f4afd82ea081257dc62323152bde09d82d100ea3d8a579c2151f810a5614a830295bb04d403b906c95af0b1c8074ad181e20b3c0854abf80ae040c1bc807e954313a42dc857c950b10146424497892e42024e5c4c5097a14f24e4c5e10435270625e857c93730efc2d249b789e21602089c07b100902c627a81c2815702ac08980b092ef1b74079846310091bde0478ede85331bdc14c42198cd208624bac3c31e8925ce37d91a292e348bc1fa496f83a201949284919831a063c673491795a236b2480c6070c9d23de311865091b304d482848d791b2235c00a48f38a6a170a41cc52d0a661342418c4cd09821612414cd0b03b6348240bc15b1ac6225a3e5c3f9080635b221bc347086d1f0626184bb0a711db626384c10a711d6626584bf0af919fe5828b0d08462c0a2dfc15b203116a685d835313ed13f617a86f90b321b4a27bc62304cd12de7d885c0894b0e648ce44898de61712227c27d1e6511363039206889309bc0b78dac842315142ba4173936e2d442378b4c8013140c12281950a4e1fd43a280c902e6002410843ef8b72160a1f6c3fd19163f242fd43cb8df617021d6c08d0e650e9e7d885c68293143c19d40cd819a0cac0a442fb8bb63dca066c0cd0922123458a82fb019a1244580814909e212ec06683ad1d760e9a17dc3b307da052417d84c507950bee1d983ed087a12bc06681490d6e124408a86b3091e11241f78af713822da45b285eb08ea0b5468d8b67149a0bec1388abe87df03341f7444987660fb41e58148887b1bbc23e84a6879705142e484a91a121a4c30643a787960e9c63e441f81f600521f6c48b0922033458b43cb870e0dfc5e143a38cce0f2422740cd82920ecc06684f109d6170c066814909d613c427b83a3083e122c59d83cb16122d5c4ba8b22879703341d1848b0f81033606686bd07da3b3c1d983a3083e0f2c35f848b09fa10f447b84d106b21d2404c87ca887b03341e581490de61bb430643ed991a0e8e24783ed160a0fb420f80cd0dfa1bbc37c86f507960524247860d0aca13dc27583ad087a2dcc1d18b82887b05242b285eb0d6e046c08a86b3091e2c7c4ba856b13962bf416a873087db107c06686ef0df21bd41e581490c1a0cac2b2843d164e2d0458683ed168910f621e81490796033437786f50766107c35e860d0dfa17ac35b81150d6649847b9845308720eb44d28adf161e0b5417d443d8292033437786f50766107c35e84b71d9e1b0c244826d028a49848c08f73087a4a6c04e87c4888f06bc29f441f819a0f2c59586bd07ea3dca1e5c41f07962caa17dc67f20ae0bea20fc1490bb6033435d86bd091e122c20f844d024e111c224841b16da27242398ca907f20cac63b4449888e033435d81490bb6107c22681270d7a123c245841b16a5111e06683b30d7605242ed841f089a047c254441f819a05243498487079603340a4869308a612f426486bf02361acc24783b30df21bf42be844707520ebc04c8449083e2bf45aa89cb256e25ca20fc1490bd61adc08a86b3091e107c4dc8af305aa0bf482b8f74883f052424783c50ad6107c4b7444992ee2e0c1e28b58888f03340a484a50796176c26286c30d7e1aec24483b3257e1d2422091010265107e1958974879703340a485db0d7a3dca066c3cb019a0fce2458b2287970ecc25783f32082) (ReplayFast.packedGroup 6 0x20445a8d149187056c46182cb1b953ce67b088929187224c79c82c511853ce60ad8dca91873f6c432475d8b1e1b947b2875d11853abe1658e869d2f05740ad88931f6e35fe65f8dca9127224c0ab815b106245ca5f0cd7f08de2f826bfc86f08ae21c25f0c463123929663c08f470f120bb4046813b0ba2093c08e41c9854e07241544893899e130426684c71125246637c91aa850b05740ac828504c9243e0ae8de491c72bec45448d3868e226245cc60f24711c8e391849e8bab118448642138026133c26084cd098e4492001c5d50006084a45bc13720b922d64318075108d07260e48506915b020474341e9915a05640ad919703d12256485846d10e5221e7d788788edb09f40ae81591f5d1bde06b804885431b942c68f7121f907a60f488ad1d5e3a5c47183de83d322b444381e924063ce437b83bd11c621620f4c8870eda22b40f4815d02b2056c901912b0fd207fc42085890d7e1b1c42c812902460b0481d884702ae056c424813f10860b146e98d9103be16920f4c1e9014a1db4456815902b644ac3f481ff0d7e048c150887d0612055c2608011099a056c170808110ee1d662bf8d628b7f107445b42a1915a07a4469912b02b605640ff812321d507a6443813d014a122c4568eaf02b2056c0f4875911723f242df912b03fe1b2c2c4808b112a0a8445a48b9917207a213dc27b04c522e60ae815b1bd20a7c6e9475991c623ea0f4c8ad110e07a40ae815902b644ac3f481ff0d8e48ec46646f79d5e05640ad87e9122507a609e8eaf03d23a0c2df88c7175e243c22c886c8b7f1bdc3ac838f11cd07a675782c30b7e231c447815702b622e484d81e303d235fa45cc15702b607840f38d7e910f3a5c4568eaf12221db444388e312461634248815d02b2056c901912b03fe215c79c86cb0d7e1b1c04581290246225416088b911960a8481d88de85430bac0ae815902b61b9c09d8de91ba636dc150824d8546092c1268f8291c705640ad87e88edb22b40ac815b0fd222b4757920317c21db479c8859077a244a3b6c8ad02b605640ff81230316055c52c876d220a2f84456912b0d9622540ad815903fe022c901815711c6216447088bb0dd209bc798803d2311238e5f086e502ae056452c851f115a056c0ff808b24063cc46c88db7007a06346fa89192312238a5f0c8ad2406062c74b8eaf02ae0564488892310ae3ce47988d911b6e296401e81910eda302c8cf88de91c73a5c4568eaf1092236c46f86e5027a0a4c5f088e292333a5c4568eaf10ae214448c88489e733a5c4568eaf20a23ce442b50519d2e22b475783c7077e2442819c849108e0b1c41f4fc9a0663a0c79cc3bb10a13c2e2378e8295b7004404084cf09821334263884b10ce21fc449807515b532fe65f885f058e223a65fc2c505a2218a5afc08f1cd116fe0ae815b05720aec09486c70b7d2b6e0ab815915b62d7c65f4edf898211f43d78d6e9d5f028c2d185be9d2f22b4901912b02b242dc0ad87e903fe048c35f91028f6b0d1c3da4e95899a13042c08e8f82ae056c9418d629d13004426683d11db20d8c60f4e8782ae056c86e4e85878239ee2368e829cef0a3c0dc4e759062358a5d7c0fd175d16760ae815b05be3eda103c59d040d39a637191888d0b017c06246838d0a1abc3414a8989ce2a22713c511035e3e7a48cc13f0776163448c4099813245426b4c5b30b7617625adcb3f16b626ba6b2cd651ad2389c1b48e189acb389471883711c29357e00986690cda496a6adc40307f63a126a9c40107fe0fdc7444c5787a2346a4acc139026e04d44ac4baf82ba056c33782c0972f04dc09a884895a3004c04e80a1002926e66948e13071a38aa48cc6e718ad245e274857c92070f1c83648ff8de63c2a232c4651d7d23f63c382f891f31bcc29a864a91eb01d4478c1c71a2923be48c891691db1e6c66b48e98fa641242e848d587020ff46b24455829e1712089c0f308c20b4408943b5876a1152461c3c70b5921a60a785c0909b165c2e0482f9b92361c0ef8dfc863737246c381dd1a450c5e37c83d70b89004e76f831b00260c5c93388f8862f0c5c478482188b204e436d91f686370c6c47847598b1a26e218ac535037d004e76f88f1063623e418a801322463f22009cedf11e2004c18bce9511fd004e4778869062a004c47480831816235409b86f51d5e01c422988ed11fa1b9c18b88f51186208479c8902862f3b7c478842d068e121430383168997361c8e98dee897f2ebc20183f91cd10c5625f831511f112fe82b831b884223ba18cc6e70b5d0c564749057105e2b4418c8d5b062a23f425f856b12050c6682b882f15a20c6c18c84bf0eb2354c4778375172d12fe377882111ea0d1c4268eaf11d90c6682b882f15a212fc2658e8f0afa1a6c41088f511de0c5e18a831906360f942018e96862b0c5418b8319063639d26adc38d06e6356a6a9c315062e0c6c74384091ced2b46891884c905f21a482b80771ab620bc18a831b11ea121447783e51cf6354c34d8373172d20be216882110d201dc6ad8077026a114c46188ef12060b3c32c8ad11cf6414439785eb06e620bc3414d5b862e0c6418d8d5b0812357a82bcedf11e1414618a8e7b047a351274ac42311dd3a3e18b831906363a542048e8ea083100c70b4e7b862a0c6c6acc7cb1aa60fec6ac4e759cf6))) (q (q (ReplayFast.packedGroup 6 0x156426843a78a26436a009c013074d2d860098b6097f3004c5fc45ff802617fa72ac0131ca93abe00990b896a7004c5a94839802620e21d1c01307453a2600992a88ccf004c3334c238026308a25bc013096d107e009841e9d0f004c8214d578026355a70dc0131c3539be00991bc9cd7004c7614e4b80264a2a671c01319c5392600991c09bc3004c94942178026085a06ec01301b9356e0098de09a8f004c8694d45802641c269bc013221d34460099110997f004c87f4ca580263e02651c01321c5328600990ac9923004c7e24c6f80263ec2626c0131e5120ce00988329853004c79d4c1780263cf2607c0131d810056009801489a3004c2684bf5a2fa01ba5f6c15702b2220411881168b43055c0ac85a111012f2e17088aa96cb1db4446426582ba056413f82648083137c0204afd8c422fda542c6c70b8d29662008d5a8633163c18c497785aa25da40bc157102d249e01e916089ef09fc27b491ba2362f6a487c59915f9242e2718a84920f034c94c44fd892613f2471c061218103360668c2891ab033463748c9819a328a461c0cd189923060668c0e917703345f648b3819a2f2a457c0cd194922b60668c90913b0334650489b802607c40f48fc282130b3c08448938aaa3be201fc19d007d1c2630e921486873f841a146a791de35cc6c38193199116861198116859716846c842a382ba05645b2889d1142133c26084cd098e109447140f781ee425a126cd1503b633fa109c3c500f215bc7bf41178426045c79c885e842705740ad88931f6e045c4618cbf10c907ce26084c70a75045e08b815d02b6224c7db8011118607cc4219033115907ce46181f302ba056c4498fb703d2133c2608011099a489c109888f1122225c65f927d11320d8c12684ad07ae226c3d7845308fa344c44f83f50d360d1c8fe8e6b11aa39ba126c89702ba056c4498fb7111e07a426084cd0b0222946bf83b7113e11848fe42139126489c461815d02b63edc75788bf197e3a1a08bc1f31ece0b2c052815d02b6224c7db80110102093408b82a3121e0b2c0f988af01e612340f48135011a05740ad88931f6e0bb43538709023a084c3c087630ef222347f482f91e421ac412285d08d4f10b40ae8159019e22cc353888c9167033c26780d1113a05141fa90951f2e1062457c0a50022020445742a3822e243c16580a503e6004404088930dde0a8c457889f08fa35fc44b8e89094d22be09a81e9011a055c0ad807514922daa151c89302ba056c7db824d9d0e223a109c1e9011a0bb40ae81590e1204743c087631fd20be435886e304da07dc13288cf038e229a08bc1e9121e0b2c09a808d112607cc0ae815b1f6e0bb40ac811716ca084c15188cd123603c424788af0e121e0412648af82ba056406786a784fa098a151c15d03d204d4046889302b63edc176858f0dce40343c08c171e8e3d94151870901e21a9c46442a383d2163c0ae815905da033c135860f0fde0a8c0ae815b11263edc464842f88fa3e92109c15d02b2045c0f4890f059604d4046889302b63edc176848d01e6084c2c786e7201a1e243c0811d019e09ac30787ef0cba2302109c15d02b2084c126cfe905f21b8c1368265124d084e0ae815b11263edc46681e90f021dcc81288a4822f07a448782cb026a02340ae815b11263edc17681590426241c24680f3049a233445d89270cba1b8c13886151fd21e2408b811d049636ba126c0f3091a10b40f48135011a05740ad88931f6e0bb4267858f0dce40343c487810e5e04747a387731eca1744459824d115e296412587ef1c9610bc1fa8e48849b07a42c7900d0f023d1c2e88f650ee61b9c246808d05da4094790824d111922ce079848d026a07a4046815d02b6224c7db82ed08a644a446288b3049a3c82483c90f11f607a409a82cb201a1e047a38f65112605740ad8fb7120e23240e3889e920f0b2c0f4858f112607cc353cd7f0abe40a41d9843c8427243c165889303e61bbc69b855f0426241c48f866308fa181c353490783d2163c373902915ba0ecc5fa847d120d084e69b855f03d2243c16581f30426163c81483b31a35084e45d80f3091a10b41658135014a3b641099283121601dc6a28d1106d2351a69bc2cb014a055c0ad8d37250635344524d37921e3d240788d369e93224c0f98d7f02ba056c7db88cd119203cc69b4d7f8dde41ba69bc135059640343c4872f059602940f9815702b60514826928308a635348948896921f02940ae815b11263edc45f801101023abc44842cb9186243c16382cb1121243e0ae815b11263edc4618cbf117d230e7b381f2917343447a481f885470a8c48741f5917e03c443241f3918605740ad88931f6e07a40ac8f61111e217c45080f1027234dc4878daf054607d40f98d7f111a22e47e388909aff07a40f981f509160bb40b7824d10ee1ba46bf4d3782ba056c4498fb7197e3f6c44848b9891607a4176815d02b21ba486887890f02047445c87ee9a2307a404682ed02ba05646888d3704961cca7b0c8c302ba056c4498fb703d2071c431815700223ce416881db03c222fc874808119fd3ce69138e869aff0a2444848c3912600444618d7f1ec2210c040885f02b6345474bc077112d35fe461815d02b6224c7db8d7f1121230e0ae815b11263edc4618f391d2e22fa79cc15d02b6224c7db80111e72) (ReplayFast.packedGroup 6 0xbb47ff839700ae0de40e4840d08420474080847b0faa1e6c94391550eb90726046858f039220247a38f6503f245547668f168393163c89885af250e3b348a240f7801601cc07b81e9107e41943f1880d1e36210a07bc073027a002c37281e901ee240c046858f0b5a204439280af002e20247a387b700e2045c161901d1bba19cc2d38157098213340ad857f1ac6126c0f4889905461c5444640f781ee15b40f4846f011a3ca401e858f18a6147c09e86e520ca3cbc0ab81591f2d03de2b681e90b1e04f46ee808d0dca226407b901303d202342c7813d1bba03dc3b181f91eca15842b4856d0dca122c0ab81590a3e0aa43dc8727015e02b401e8197004a07240de883c855307a4046858f027a377407b876303f23d942b085690ada1b9424582ed029a3ffc1cb831100b600a41548197039243f485f871f08ae19d43f783950c32185c3a342a983d21d8c7b28fff00b60c44046858f03f2140c28f85610ad204f46ee86e509160bb40a68f2908ae19d45f69155072a1fc43d486110fed07263bc8117058607a4176814d002e065c1a4914b0cb21c5c3f88059039103de2b0856d027a1f9439287b7221602bc05680171ffe015c647407381ee002c03985a702ae130400884cd02b602043ac885e81ef07a40a5800b00e6045c16182a905ba21c442f886301ee431c43742a983d2052c046800b0b1e045c161815702b60aa446d8ff3225e3c9c44c42a983d2052c046800b00e6163c08b82c310ca1b9c7f9912f1fd21e243db8fff06f621aa0a5c00b0b4e3a544214073801601cc0a5885110ae211c42180f103d2045c1618feb038e216c634875f1e8e1dd43c082a915ae197442490c710a9052e039800b026a052c28280751f0114160a5800b03d222ac84788968297002c039814b026a07a40468505015a1c7c7a38f650e3a22440e388be8e3b0b8408b450580ea3a5a0a5c1e9011a045c16186e7225e3d2474b407383d2002c039814b011a163c08b82c30022020428288ab05ba22447f9912f0abe01dc40b4505801601cc0a5813503d22ebc03a90670e3e1ecc2ce8915124241fc486414b822e0b0c0f481570022056c42d82dd0102210c4248d75205501ce5d7800b00e607a400581398b1e023484790b3112d01ce36c8117058607a442a88430cae118c2b6880b1e35002e0f48073011a002c0a581170586141438e813910be2194374905510d504e609e8117058607a409c86db00ea419c2c387e30f0e419486888e5117e199446e4139822e0b0c22c81391d06224238ec1170586244445088cb11be2ebc48e8f3b12111416039800b0296045c0f485051142232c4388075175e0b7409a9067123a249439080f317c21c2e39491f08a0b004404080730016045c161815702b604f4282885f10c62ebc16e886f10ea35d480e4505827a045c0f485050db601d483385870fc6419438582e111a11c2e08b8baf05ba248236dc88f175e227a282c11702720b6c4474139827a045c16181e900ea1cb483340738016052c08b883f10ae211c5d7885508b20b6c08b82c31d062122005c011010221640a581e9027201cc07a800b114221c40e3876120c5002e0f4800b038e40e442f400b83d21dec634800b0ec504e60a58117058607a441f885110ae210c09c80f1038e31a43b1875f0fca1dd482986af093e11a44294073829607a40398911114221c40e3813500ea31a4824906680e707a404680110102052c08b82c30a0a01cc43688db11321ba47a44073822e0b0c0f486db10be224407886e921a23a0c817897505461e243c0845900e6223439287b71e8e1c543e946db822e0b0c0f481c71cb631a403a8f47200a2192282c11703d20b8407a8875123e22aa07ac1e902b621b447a8898801707a42c886590db604f4245808d05da1f9439287b7209e127c87e8f5d20fa2bc42358017004e002c07a840b0d721d9438540f59e2e0cd42828fca80170c4402b8117058607a40a687a50f3e1c7400587ab00fe03d48aa876120a51c2e38a8017007a01c40f4815702b2056c83e8af118d233cc02d91550f621c2c38e8f5100fe26f479885b91ac51c5683e8af118d2473c8aa87b10e2a082a42cc87310b2052c4918913022e0b0c469892915b6238444a8e8295b7045c0f482dd114a233448fc0751d9d234e86580751149052e0a588d312522164439813503d2045c1618adb123e2ebc466865901e2229403a905323da419a56dc85910e607a40468117058603cc32b846315b6238436e8f4911492b6e08b82c303d20b6c45288cd00ea414c79a877891a7052c42c8873026a244c08b81e9114a01d4833871f1e8e31a40e382df1199052e0a588d309821ebc0088081099a00441b1815702b6358c40b89b911323b7c1a3889e91a71be408b86a11f45052e0a5881f822e055c2608011099a056c04082e3175e0d9c3d78831102e358c4dc88d3113d052e0a59105103e402c7908ada9f2f06f443b4f8183d2419c825872511a2204478d4f718072458a7b0c0771e693d2603a902c9e7b01b42ad81d49e77023c09d807920aa0d1c05686b1210a1c7a2d2c58d0ade169279cc2d11d053ca61e3813d1f4124e61df89389e2300840cc8f111fbd3c8626384c10a793be62978d5f0cce03fa761c6630d492dce09c8b729bbb11ac6ee47478e8e3d42760c51102b213ac3228ee50bb2)) (q (ReplayFast.packedGroup 6 0x343c2c3818d11f9002e000818b03d205640ad859d0016210c42381c7020336943b6824e801719cc08b82e10b3a002c3928011010200040f4815702b2056c046807311ea3a5c67f90231a1d01ce0f4808d00220204000815702b2223c45a90cf1d3a063c687400b802202040008117058607a40ab81590f12002c0468073219e01d416e8d0f117e063417c4073822e0b0c09c82f904de2d92005c7890ef2045c16181e91086212408088468003045c16181e90016000442d82e10b3a2124423883f108604dc07880730ef21e24080cff520a501ce3978001022e002c42d82e1107e167442380f1109204dc16181050002210c41f807b109d0006433826b0016045c03982e10b3a0044040811d029a07a404682c3099e130426684c7048e223c07880010ec61de43c48fe905f21abc35886e3054e07e44548245050a2232000c59d111e03c408b82e1029a000408581011149042e08b82c3099e130426684c70216228c3748975112d042e37683d11d2e1cbc08b82c30216114c253424784d6002c08b807305c216740088081023a0534000824704f6092c3c4427b822e0b0c7f490d1201a1b8c46588cd18ae233a125c1e9011a1c9474e803d051e48aa123c075002202040f4815b11e104760a681e9011a0bb40ae815902b604e40fa8865117e01d40e382dd176e345c686811d0496033c13d88b0829b04ec09a886480e7002c039813510e901ce00588ab04d6045c26084cd029a23445d782db00e6248443a80f3115601d447281e9011a045c16183131d3a00f418a87890e5e091a18ac1170586055c0ac8fe905f21b8c136831512550c4e490887501e622ac03a811705861c8439482478baa042a0a6c00b115609ac000814d01e221d20a6c1e9038e023408b82c302b60b740a6848b0d6e23044928fa907a224a20a6c1e905da05740ac811d019e053413d88bc829b05640ad814d048e092c1478da885bb07a40e3811705861d8c3bc82a983ee1ad4829414d822e0b0c0f482ed02ba05640ad82a51b4e1de408e8249051e377a09cc11717962242005c84b04d604e43399283029a002c41881170982004426687af1a260d945d782e2801719cc418800100161bec771400b83d2002c84783c505b9053633988312506205a09cc3b300020aa409c83d1250640f43398831022e0b0c267815709821334263815b1ac6205c451814d112104e609c800a862301dc36e902e827304e416ec11702020b6c16e4139827207a216ec1e910be3fac43141019d2a224444b810110bd0aa6339815702b6210c9418e74854701d4864426b90ba1db443c82a3111621dc420811703d20574008815902b601d4040826b05b60a2c43d81c71a2e34341228d18854721dc42081e90022056c2ce887b010223d442e426b8ce6045c43e82e312ee2ebc442424f83d221040b7884483cb0e3c70e41c9828a42520a6c3c3029711ac74141018dce045c16181e9078a01dc81740f78c42193207ac15d02b2221a039c57f1d1d00a61f183ae80173a544524001805207a4425808d00020044039859d0102002c43688db118e226409a8075038e2dac00884cd02b60d8c482836d1a39002e008884b0002003c1dc8897118a235c4258001077a0ecc09d8117058607a400581c70d5e31a43af877520a64094078886f087a21c2039c81f0053212c08b801105b60204014811705c20044040884b00020ee402cc831102d00a607a88c68017045c16181e9038e316c17e4001822e0b0c0f4800b0b1e01cc07b814b011a01640008ff3225e3f2486888b9071e1e243c087870e4a3d1c40687d31eca0c6400b80250a8a07940144059827a0234372858f0f721ecc83a87650e4e1f7c4048f6503f202bc056849f226216bc0128017071e1514014c4d5032e15d48b888028003002c07b814b039201cc09e81e90dca122c2c78fff072e00a491482a30002265c218843304d500060f482a906960d34188808d029a00047ad8f29217e41ac3ef8017004e135428087cf0aea3bec3fe865b00b20c4c21a400183d20aa422c84310866040409e81e9011a0cb4372848b03d2163c176815d02b200042d78ed110222024307840b22ca3d1c067824f03f1000628f84d50a022fb476e87fd10061ffc380871b0e06452c2938001084a0cd2154c34d027a0234372858f1eca396c3b18f470fca1c94404849f16f602bc89885af002e135429142a380e6052c09e800b0dca126c24585a703d2055c0ad908d093e10c4219810100e209ac1ef8d0684d70cb40f4858f05da05740ac8aa50b5a1504408860f08164594067824f849e09ac2df4101827a07a404686e50916163c17690fd05421ccc38f851f081a3d1c3f78bed03f2093c3a340298296002c07b81c91ffe01cc09e81e9011a1b942c781010ec620447b281f9226216bc281851f09aa00a4151915505521eb43d4908d0fb21c0c24f8bed08f6109c29342a386ee0dec85f402983d202342c7876303f20e5c0148f651ffe016c3728811226216bc26a831105460aa42369016855308447639154854707a42c786e5102216bc26a851f0a8a1d8c0fc848b05da05740ab8011029a2dcc0f281df01020e546808bed0ba6141c3f841c9822e07a448a88db05ba226443688d9118d040609e81e9011a1c940568101113201d44364101827a023439280ad015e1b943f2849f0916) (ReplayFast.packedGroup 6 0x45c3768e490b81212e0b680cb093e097c2ea84d09093181c37586a4908f073419ac11702d20cd2422d24b03ad1e4e26f837f0f26209a404c84310122672421c2d305a226d224ac117012e12545fc484190820b4c16889c6892b166480190ab092a2dba40fc0bd103d210657c82d7134120fe50282d105a6260a3dec7bd079920f66908ae8903f32fc8d780368bb313c42ec85848f4b16dc27485510a22134424f8e27035e3f0429e45d98af61bb42ec86870f49205e7378458901b1a442a044078486101c31747cf822e1f3a405c54109a1202616b8aee81d703ac401c0e302651ffe28c84cc8f3f16c43ad8551171201a43cf47f7830a146426681548fe3009428185248fdf16c43cf40c5828203123c6c02f00c21e323f2c01b00861c341b488ec8fbf194c29347d386d20c3a3e7cca3057d1ee62748bab0a6d1ece23d81888f5b199423d8c908f4b11ec26847a197ee193c2788e6e8f3f045c29584e90b6e1254268478d822e005233ec6770cfa38423bdc94f12d609c44aa4779a3d225123bbd2971c691dd634684ce8ed3424436947619b2234ac0f38e068ebf049409880c48ebb45a44b9853e8eb31af436585c48e9b49247114747a1ea37f2399cae904e22ad2396c7cd085101f60f5807c821f150c087406780d6019c283472784e22aca38ec1d524961d6c0ea92530986122429d471b9a5636440ee8dd28e2f3ccc57d850d0a79003e007800d0a523be238ac2b703ad068e137816f03451c3e94889548dcf0bc46af84308db70bbc37d84ce8da729b4532842514d1115e237845713591b3e07c80148d830fac8ec8fb28d6343a43bb8a46882b1054853467589d21da2335cd271c2a0dbc709466182d2161232eced91d8a170a32dccd924ee38ac1b48e1c8cb30f54771465385e60354099464785361bd40a2862301aa2bec94486508897050404b81328347068c3a68f2286b30d64335844b076118ce2dc84e919ed186637790468aeb08dc076438389ce477a01bc037006604ca004c4d700110c0617a82f30706032a12ec0bf016e03547e081331a8a097403480fe84b3166437d82ef028e424c4b980971f7e0c04099857504b20f2c25c84c308f61a342c24301a00625cc84985990df60bbc1578069060232bc0eb8fd10c86492a30bc069026518468cd91c9238905862708160849f093c7b845e1849e3b021d3c24f074d17661278d688bab093c60145d3849e342a180c24f06010976127825c8b7f093c4b745ad849e27222cec24f242d15d612791b28ad3093c92b4561849e48ba2a0c24f0bb1149e1278ea28a47093c9324507849e3bb2282c24f2231133e1279176899b093c329449f849e178224cc24f19411256127907a805b093c0164493849e198223dc24f1f3911ae127864688b3093c614443d849e3b9221ac24f1dd510ce1278f1e8863093c3694133849e04ca206ce6f0c990ed65048a0713e228444fd83b5141d102e1278f71067d09ee876827a8813007c7b543eb805e06bc80d43df82de368a1cbc3c7144901f6779801d00f90e5626284bd0a750e0e55a816f15350d362128a9902de2aca127c24f1d5a30c2005c5cd00150d2e00c9072869300640c78b70866b086426840458032441c3878044865b07ac1c691d286530fe41914045803200940c7804485f3102417c87a107d50c56288853a80070a7c001431399562cda17cc4091e2d0a162a8869d0afd047608e89b4849f0a14127849316110b768af8050859300340284285850a093c4d24285849e125422c8b0684f709ec4df8457137509ee22c846f16b909ae26484bd0b01093e127826b09261264142836b06e23b9c76c824f04d6124c24c83d904f5093e24a84991892093c1af428584d6124c24c828518da0df4765428584d6124c24c83d91db209ea135c28509321254135835f18490a161b5837706e20b2414285b91d8a31fa142c6cf0d820a142e242c986e21b3c36085c11db23072142ced918e109ae13584c3099213346488285092a43b2142c26b098613342648c9109261254599845f167d09ae360824f04d60a1464f837118fd0a161c4837718d909ee13d838306ee324a13dcc9f06d6329a135c4bb099a132476284b6849f12ec24a84991e960d84194824f18fe0e3c5e2424f87120e2c5ea424b8a6a013c327823f0385091e2358ebe83eb168c24c82f512e1053636586bf0b3e166c09cc0730c990476164899c821732947574101a1ca0612040c46b0f1901ce304860109a1016667c8535241a31ba005c4e700420ff43194001820201cc005800100e201e402c40018202000408b8157002205640ad808119fe343c0c682310635040608080730016045c16188ab111e1b6c16d885f029a224423180f30dba4062080c15b03d2000403981010022020447a811700160a741718159021605bc1458c0b1b5a09cc453410b82b607a403981010022020447a8b64820300040f4815702b2056c080885f038e36946bd816f031a37243b6828b1161040608b800b053a0bdc171407380e6002c42d8117058607a40ab801102b6210c0e38847175e0b6c42a883f0102212432b84631aea22da039c001031605640ad81008017002c00081e902b2056c2ce885f10c6071c6d2816f0eda2182005c001022e0b0c0ab801102b20b842ce8081172e002c07881f5108e223c45a8073219e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x54c0278ce90086381c0bb80c302a202940c581a91b5e00944e68e0f0b62235a0a8c153008602942d3818b1ede380c0278ce90186054470685c310c23b64700415182ee054c7038027014a062c29881a91f7e054439b8ed90f3e381470087e51b9505467038027014a383c4e687af1c01010e0bb8153014a169c0c583d51d9238040218e0d09b2054470192591b5e140c0278ce9003600942924151814a062c430804f19d1010e0a981771d920f54052818b0a6214ac0d481b50b7216d42de8043067e495487290368087380470784df19d2006c6d7802502a20c3460a8e030fa614243ee8043233210c438685670e021d143f58f171ea2172c203403f83b6337401f8dce82ef265c0bb896f009e1eb40a99093037a42ac45e8933057e291a499d09321aa24cc40441bd82ee25bc76c8997009e06f40a980a50b4e062c1ea9259129e37644b881db1341253e02781770f5a253c0de49a19bb233846e78cdd09b63e424cbc18b02a6013c3d68177037a169c05287cf1307251492c4971999236344308d8a8f9f36247068ce91c06136c00c8f9082ef05dc3d6804f02a6424c052852b035a3efc4b785b91db2435485587cf148e25c23f2c3930fc925c66c48daf19d22a24700496f82a645cc87d87ac8fa736bc7078ce91c023814012925e82ef1eb402781532126062c0e181b90a6214ac4b785b90b6e125485590d50f9e291c2dc92250b6e12542d88ed9022e381c6c48e01247a212c0bb854f0fa525be02781c30a6206e43d68153031625bc4b8917300c232242e286ed12eb424c40449719c0e362470787af1c020dfc187496f809e06e40a991730f5a253e0b680cb103d1eb60c585a7014a054c02780c311b616e41ea81bd24b2253c06085bb232a424c10cc117148e202410c87ac929f36246928e0d1c0633a426d80171f2125167fc8b7e8fa71f4c702492b980a076c5ed49299b0e076c6e449119b22076c6e948f39d122dfa126d0dd049a079c0f08d7a8bcb1794120466da29a19b2473cded1a46079c6c348a78af215ec60b88a691b720d46c48d2503d6383a02cc8f309ea0162455c68d0a9a16123efd1af23291a6634e86a10af21a64008c011174a307c47346998de615ec46946978bfe46820a9c239009e054c938418982da032c8d7869882a7013c0a98fcf012a06240638141244a15a4147869682a714ac02781410312054c80180b5051e1f7a433cb0715262c2456f8af5159119666b28b0288ab031c872865d1c520b2c32c85c510f6164c3a68ebb0cb62c041c98dd11c56077c6c7421d8d42087213dc6ed08a906260a9900304f6013c81b80c3012a024c2dc85bb1ab606f40e1828303111ece376814f0b8d19b660290df177106260b680cb031232143d942ab8cd60e041b48d2884f7054c11c8d6282a7054c13d90d500c221cc0ad886684f7054c0278141206e469404b875a82ef099c49486bd0d963af20a9c1531f7e09ec0bb8cbe84f7054c04b903682a719b4472828f228e0aac77a84c3009e054c88e81c1206248f20a9c239228e0b7c1578ef50976130c8a78141009e06e448886bd02a5098613d8b5a82a7054c0ad87f3228e0abc2e288db017a22a413088aa9253189c13349258c4e40c2490c4e90b09247e03491a6923b43147704915882210c2489c55d09a12446450828f11db23b40dc421d843a0b8a486c06903ad2426060846b19f5241629486e708b20b8a481cef509761c723bac4e9249614f43ba858491fb34447e7466d8df6445a334c2c10cd219b2478c063076123b6288852691cb0a3c0278cfa8fbf06e40b680cb235e1f7a34bd22b00290a162a89121050a39bc34b864c91c718847b148e180c6157246fc6cb0d7e193246ec50f249d236e1788431110f10cc44348d98d9a04bc20e48d7a1ca2fa4953808690df21bc2df475b8eb621cc8a680930265234e7378648918b1bb4462843091a316145ec854f00dd21961b48d608c031bcc30486010c0e219425b457f8baa15fa158c5590561233e33791c6919b1bb42e048cb84460b0407c8d5a918f15a404348c5874e0d043128c9085630ac40e948c18ac23e5245fc2c105c521a637688688183049409880c0917b1aec54248b7855a0b0245ac24f068122c601b81809157238c157869988f6149a347c68f0d3122a605e80b50265229e3138430855b1b141568266914b00cc0c348a3801a3a1a450c2e30556482244fc4c51f292266311827f145d225e3758522912b0bd47df81410a0922460f881e905ea10c410286270a32061a447c59903e207a417a86f31cde10c2446c47b030d222e2138ae2843b087416048878cd21342442c4970c52134243ed0070d7e468a336c66d09a11a6634c843090f70e9c19f46278c56189c26845578aae10c243cc23d0c9d21de2a884d090eb34fc31b8d4290e70abc438c069195d21be157813290db1a3434b843090d712ec0b5486785ea303c22544159aae1aa201cc0390829031e0928131018d21962ea858490b3216431e863b1ce5218e36186d10b8103760b48c55180e496401d862d01ba166c9538d5a90c3006c26c8f9090bf161432f84d090bb2c8c93c89a880f701ec03c892c90b701d44ce48599c9e18dc72640098c72002242bc5d50ba6161242ac62f0ba50cd615f866d0669214e2bb8d12909321243628a2e90a33edc7698660909f) (ReplayFast.packedGroup 6 0x139c0c791be86670e4c1e68be719ad0686165836d1ff237420a3c33307261ef2012cec5004901060e389fa804b010c7a683671b32010c02c87d32006009428881471e9a01042ae4147828e2522020c7dd06fe1f4c8018043004a406c0118fb309a605b41b3851f0b4e0294020826d07221e4c4e6882703421e443a5874f0f763d1c3c383cf19e63c8c5484391a006010c1f58f4d199101063ee837f004a1f4c80180432036008c1a98f6f07d609ec7a68367249602940208ccd0fa23aec667839315c2282413a8b1a804b010c7a68367004a366202dc3690a92016a012c04304f63d341b38bdb0fba1f4c92580591c5235ec2ae8d730a8a0dfc0128825028e1b6c2cb8ebb1b1e016c3a6919d2029016e02d839309fe0cca012c7dd00863d343e9855d06fe0d9c6b980a50722266c012804086cf0d9c3e9900300861444080827a86cf101c1b387d300863d34052855d151236fa203c7d32006010c7a6840707d6266a203c7d300863d344cd8d0507230e443e9804304f63d3420380b901c6231a1c8c7d300863d3402c882f0f9e0a342e286cb1e650d9e3e99003008609ec1b3851102010d9e2d3827b00863d349258f210fa6400c3ee8367072202940ef8da50aba00940c789cc87231f4c0218f4d13350d9e0ef80a507d6101c6d2855d00420dfc7ab878f0f221c043dd83cd072246743a683331ba2018c5b083668fbb1f4c0218f4d00b20b2a3e9c04304f6492c77a8059012e01842cc8e871f9d1f3e13d80431e9a20bc02c900307d61af479980871276018c32d47ad82de2ab237fc6ff140d1e7e2ac81d28dff2b7c1378afb155918065868d71140d036617984d10c4e127c06c42818ab210c213dc0590186488c8a48d6311b609ec37991d90b8a0504449427b80b2030c8a48d630ebe488c8be804308960996925809ba3fe031202cc059013609ec13f82650e8909ee02c809b0c460bcc02185b5050209ec3008f4d0f3e45ca300cd63059a45248d2822284f7026c02c86f30b6a148c297852905e6056c2ac84d1093e3f0204dc0590de6010c04d816b1e9a13e4300409b813602f402c910501761bcc1eb83b3008609ec7e885c110d21fcc4fa8e9f0297184c50389ff1422052c50b427b813601642da827b0dfe45ca3cfc52f0de6489c48246ff8de608c411e8f750c9a489c04388e116a509ee04d914f04f6016404d85b5229e3bd42ac846b0a13241c65f4347868e0f7a04dc09b0a121bfa3a2c6f31caa44742e0864b0b2601ca37fc0590de6010c5aa8601a3421702284c09b0a12026c0218fdd1f7e45242da815700b218046af89088137026c6b142b1941a282c2108a108137056c02c86f30086395446d86ff01361d142e085931af1026e860809b05611d162da890900b11bfe02c80b70dfd1c365dc8c3703d62f6a37fc15b046208f489e850700d234da358cec3090d180643581d28a4b496485d422f93fe281c508897f08da3afa115cb09161e2694237817796123a0c56f4059808608ac2928177200608bc02c827d223a05ac25c822901b108be37d8601212501660bb9003008608ac0b584b903061494434805907ae0ecc117823503c70a346e48dfd03c637b2117c2c3045e0a3411080808c0308bc8d14177a1f605da111c223045e099a0bbc0590456055c0bb458b9a4637f40f68dec8a4b08ac0218f4c8a1308e4166cb67248a3e1a115c22b00b20f5c02182cd10d2218c2928d05016a02f42848e9f016a0ecc87282030acf184c040455da4c63872040c28d13fe281c50b80811421149687d822a8a1346bc32943359b123834674819d0f9d0b361158043059a341419a4407980a30dc0ef8bda866b46bc8b980b5017a194c1468231105d0c36286862e859b010c925914f1dea09ee40f8fbe845701646b1815b02ef40d40328095002901661eb8043016e02fc02c914910d2218c0b584bb02ee086411586fb212608bc79b422b81762d5437f84fb02ae08ac12cc0f91a6d08ae05d8b67024e351417184831f0e383c7008dcb0b16382a10cc06903aa1664743417790c605da02cc0bb11b6358c02c82f1055e02fc05b817781be04ca02cc0bb1ac6010c05b80bf11b601640bb886905c505de0218259246e0f2a0a9c09b03a50166925891f03a60bd49078b790265010e0a99093008620240bb821900b2013c855804302a615e43d987ef210e1ac210cc1530086424c02c827b101105de0bb8059018606d42e187b309ea45f40a99093008616140aa80dd0aa20cd20d8ca3301b901660bb80590b66054c0d881bd043208a4428421982a6010c8498a46837b45b486a41b1809e01642dc85bb232a03040a9909302ee010c11a82190381069e0bd88a680b3010c0a9909300b2213c40440dd81ba2bbc1668ac282a31bb435240dd85a60b1456a405982a616d42de88e521f6010c06e8ff900b225d206ecc0503c630da02cc52b0a62045c6ab86a50aba202a021c17702a6045c021805902a6010c29a8e0d182a05dc08b80a50b4e062c1ea8ec91c02136406e8e0324b236bc0a88ce900361fc20a8c5350362310430088f881bb383431880a50316450443087f519d21d140d881a71bda36bc7a8824504563792021c17702a6010c7648e008087010c02790ab0186054c674815102ee02942d3818b003606f470684d90fe236bc06e92590a36400c42390b4837b)) (q (ReplayFast.packedGroup 6 0x15ec0ef821d004615ec3768177002209342a890930086026c2d980b7012600bc523866511221fda049c011049a008c10e86ed013602dc05f85b30af61544849811700862e242668e6f0c4e024c14688e6843b05dc0c4c01112e905de0118011049a1544336811700860624376857b02ee077e2dc81de82ef004401181891db238043768d25049a424c04d83b307aa0f5c2bb8e0506ea05dc1ff8b028137008c2a88fd50135077e2d887a51f7e2e242038264831300446928023049a154484980430b0a13cc2748e0103121d841ea83d70aee38141ba822a831338346928d890702281c0cd80e911cd052e50b8a1108de25fa0a3c2c505a22662080cc2b12fe044c507409589e21832049d14d03bd016607d80f90ce1004e20f8c2c8023004c47f80108027004402c8093012a004c14980bb0a123db47bb8366818b0da419940958022448c011809302aa0164161804300260ecc33680c5206a025404b8185029503160a08831016e051c09980e3181e193c27888d080270164008802301263bdc41886f3002502f61c2836b06fa353a009cb8d23e6004a04cc16f19e5024e04980c50132008c2bd80110d1a15e4447869d0de6016402185b3017a225c0c48613020208c4325410190fe39ba062c0c50133008c34e801100b202645c690768133008c76c801100b20f5434c4081842a4822008cd050a3a004402c822f01020264179802302aa050402186c50d763f5427f844e8133020406a82f3045e050400880c3235e43e401180110a3a08bc04080c30e6e3b6406a82f302aa0164021844b171a040430990d5043a3cca040c141002202641178059117a08bc00890ab0046152428e815500220164161804321ca15740c386130df202022aec5490046147411780591faa43541b3421d843a35945034549845e0044061422f80461474008805900860f5c11782f301aa15248d788a88a93055481a8095012e06148c99035012e055404a81850c263a32117c3d700460ecc28e81550022016402185490aba159c36488a916d20a34117455d80460f5c1d9851d02aa004402c82c3008621cc801855c8acf008c2dd83d7076614740aa801100b20b0c02188950abb060c2b3454987ae0ecc28e8141002201641618043018240d48ca80971162159a28ec0230d4212b40088059008608c428e422f8c2608ba28ec76702823d0474644ff830a42ac01b43918046010c56681011966171a156c2e3055a0e42273c5410c19134e50387ad15250f3e58283cf161912262ce924f09a102e6314851c80df01bc07c82e2816716646bb401180b2008c0218011017202cc8d78653091205547cf84d30da2200c3e2888122463a32269c043002202e405980bb235e194c011848902aa3e7c02c82c320b6171c36186f9100625144408081940e32ec04044898166016405d86ed0b8e1b4428340c58176024a008c0590046010c00886cb0b2616542cc85970b6635dc9118141018a19743ad8b8f0e360aac5868a07110246c45829123079f1094584409380b21eca008c02300b200442e386ed02aa1be4911917d171a19b4021865d028203142258c610126407c3ad8ba50e360aac5868a07161222048d892688023008c33683d7016e02fc00884c10af60eac1e787c48023008c33680bf016e00442c2883117b2153c6f08133079f34140a34011804619b42dd8ed9016e0f5402588ab0862010c2bc86a1112200443138043004615e41e782e1051a03a418d43cf923e47bc60081d280b3016401185b9079e031c91285b109d222ac2358f14880f39bc37343cf880e0f3c02c802309d246bc4558bd918160d9a22aca93140e1124556444d9b2236dc0c68df4880f0f3c02c802309d215e49138e6f08990f3e1e780230b721d7c02c85b10b6e13a402188ab0b0a2f6432e846b0a46153c38d89730636389c15586fe879f008c2dc875f00b214a42d884e90af21a843468817095a10d40ad8c410e363dbc47543cd9b6a36cc1998da480b3016401184e90086492c2c2405985c2008c2dc85b700860164063877480b3016401185b9235e489c87286a10b6e010c05c80b31d8a3a246b286530eea24ec1188c1280b3008c2dc875f0b6e010c3ba402380b2008c2e14393930225ec138897c872308541604197832e1fc21b3c225117d09ee6a6882903c2079c6c141df82b6012c071813300d200520a3c04b0d9e0b8a012c4b9098a1832011c059008609ec7a680250de6476401181df0b2e1fcc6e184548047008c0218f4d1b323dbc13d814700c649740ef41478046016401291d9008609ec7a685a7014a077c3f98d8d1b1e35ec165836d0665008e13d802300c6077c2cb925c80473b140a38b7f233a016401291d900860d4c01180a50cb60d9a0efc02500b212220d0c4030419051e01181470342077c02c80250de6010c13d8f4d08a9077e7b780250a5e1bcc021827b00b21b047628ddb1c4638746df85c500b648fc71541a180b200948ec852f008609ec030871c828f008c02c8e348047016401291d904f6010c05281470de63b8c5f4800d004646741a981df0a5e3d344818cdd034236940c787af233237320a3c1df028e0094379804304f63d3402c85c523b21fcc22a41479ede009429786f3008609ec7a680590b4e029436085c523b21fcc3a68da503420b2c0a3923f1ba10d9e70e8cf11b7e) (ReplayFast.packedGroup 6 0x64c5cd41398a521bcc09c418d819606345ed4449986e0e345dc44338de6193209ccb530271101e4bf8a1705aa27fa1ebc9a304e626421eac45515bd0f366d781951c190e1606b838521210e466fa8def0702348a1c2c6cd09110dae88e8650866b428408643338602284218bc88b15d9099e2648559061a10c2125c2c715a90866637891282df27fc548816f1551083e3768e550b82164c34b41779c3605420b9ca9f02de2ae2021c49b21e205cc2338469137d00fe01f8e7d10c9004e5368a5104e228f2008c141002600441078043009e05dc0098043009e48ac47e417787ae05da107c0130496010a0efc57b0dda324460b8496834f14944fb41858dda05b40658159034d031e4428430818b386c23540c38de63952009c01300220a3c4ef4043802600444ef40138316004c02180c31e9a031406385110fbe00de5b48141006e112c0c240c78026030c0c580431e9a25cc10c801103be46d406341df91de361a061c2350022086406183d72459030e0a080130186246c91288c68087004c0c581df00861d9c7eb820f223a03541148266841f062c009820f0b32025c8b69034808709f40ef82190026062c0088e93062e331c04b9035008644743b440438b32400c02181550ffe2dba18bc1df031605b4065814100261f7c45841df84320504009818b0022184c0ef83d702ee004c11a86128433004c0c58335043214a45b482931e29086619a81590026062c14987671fae1d12071c59913e9010e8728186802705040c5804b06661bb41b5801302b244d405983eb0a2247e48018097114e194c2e2821904ba492a009c011066a004c17782f3018e03a460940138666053c19a801100260c5c916401386d60cd400983cd22920ccc0c580110b723ee4226850d1fa6174c256401383160dac19a804b02820e1400986cb0b2a0e42009c36b0096062c0a08335070a2fa489180e304da3c847628fbf06661bb400883d50b8a02ec05b81331a8a062c790924b00261bb45f483d50b8a0ecc3698769086642ec36284eb1e12114c682818b14be010c4dc8ebf14a90f560c5924b1e421bb4274843286d70ccc376818b00220dac0ac9135016631ec2e385c107aa15ec2bc85d924b2101c219c6d30ed21b1444244079cde41da1b0c0e911010d1e73788d30d0e10c2199c04b0282062c1998361068e0fac92591f92006025c10c8652868f0d84008818b066602cc63d8141068e101c85d86d2880f062c19980b318f60504025834706c200440c385190ed10d860c58333016644d402586f306c214a41f591f916d2400c22585230ab208621b0c6f303160ccc89a81590b8e17040aa8f9f203e09748014347868e4962199c0111f7e0cd41b086cb0b2a165c199839180220e421b0c18b066a0dac925836112420c5a1e6c18b009605041c2cf2116fe3a24630436b866a00441b586cb0b2a165c1c28391a362448c36943859f7e0044199c9731e660cca1b5cc7b06c30cd4008922c868f2514630433598162bec7df801105260cce51e8a3508922942162c06b06c1099651f8a57089228da10ec037030907f66c487fb1c01077e7eb85c2837b262c16a8a8e83630b1c39a41978cca05420c7c6c70d51062653782d5130905de7a086d2818b032c0628193031a2e52080c65300d634da063ca3b14b609bc52140c581962e7c0c78bdc817f05b40c1809b819611ea049c4c3099218bc219404394ea28e44f48a4114fa0d1c543402394de29444c2897714cd004601180431fae004201fce811cfa3552008c0230086169c0528011022e424c04980c50af215ec04d8ed9017e00fc2dc85b104ca031c11790d50a22143c10e8910807f02fc04d8023018a024c0089093008602940bb83d507ae16cc39b803f037a400a01fc5b31db215ec376811721aa376449581010c260d4c01f8d8b1b1e062428c847b099a215c331886706e236520c4c6ed114e060a080c9ff1422281c16286e9020227ea05fc09300463b6404d80c50af615e43768011022e010c60a80bf0b7216c4132822f21aa144428784cf03123dbc3318250817f026c00880430b4e029470681df032d026e01180c50af615e404980112126045c02185a7014a02ec04d90031db202fc48881fd07d606c410ecf6f0e6e0872117c8171f7108761178adf079a0b142698ac90c4e47820fec8bd1466291a05fc0930136400c05d80c50dda004402181fd0b8e22f46bb80be82ef1ecc062c0930022424c0118177043a099486a8809018909962db84e90b723efc2888494818b004410e809300463b6470081770b72381c6c480430b4e02948018dcb04ca3dbc7018737018a3812132cce9014a0d4c5448dae845f08bc0ed8d8b1b1a363c02d8d72845f37341b48dd0843b00448498177101207f604d900307d6024c01180050b7200440d88f6f0e6e06220d8c0930022045c8ce803111e506266e58e011c0e36bc701805b1c0905de049802302ee06c486a818903bf3efc04980110b4e02944c18334836305dc00880430b4e02948018dd90312065e6c48ce9066a136c00c8353032e36ba0bbc09b02ee024c05d88bd0022424c0d841778126026c0089003017622f402180bf005e0e4205fcdcb03fa27c40e38a3313f5026e0498011004643543c68fbe8127008c0498011049a15446bc40938046004412685510cda045c021821d0dda))) (q (q (ReplayFast.packedGroup 6 0x82c3888abe8e9b07f40c391bb01110a864f5892f0542278a28aca1d1436108450c4029830e125476d82ad03fa14547a680370e9e12e425d84ed0f221d340148341215246323a6c39707c2214c3a6474f892a3b6c0fe80370e9e1de479e8315216d1de601b82ad03fa12540c38edb0e9e1e4429d850f07611d3e7a6839707c21ddc4ef474d8eee1c1e6c891d31c291b9e0ad872d00e514560fe82ad1e9a00dc06b8f430c42237478a8edb0a7613ac32686eb0a2a156e4f489dd13d624bc4bc927513dd145641a870683fb0ab47a68187006e004400085150b7216c460581fd1fc6156c4ef8011000216c40fe85b90e3615743a4854f027115760088b628ab701c4042874913be24d45048a1113fe27c41de86e9122240ba28ac0370a2a3d344058d6313bd145601b82ad00223b6c29787af0022000409c855b0f4a281a27bc01107b512560ad8187206a018678a8061181d11563a3837f1d6618ec2018a28855b00dc6c0418782463eea06cc931127900de0c385f7030e3d3435381590a222da40768123006e13a467e853b0de607f47f18207070e03620fec551027100de7a686a70a222da407681231eda115401b816d030e302c28a87910a7613ac2768f7503fa3b54103901b1f82225c8af8847055a0afc42788410e9d07f60c38f4d0d4e144428a853b09d63dd4276879118163db422a80370c623b6c0fe84950e9a188c44b88a0892b211c373874683fb3d3435385150f1a1de47b684550a2200dc5b48edb030e14ec27584ed11b61d340be88db1816157427b806d0f4a12544208a4b03f912563a784948e9b3d343538511030e302c0b688030e991de68c6901a8a2b3d34353851116d203b409181870de614547f181831f82188c116864c8a2b3db422a8f4d0d4e144401b81870fa21de40c38f4d0d4e14445b480ed024614bc3798f6d08aa00dc2e285150bc200ec326861d158e0ec41ed47d19e9a1a9c2888b6901da048c430852f0c62115442387471f823e342cc85e10f5e1b9a3bcc5b50b2e1de4414474d94a229a451e8a6504de46b43f345158de647e43e88fc1045a3dd227dc50f1169061e43187670452061c77883aa830f3db422a88630ece08e4181886502d612e401b8229047e13ec0c3915f0e6a14543a7874c90cb218c7b68aa7045208e47d7922d051a33d44048c01148d218e7a6853f0d4e14447d98b691f7213ac27680ed024621849168747108e3acc31d86e690c300448af8edb1fc6406a427ca8114ae28dc4a38a7f149602342c788b8908f089446d484199d606646cd84031b1520c61d780a1203520a66c88ced033237d2413cf791be9209626784d084d327dc19d916b0a2e09a2383ca13126a28440a58707142d207e503893507862842405c011011120164b38075135d081e2888b2a839b073410346e79d660dfc20186e71ed6173c6c2819919c91ece29f878d0f651cb62aa855908790a160ad82848bef17dc32745fd8f2a18dc39645f7847e1d9a259c5fd096617da401ce932396012228ccee91d26105c20c851923951fce5118a1e8753351c1d443799a9639c205ecb0f15be0b544d2403f807e02f43f98378840f226c10347ff8baa245a13dca4904f51fde20183fb1cd91fd64208a8314ae0b544c447f38716347a3f8c41f08a11fbe37a88f68fd7277c536852114d50d7e264835e8fcb080c8cb46998d3218dc5a343658aae0d920f2c7e51a4e079470c47e58fca0e241c58d328fcb38fc1c68d2e8fbf15dc3d2c7a513710c8e6c483231c01192e375864a8aaf154c2ab47dd88720fc21bccd5106f239e23e9c02f18f21f46291888c88b3116443681168f831cd444444898f8236721c3c2f30c4617521b7d01109110db63e8836d06de34ca1b6c38706da34a23e8cd2b1c4a0dec71a436f86de38aa3e7c78d122d1ece3d989168f7b062452846498dea19223ddc8d9018d1ece30386eb08191e963d290831a651e961b987a48f5b35b487047a586f6349a3c9cfe11f121ab22aec6230ab91b9e01086e68c5718ac80f4791a35248ca3c6c4c3097614ea3c3cf3d1ac51d7e66d8b088eb70b54561474f9fde37fa3a6cd231bfe37bc6658de2868f1bac1a3474b8cda21b412647459b7638f40c88d948e6f13a429d84c31b391cd67218dfb0c6e37fa1cbc937144e24dc49c83968e3b34c46cb81e71c191b9e00f8cfe861f36241878e008db7281c586852116151b066c4877d1c01016e6fa8def1b5a37c46e4805b1be5080e89a802f2266025c10146a9899227021a1c51b06851a6670f8e2d06ea34d234bc6f30dcd0d2e0ce834a8d1b0b447a445a587723cea1ddc3b70b490a861dd82a08cd717645fc403f876600fa32ed12b1d5d18362ec8c4c88ab1154609418d831a304a1acc59b06b1112e17a844a8c0b0efc7ff45d9a40600022cec439097a0fd22c9c57b0af2004400084d0813705b404d456785a220122aed21d0029152608b8e4885570aac3358e2506ea34aa292c1bd14b50dfe6c58e1d03d6349a1b4c36906fe18121b4ce5f06d2398a10cc0110002086228ec6fb1f1d142644d8ee089ff00546888bf4817b00fc7488d6706ea3a0201fc0bd007d12b637985b5001e10c224bc4971a663fdc6954497892e38541c68e34892f0e1c1c08e1c892b37bc3fd8d8681b316c42db851101b111ee90e8e6a88cf158420d44558196) (ReplayFast.packedGroup 6 0x6044fa80330761156e89d84b28173351c05c45159d562c2a282ccd3188d02e619c80b888e314342e9443b87ea10ec48a88c08577354c15d445b88e211cc22d89ce8497092c57744b181ae106c1d6c6bd07590ae661589d105710aee52c8e8b07f23a6215cc2bb0572178c8ed43ad8d8a1b2c06342ed85da0eb2055c077015508ae36286cb0d9a031a05ec0bd0455125610a80810d8a0aea1edc01107b6170a244c2db053109460348714805300a41288017172206fa228c66708a10946128802887af1ccc59e439387ae0e4a1edc84d07b5119e58d8271155d051e0a38ac5133d069688e8f32805300a40d243d787ae09d41378994882b264c13889b2854704f4151420b855a3a0c40241038206277a030c1450df212aa014c0290472082a014c061028a00a420a851d1eda061c329801280c348b4014c80b00c2142420a85b9002200a41148faf0a3a16e41668f3d0f4a115220ac20b00c216e411c880b0b163bbc52f440b982e1a921c8c24f0266102c053c09d0029018640580170316018411f822904723ebc284851d00220e4400880130ef6029c5238809082a15e44e14391904e37fc1c88def19ce25ac4b085f116ed11565568adf04e22c3220ac6ed0a921712207c07b148e3492053cd251c0e029c67442fb8dda0bea1eac6271e6501860dc806087530b8c11288ce87470bc4460903e872f019430b436f89623c140b0407b80f63dea1b4c33b067a130c39c43499bde348c1c58df8860f20243de407b80f62d5a17dc01100021052160c08d0d190ab642d895485031d241d480a1068109a67088e0f0cee382a128c535002d086e2f280ce80bb0174478420b8372005a0fed14f0502421a0d2c1c1002d05260a88ec304a1050e2b48082821323742688c2308cd034e2a081ca819f086c1204035806a052201bc3691cb239447294017802e033c01b80d300c2193c933869b0b05034e01b853f01a500de067803702863f5c0844143802e050c06741098ece277a067c061006e033c06985f713bd034e0c38f6d002e0514329830b006e1fac1468dfa819f018401b911d17ee277c5368767047e1cd2030c017006e3db40c3814501da194c7a680d323f21a9c4ef4037819e005c03086f50212193c32884f1006e06940b5876710fe39bc2a8824d1dfe499a0d2c109002e018437a80cf0c9e00dc328861f0bae13c42c985850aa208fc43c824c806f069400b8061019e042432786f50ca2187c2eb8fd706161d9c50389ff006e160c34d8ff1011100de1d9801107a2164c49a8a09006e285a0d2c0171a360182084c0cf002e018437a81090b7246aa084c4e903e61eca067c061002e1bd40848f770c9e450c3f78d1b1eda061c0a280ed0a0a08fc069830b019e08f446d4109830e3db400b81450ca603b406991f9034a460427d8f4d00c2346c18580cf106a358c81a81090f2208143c383b107b904260e28187206a3db40a2865301da034c8fc86a724ce114c68d83b307a23b8408440cf8d4e0ecc65f80891d3e07fc00889f107aa27fc509904512fd018603080cf04721d9c11e81e38e6a2852067c0cf002e018429f86f90b7217240928774819f005c1858061058646047b68187028a08e40768653019e078c81a8747047a3acc31d81fd0ece43dc1c98a2b13f228a449e861b08020fec03a810d198633fc39580190f92459c20741fd830e3db40a2865301da034c8fc86a71d8a11520f1c017028a03b406981871eda194c0308239061632fc146882e821325fc49a8a09140e27c47b0876318d1040e49a807512fd018600b8f691eda061c0a2865300c240d408181e302123f5c3b3871d072618f4501893d05a201d469241e380c2061c7b68017028a194c7b4828d0b1501860c38f6d002e05143298f69022e01840f18fd7051a24a46f641e3822e01840c38f6d002e05143298f6903c5040e08b80171e9a040c24481438b72246209fd25904d104267eb88e6806f023c8444029a2e63b6c46d4017806e005c014855f02860ab432785eb10f207f44f489dd0dd204fc48089ef12f20b5423788210212279c116830513b507f600b82ad0c9e181c0fe8017055a193c11e8029002e0ab432784f1047e46dc0d282c10002082c1a342c1800200a400b82ad0c9e13c411f86310286061c01b8f6d107e38346748d890032136c7c98e0305820bec12986a90cd60d4c1a48dae85f700043d0854f01123b642438c1f0a290b0632784f10c424a845fb91370bb6094c24383a28543035c063836f0d960bec668420b8aa2022412641fd802207f20a1c143198214740fec5830053005c156864f047a0ab4605802903fa3db424a80171eee193c11682c1047e00dc08b810313d227ac4bc89dd13b60b1c74289e083fb0ab400b864f047a0ab460580290002005c327823f006e040c424855a820745cc46d806180c23b6a043c1430df60c1a01cc039076100a600b911d17ee0ab200bc1fd0e6e07f41568f4d0a3e061c01b80291816005c7f08087206a358c4f489eb125e27744eb83c7027a163c18c8c531022204c392878b230a40340818978810f005c0fe82ad034a061c7b680891e2a05043c880d709f623c40434017855a302c01481fd1e9a147c0c380370e9a40d46b1839713d227ac49789e313ba0a84372813d0b1a023c8cf906b002e16bc75c881110261edc3c58605201a)) (q (ReplayFast.packedGroup 6 0x13c03791330e8a011c0208157016f344469b850700be45f205ac2630c5640c203ecd1117da21fa037c0e9008d01665058ae3152e145459181a31561011e02380412485011e1188117008223f2022d22501d90106008805905e6032c0208045009e02ec8a483950cda011c609818d175227641228c10808f00448c88040808b010402c80cb025e050407682351d8a30642ba8c3b17362f6c2018044808301641778041009e03a48a187e680830164065812f05e21b4436186cd02820294076806f046a030448d8b9b18662f6c0fe84db008e3c4c0208c0480df050402c812f24d9016600887f7120e02d402780b701ea14fc1ca878d03e6005403784eb0c82191491984310c0e0164283406f816a013c07a80b7002214fc0f980bb0fee237c03783eb1c4e097476a406f91be013c3ae8907002207cc00a8f4d072a03e47ca80530f1a3b140528afb1702141c12c806b00d2033c03786731ec60fb473784e91ac61e9462f8521158201f46ac411184ca279207cc0d70fbe2df207ac0b5016e02ec02787f7028203e430f80f501ae1f140b481710be6193c39a81111a8a09641858cc504f2274c240844b1b0105c60a080d70f8a013c11e822d022e3bc412c8f1d05f104460278907002217cc3278735002a351412c8069053a0d4c4408a2d13da280c51889fd022227ca0b4c7f7028203d405a80b70f8a013c07c80bb120e00440ab8b551fae05ac11c801504b2193c39a8efd060601a47d583d3059a05c207cc0b5016e013c0a080f501ae01243e287ef21222e2c31287df17da220a07ac327016a02dc05d87f7028200440b481cf01aa03d4329883b00d601a407c83f104f2291c101823d049a186a101c64f0e6a29b45938d63049a3bfc15d41cf8fee02d405d80b702d2013c06f8507039e08f408b825904060be63f982959102277a0e7c0b5016e141c06f87f7017605a402789070be6193c00a825900d2080c3f28881039e0c2c6c041cf802244cc3bf888107a61f220b4c04f16aa193c027890702ae00547eb8507047201a40a7c2cd242502d63fb81411eda3d041a184fb100605043fb80ed002e48ac4838015197e0d0c06a8f6d002202d43e8887d22da073c363814f1b3a0d9c3de40b590061fdc00b922b0282241c00a806306863b147a08f6d002206a40b48229047208fc14a80b50e661c247ca87bb05f11cce3dd8b491f2a0be63a682f8816b00441ec80b5029a486a1ddc3070cca1bbc35243438fee005c0a080ed01aa3d047b68907100632fc91581c10386392c1148239047e018c14a83bb068631521ddc64f002e004439983d30f7621645768a6d161a26cc5a083bb1635200e67d87f781d2092a3f9c8db10e20932125c0112322092a3f7d127253a2e2a1d3c3a70681092e125814101c2231a125c28b051e05048d2919521f200443e48bed04951fae6fa8e33032a36da3f3c2f3051a304a28ac51514151f7e6a283f48fa323b40e147c992fe282450989ff19be277c1dd8a068f832b8c5588271164d19a65a28aef04e22aea2f8c0271e2116b6113866885670acc2d64243813e17c207ac04b002a05640278243110203d469b47bd860e18463088e0e8f77291c7cc83068e6700441ec80b503821ccc92647b78fe6277a3bfc53f03020a346fd8dad1d1a1dfc1a6c34d02e51ece3d28a5e858b110416247459102078a2f9c64f02b222043e041bd837a0b4c16889d48a8b135c2f940038a8a000a0b8ca5b13162a3453c8e851515011e0b880468407013c101444b809e1d14101d1331f3e080c22584c312191dfe746877f16750eee09b83ba8f271f7c6b147398e72093218fc4d9063d0fb66da8dc11b62343c1f68db88f233f8c45282008f1713c427347799706368220bc22b082e1eea0edc1db07a91c1e15587068eeb38cc6c8819b1be91d7e09d90090151050e44d8fe281cf039c070814283b70574492400383b6000a386c145197119b6336870c8187131c061415b82b621da3adc0010022248a2aac001002223ea117ccfd045d097612e8afa84cf155413344ad825612b2080c141020105760ae884a879b0f346f64189908606220f3cd8b1c02079c693474f82ea08023a6c7f71c21002e0058d90828f051c4c347398aa2270c82f47338be20c143c941138dc6044a395ce611cca397472983ed1a791c566cd8e1103ce34d2388cd39041a340a37dc17513ed189e44d8ca51da908ae35e822a842f035431382168a4314846cd427384ea09cc4a646e5826a0f1403b8f7e8d5304c436887488bc700bc02845699d261ab42b4445d88ba2d7217cce031b5e382417c8de48b43168443f41d983b20ec220bc5e3082d1a9e56883ae88a3107c228461f806239fa290c3fb208114565928521164d07fe0ff8c54835b06b418a41ff9fc207fa04fd0a9013e028c19e41ff83fe496425c91d0801738dc70a800b1c5d02d605a8fd88783145475383c50782259a21dc5610875087e10f83048c371b0430bcd251c020dd4702460d8dea234a191ce011c22100c1914605894215fa2fbd0b717020f722f8cfe117461ab22f2c6370be9175e74d875f078236aa0ffcfe124b2183479281fe86fb0df47fd8e3086fb3144693837d1a550fde1fb8e168b5f3644719819d19d90a7644d8ed48497344481a411d823a092c3ad829d059e04722c5caeb16860b544d8456986a6) (ReplayFast.packedGroup 6 0x50c02d409f800a00440ab8b8480b700440ab80050c9e016c5aa81830529016e11f928c806b055c185400b8df2246425186a10612004400080050af61a6c2bc860d01121ebc23e807b0016131401a83f51ab100d65818b2713522b8c53181131641002e008807b0b6600042c98d25148e0bc40a08561242649ac6ac80b6800b00fc14785b9123200fc1178125007e14ac29a809f0b7216dc2d884e9002200041408131086a016c31780350ac2150477b8ea10ce62d8c002800a80b7027c008800109d200fc2958131086a0a0409285350b720eb42a882bb1d422d8c81e87af00b638846fa8d911c2a17c4676405b9c4e092c009805a8577027c008800109d200fc2958131086a16dc2d881df0502049429a85b900b23b1424384e705761962140c4e9007e027c2d885b700220004295854f0262031c04942598d420902092c011000200fc295809f0b7213a409881250869092e044871a845f3b240b841258c5a14d409241318a9a217a097c96b12c610944b3412592320eaa01fcf4d0b7213a40978585013e049434592a31066199490785b117120044000822f0a1e197c70d86c50cc6096400285b7007e04c47968ea116c63cc41da41318e961da201fc58500020b2416e838506ca00fc3a5827914e504be002809f0b7216dc2d884e90022000426184c90a9e15442ea924b0c46190c3108207002e0a048a482dd12322d8c38d844d0e0d04962db84e90022000421a84cf16a614f204fc5b90496309c2db81250b9204bc36685b100220bac294813105f2106c04f86a90a9e032c17982f5066612746178ed91832456426983811771027e274918f02d6027a17cc3a51e9a027a098cc2702620ebc5b142eb8b72092c2db81250b92032c09782f305ea3ee446e8e8d069a0c02125c5b90b6e04942e48535245a3b640b8880b0cd9027e28784e90a7a005c321809f0a1e16e42db84e900220004268854f0baa1aa4125915f067d027e28784e90a7a16c40088001002e190c34b85b70992027c0e982eb1236277c4fd89f1038e3012175c4c90b62004400084e9018a1612125c66d1236277a04fc2f50496027c2b0851885cf06a418a419989ca00640cc8f06859f010475b42118c46192a03fc4391745015602a87530e3220045ce807f059e084216bc04711990ac608b86eb0a5a14cc20542678d7a3d120d9c6930d12150441240a9827602a20b8c1b302e109968e580ec837b386c722412d8fae0c9201cc12d0071041e0208157037a062c020808909e613d4278810684bb2b44133847a837b09742c18041002e0b2427884e90112097427a84c1097a12e41f183dd0dde051430c84ab1dfe090439f84991b8a3f840de826484f33e5415d42678d9632a41d842658c9e407c39a888113d9097627484f504ca0974278857b04ce00f4327801107661cd45368aed136625ac5a286dd15ed099e2dd91e284cb00440ab425d8386005a12cc6ed09d61a1c2bc85b1101a2092125d0b723f5087e25484ab0df20f72101c4f707b107f644d890e81eb03d42e041f387a23d7a0f3c54f136d034e21e80d2839f3fb483441c998e60c620dec24d1dfe358a0d1ceb11cae0fe4733418f8d7e063a0cec00d00a3010402841738a1e2c7a049c28f02e614d41d58ec50df2051481e8011000214c429581711016067426881a301da06bc1128263012619b490940938c5e024c24982e2834714d4093812d025e037c06a87d104ce3f8a0cec80b0a6a0eac48c8ec502e21be481e85b50b7200440c581a30ac2176c1798c19037a100c0ce41bd97fe32f41968bd68347202c29a83ab12323b140b881730df216d42dc903d039214c400881a30d9a1b2411e82250bd1068e26480010a82127c49281a3037a35642908ac103d6484a0decb4f0f26484a0d1d26b033a108c39384be833b062c58189a912c21f0403b871082e714d41d589191d8a16e4008819d02e205ca0cec0110a6a0eac48c85b9036605ce0b98edb106d05ce46d921282e306a40da802882df08c410f4169961625741df8b0082af03d42dc81570e6d03d604480f5051e30cc11a80cb0cda2f6c0c889de81eb03d42dc873701ea055e2dc82910f7105062d981de820f01ec67f8d27034234d207ac0e9046e03d2080c2eb05ce2aa207cc25b030503d6073828f046a08c476c829301ea079c38a87ed0e3903d603d89df19fe330c0ce8d30818304d403b81068177117c5ba89c4816f0b444d440b5837a2bfc16b89a2812f19ec33e8e4680fb38fc33c8e4080df291452e40598822145c2ef862e809f1ac423f404b8a7e1e340f984e919fa1f3c73785d2808f1afc36386a4808b09ac5d68854808305040088041008a1b0c2e4804b0a3e011c01e804f1d8a0e5429f8c1900de44f42758cf70dee3e5415880cb05e60bd4177833302de01f421083f9156609bc627404b8082050402286c30b920044023803d009e01bc8a18d8101960bcc17a82ef066605cc2138058808b0114008804b009e07cc02080b6808b01040a0824b008901f65918a971562068c571405fa142041a025c1410082011c025805f012e07c40f480150d0a141a02fc06f008e013c020814100fa141c02f80c10c9d017e023804f00de01f428380df0096010405d876d020202d469b8d451b8a017c27f40bb808e013c03e85070082050405d80c18b421a1469b40bb808e)))) (q (q (q (ReplayFast.packedGroup 6 0x442dd86370002234c280435186ea0d443d38c8a8a0f123c24584e3003e0c943c787950f361f341a88c4b0c7610a2280c49109162c6c1e88b3c89ff0fec63a432f9e020cba27dc5fd22f113de2e5918289bf143c02085b907c618cc8e181b71882444a1a7c4df149d07be248848f0ea1072e1b9834e8367492c4e58117039613ac0f781b289e7237c2a585ff243d13b609d8fa683b31ab40ec44e78df21702270c3950c3a10ca1a3c57b0af20d1a26cc06700290e7606b814507320e743f7813289af165c37c82d2899f1b8c31f83d4854f03c41534343930a04dc09a893e801300241a14039801200e2075c00901d5044e0048112830700240c140678012019a1cbc009072d06ce00481b281a700240694141801205021d3c009074d039e00480e6808b0024022404b8012012a159c0090565130600487d0843b002410e44b180121e2a255c0090c0910ee004843a895300242584109801204221c8c0090721127e00487fe85430024150449d80121b9a24cc0090e59124e004855688b3002422c40c5801203120efc00903bd11ee004886c818f0024063434780120d1a238c0090d1d11b600488b488d700244624461801221ea22fc009102d112e0048856849f002412744498012175221ec0090ba510de0048560886b0024293443180121f12210c0090a0d102e00484ce8647002424c402d801200b217cc00909250a76004846a850f002421e41fb801210c2099c0090265068600481fb0bc1037613889928103263c4a5406f981629340208afb00de020428883eb01ba00bc06a82870002237c0728191865a0a7206ec0090082000430480730e5a0be2040cfc1050e08b4327406f80de0a1c00b406f9f8208b4143864f081629340c8818b15f6188c04081a91d8a01bc06e8d891c220684700406f930a01bc191440b844a3f020d8cc2b1afe2614037c1b100dd0fde7078d25071a3802117c009045d0fb63628886879b15742eb43818012039424c4369826a04dc020895686c3041c2c2432d80120e5c00a432189da3eca179cfd5000a3c3a166ce6f17ed0886004852b000a004400086ed09260bca0cfc3890ff506561cc836882d706541b0823502d642dc1108509033d08860b5850902d642dc02083dd02d646ac35f865c82d708a40c58195046a088411c8303079a05ac25d8fd70082022406f80e50c9e1cd40988fab059a3edc29241d9a2ea0762110c18b16a9067e02083e11d521faa0cac613032a08840cf81931b7906563098cd519de0654110c235044107b60f68f5485e3002427486450c8214b42ea85ff0afd0bbe2d682e28577165c870883083d707ac3be42b1832e21120c8c1170dd62264158838710710596020807a8263002415d40cb88c21ed2038c04d0d9d002619382f100e2002411f8c3a801301c40b28c130262032c0048229182101c660c801f00e204c40658165182606545ed866d196a1cec3818bee82cb3064098823502562ee40658bdb032200840b287410f2e0c84613804102ae0cb461b42e5802203d2098c13105de30cc17282f182562ee2172cc1906ea0e0461082e5184d0bbe095813108923062098c13105de0bc21ecc04d002904c6619812b17720f6461b8005026230641c58375185e30843508674826304ac60c823917b604c433691d287b3306411c8bdb026204ac1968bb886431364190409b8d121a4c04d43d5826e1d52178c2f1028e30521dfc04102ad0eb600283ac876b100c20443ad975a14e21d1cba3060a3e2217dc46d130900e679e85bf0f3e48dc01c843085e70bec29881b305e5009e6738def1be237ec8bd80270a021e8a1b3c0411f790d962ce87ae869b13843e387bf0e8620541a6816680071384001434d8ae217ea1a1c0d7118d0cfe00287a08117045c04540b7825202da199c4d90a8d085e3b6821685f7001417d40398d9600e218cc09d22a50c2618e865a8603154c79f41498dda0522041c04101050be62ec862685eb135c2f242f3822e102a175d1350fa50b9e1e283b916310b4e2e380050b8903d607a85c685770e5c0ea42958dbe1b645a2403f807e1cda140cded1c1a066c6c4426984d21b843718ae884d32cf43748aec84a713bc173424b80222502117c46b002d07764518050831b0224692418389d24a1429b847104a505de0dd809b2519025e467848480fb09a404b807c82bb0ffc1fb4131923603a40c6412b80820222092c17b07a9044e02080010932392a07ccd63022102de093812b10dd027e0ae8240812b107c1fa408b8d9e3e2a03cc6c50d7a026c07c405b822e181c0bb405580820f8a00ec4e103ba007402a873d02cd00d60058919020e16142a78ef7000a004476c805b012a00d452f8a6d01121a6201acef7012a3b6408385850a9e05540ad8005002200d40448079049a05ac11a822910a21cd406e8617161901e61d4848480b748d402d89190016055404f86f9020e3bdc0ad801107a216cc045895515be01e40a18a91016e2b0c0e380891a2902de08385850a9e3bdc7ca903f0909022e2c2854f1dee05541d980b712be2c0458e807905a6422436e902f011619ac54a40b79db20ecc2af80b712ba25b4169843712ca022430b83a305c502de229813b011e02dc5878079015a1c8439489b505a2043205bc2d30dba01ec816405b9232002c0aa86f9020e16141c38ef702b6) (ReplayFast.packedGroup 6 0x1410d874711b60dfc04981b30f8208f4110c4031d65086e29a853123ea06bc0499181245906ce1128ef0832f0514329411384060d6423f405b800a152402d826702a2065c227811309de086a02dc00500b6152408b84eb0c0608b47d781130d8a422c286862f01ae06cc3d78029009a039400a8067072e0862089c6ed002213340fd82210cc61ebc01480e5059203fc089424f89d6102c29d420b811a13b20f7c39f0675038607080df002d07b66ca8e391c7e375c70580031bd5002e00582ec83d7002c7c141e780160ba20e5c00b0d7106f676287a483331ce446d415b808e099c0ad41638dda0bca0adc22105ad04b600287b8823706f429141158e6a29e2069c95904163ce4577895520ca0a8c3f081192001033659f8967135e2ba453486dd018f1a3408c85668087010c04bcb3f135e11d459140858af20cfa00dc0010029002e095801b010a031c04b800b17760cc41ba838d193a1a6c24340c78036034a04bc33117760dd41c58c96803702141988bbb0016031c1ba838d0716327464b823d18ba0334005869b010a08b462284f11776123c00d83d122424a042558097181a188414f8aca818f03342488b0107a601ec5dd4085891a02140638115160e02140638115025a046c1988bbb001608dc11e823f1ed20c140a38bdf03d6318a096c085018e0454069c48b1611031e00580cd0a9e04b427880d30bb63e5489b823d088a045c0638c6f2431034e00580cd0a9e034c096c4f10d2216ec2be40d3819a002c042812d0736034c646854f09e2056c34e8687022e031a0adc0cd00160214096839b01a6153c278848b0afa2a842d385bb0eb612c411b82cc825b153c27885050b09034e066800b07a2079a042c0cd0016208c096839b0732056c1e8808502c61a6c2a7927e810b2eec198838d019a12840058b0307f20cbc643843f08fa02140698cac82c7002c11f882306622eec5fe8cb1047a0fe48108c6282b7123c2458b2d019a04b41cc800b10462e2a096c00b1046056c5c5812c82b7056c10180cc82b703341628b39094612841278460825b12442478b12823708b4005411586622eec1c6838b196d02165dd8331003e07ba03fc6610375006e00585eb0d6e1244246811b022a1acc2458b15162e2c44250847d1602269c58e80770e62257c16182d51eb22b82005c327187a01fc0058be502c6002e005804100fe021400d8089025902160f6812b1785002e020807f03da002c61e815b178631f463b81990396021463541cb86ee2fc20ccc15b00fe06620adc041011230f4020807f019a07b40058bd3179e2e4c1c48405255604b43ea80210e021e6c5d981cb17923ef45da8337178e056c2528bd083332f9461e412d987a138c0f6800b17a62f3c1c4812d255501fe09581ed178607b403f8bb303da00840058bd3187a09ac5c98aab0f321d0c7868199178208c45df426b83da30f4201826b179a002c5e984dd01d22efc31d82b90f1e1e543cd8807039617e427b8bc8857330f4201880e84d700840f6800b17a630f41fe826a80ff07b403f8bcd03da0ae411c8bc0857330f41fe83e90f7e20540f6800b17a613742f6407f83da08e403f82d9179101fe0f68bc1019a1234245843900fe2d648c1927b176e0ae45de8437053e128456c42d9987a07b40058bd3178219e4246848b06e6058c5a58b511afe2d32135c3e9069a20aa0f6c1ed187a002c457826b119219dc28088d506a2100416c426b83da30f400588af09ba123c245826b11aa007c1c68403064a1e543e6834f117610a431d823511850d3e13588d50806007c26e838d1d6a0c92135c34f113a0d94456826b06a33b2445d434f869e23541fd83e90f8e1d0c7648ef311750d3e00f834e865f123458341ed987a0cbc0f68331003e13741c6842b06490b6616c8ba10fb50cc61938c1a84d712441ab41ed987a0cc40f68403064e31da0f6c32f187a0d44201832703da31ac8c1826b0fba177c84841ed8922150c1bd8b990f361ff41ab8be3047207b462c435797322e843d84351864e100c27f434f871a20aa19bc491091e0cda198c40118790cbe0058c3885b30e3c955426b8732482c1af918283df0cbc1a74163880630f2005c1631db204ac61e82d9020e002c60d84e308060d445e7837102b62f442dc81ef15560e0c5c99149176507be246848b0f1e1e543cd87d906ae145423c415b891e122c31b842918ca0c7a005cc3d02563b640b182d902b6002c0b28bc2801709ac16c810709c607bc201833106ae2edc2a88bb10b0a002c1f943318922123c3d4879b0f3a1e3c7c2833085b322cc0f788d484d7319c0f78bc682b73b6460d83ef020e0b6461e812b02c610ec225851703de2f343e583e904d61f0c33987ab1dee0d5c0ad8bb687df16ec34a858285b316cc90c426b987a100c09585cd07d21c143df8795102a2aac2a28b9309be2f420f7c4e308060d420b1c2d9115a30f40958bc91db231ac0b18c97003e041c20184fb1932326c2dc83ef0306325413592190d161a5414e80f71f29058e485838b080a1e3c3808163190607bc5d380e90a0d058e280867b18ba08e45f5840512161e643a18673003e22b408384fb193216e4287853b2242062c0b18c0c89f7123c24584fa8a2b2edc339912085b30b640664501891a122c485838b080a357216cc54f05b230f40838581186a)) (q (ReplayFast.packedGroup 6 0x45e000813882231a9413d8481021f09e40884109a4ce0f8a083c6f507c501ae568801500d61d22064cf470ee6071a035c06b0265026e53b80111285000e1fd83f91c3e362c6e6822d0006379a041c35313ea0eba02ccded0c7a383202bc6cb00b20ec2029d0ef06f1012e01881088043035c0d9841c8033125c1be80050095001e00c823f004238cc71b8637000e38d426a8019047208a47038de90cf2173c2fa881b0f2e3b240108e33000e38545c1831f0256125a010c019047e08d40208ec51c6e37d404482291c2a18ec69582cd1bd1001e00c80532292006402982351bea33b400282531b6e008471b809b032618ec12282770ede1dc40648713000e0f9a029c12b004238dc00c82291bd2173c71986371a56014c70a8b830811014e7648018804308fc00cc0571db2008402980191b2238cc26d8e35010638dc31b81071bd244e440e87430bba04ac6954107804238cc0418e370c6e38d402980191b22089470390990cf2156c0b040838656015e00c8e151b22008410680538b5e03a43ba40199b22006470a8b8307fe0fe47188e2f00a600645c18e1507f238bc0d585db07fe38c4010869b0ac608dc5c28486803300647188401010500660838e2f004200643ba8d911db20d943d784bd07ea10b40958e251c6a34ac1b685dd00ae043a083c3fb01070cac71b4019803203a46764019804238cc6c8832b1c6e18dc76c8e3504620d2c70384b5003219e417a4021804238bc04183f90351020e0108e2f1b22020c6fa81071c6e1734272863b0bf2206c7628797101e3852083cd91010637d40108e2f09d608b46f481171c2a041c710850f201e33b41d292a102a5045e27587ae81073644041818b041a06a2041c1db1b2208dc71b84e5004238bc2e680e919da00642fc8f031c6a13a431883ac803336442728019103620743cb87431556059c70a8ed9213100866c880831c62045c71a81ad1bea067c71b84010c7619dc259881b0f2e06a40108634833f020c71884eb033e0ffc0f9419f89d6364408b8e35010638c411e8e072132067c0f9c7af1c2906b608b80831b2208dc71b8ec501d233b400c8e311c6a10040f98e14822f020c7188d9109d2001408b82371c6e100407487af035a085c70a41179d8a020c7188e1507fe00142748d91041a062c18a844c8107020c08b84e91db20014020824d011238dc6fa863b17061de45938761050a1c6a126c0051db213a45c18e151b2203a40d682179e6208320f9c80f0f321d0c78681db8462381a08bc11703533b1470a4117810638dc6c8831d0806045c1848ff9092d045e3fd877721f60b2a041cd9101060cac0298e148107176c2b1800505d9014e4118e251c6a150c1849137085a45fc3c7879b06aa014c02b80831a55026e1148de8804b026c01241079fce3f34407409f824a1a8402081170d161a6c0d481db042206ec0e181791db2027c04481f304be10f49208015157a019c1268735020e0aac53c41f38d36096204fc1a9024a076c10881bb0d421a5434d81f3013d0846274815283b71a54345869b11be148a0d4c69b03b608440d48afa83b7049427a81530d421bc402081170d2a085c21e81db0aa2022413f8f7d04523eba13fc1c104be3b4c207421789ea07ce2a5821683430044044807b1a4505660f991c2824f050c80d41218ae614445b4818b035206bc0908ce71b0e37fc00c84e51e0e1d043cb8aab1d8a37ba090c4eb0ae614445b481a9024e04840d780d50982024c0c580d702b2054c322864103420bc415481ab105e361c6f783291bed09ce7028e0106e6383a107c4c30976054a0f9d0d90a7d077657083b912a9063637c81f2816b02d429240b189d202c206cc0d904e60bca0a9c53d012614da011c1650045050e049859903ba0ae207ac0f50b3200440008143053a14a4049818d0f221564321869702a5063613f814381ea14a40c68623086612740a1418d81ea024c2cc80110002077416c40f58de6166400880011fa2083c07a84c3097613242a68551070e19ac3c8812902460a5c172864f05de0afc08e818c85cb1bcc17240f58022000437980f5067d0c1616a8f0a86032b4495242f3927a256c137895085db1a6c3228641093d049602080010972130c09242e98642197216cc6f30a5e14a4117879107da15640a942d788ee0cd4834418d85ae004403d818c85af160c308420f868e083a166c5cf07690ae60498016806b00d410142a9865619320e3c0f1038e0aa214fc0930b8509ae02083dc84cf01dc276420ba292005a0d9c04100023d0401882c9002906563d28301092d02fe31180be82a7054c0eb41718b261a8a084c02b0761036e54d820b12cd024e29887af207a036c29a851f02e2024c1358109032a424485d860f15be2c3c4d28b0308aa17bc2674195836614ac0ca410981ae06cc29889190b6a1be40088001021213247d1852b04cd09ae06d85351619099e23e83f508320656386828f005105c60b88093032a003406b8011000214d429887af03660014095828f005203941968172843703941964195802206cc0008015009a39da0b9cd632459036e29880050a560044000880b0f5e079424b87a502e6036c2de80930436460c5c54173901600142da8ec5092d036e0ca81730732036c10182c509460e4210dc4c9082d06ce6828ec5101606a429a853123ea) (ReplayFast.packedGroup 6 0x29e2dd9157190a029a0a0c0b70b7600140198167180e310c053816b230e3ddc74640b7824616ec2d9814108f602da03fc07f1ee50506019800500220004314862d02820d842a8819903fe07020ccc629002200040a083610aa200cc002862d0d8a00c40ff81bb119640f41714123859e059a03fc123082216ec22481990066001403f4123882206640aa8122833300cc76c847b181200a2091c033000a10445fb8011000206f400b8fd70366463c09192a5079206620dec239036f00cc00281ba836310440088001006600ec92c859708f606b456892a509b200b20d6c5bb016d043e363810e833306ec0c9417f95862b4c1388aa282b300cc0ac41678066005a05dc273061d01ce05d807282c30ee484f415780820f7495c41538082000426c410b8ef601dc20a899c807303a40858153021603a446f80390c9d054e028802f0a7e018a085c051005e08b411f823d0c06182c303853f025605ac085819913bd018e3278192806f00dc0318d4082a3464411980188237023c13a8e68818b16e42da801100021bb4049812b023603d406280031f1a0526762802880130514004413d8526181c4808c811eea0054117412d8536238a069c13d0e4503361018166817313140bd80b881070b9c0b44033810600cc3778145077e1722019c0330b0502de22483608107010404181ac814f00c41d34083808200cc1e0407d903e00446e3406580ca01b41d84033808200140ab807d1ea61be4019407d9232059a019c28f0082001c40f816b04fa1eb4019403f860e010c0668d9f01a63afc4ce4033830200cc04140239bae34bc0f08e0a803b455c7b6846c802b01540208089002a06dc00e853e802b015400a86bf229200fc0208ec5028a46ac0bf83dd073606bc85b859b0f4a297c6b180df0261005602a9149007e01040008ec5028a02240118015014e297c3c38d6311b602dc03e8ad1076210c41d2407d87ba01f2053c5f7040242dc03ec07d000d005602a80230082022401f8ec5002a17dc10090b710a5008e71391b9088d0056020805501120c2c01c9149007e000476284970f4a05fc1ee8787009a00541ad80228073452401f80550082000476286ef0112029c0bf83dd035e42dc026814500721e941ce8787002a484c1ae85330a5a117a01cc08914be358c46d82df0071029e95c8054807f01542c186ef235600fc0208001036e0524096858309d22eb422c8c411e560f7402580a707610526274850b09e6486a02ac0410782015400341338de60f6a083c46f020d01f64298168809f024c1a98160803300440448235000a06f400c8ec5046e01f42de8133009e0f440a881490f650546044848514be3d9c3d283f71e7a06c200cc011011208d400281bd01263b1400c8a5e826734140998093101608d400281bd01ea166417481cc8267076c00280f50b32024c099865d23f2003411b82b1060d04ce0ed81c70b7a1664099815104ae07ec2ac82b5241d05460998ee10252001448e86c5057a08dc0a8811c826716640ed81c70b7a096c12a81fb0266054a0edc80b046a00140de80f50b32024c1008ed5040e0c84094812304aa41e40a981cd87ee1b020e3c235000a06f40038e290eb213f47e9809321c23f8485b8ed71e9e0e8a0dec80b11b506b60ab8006826715641284095812a04ca0d5c64f142902ee5ba80ba831f11dc7b041718b2a1b1c376818f044e05c20d4c97f08e6282a0cbcf6d030e065a0cfc477105a0b54851419382d6078a0bfc0030a7d059e1e6800680fb1aac03e81e514f5058604982ba8173131c05c411f8a2607ba05bc11f016d0496141812482bb01d409a8fb4808b01142c1415385861eea085c5d9021502e625c80b88273010416e40e78082039a093c21504c5045e8308d228227104c44f91088223455c6038028821f1aec169410994261edc49a897f140e0a5456e89f081970f142c6808f01961abc37241078546419408c870b0fc102ee22d80bb138d01ce4d2807308ba2d4207fc3e3000d03de76280f706561cd458640f9861634141f140f79d8a033e195864e80e711d42318b4a80b70f8475480068093049c014402d8126070a00ecd1b0007003c0208107001e0e54020802d0c1233dc37b8f95062a2bec000878d00e6181c127829305923b14072823f045a0c8c00a823d053200740bf87cf000603e200ec2b70ce2110c0844003847a1e340ae81ed213a06f4001801d1a59000e1fc8e1d0006380200ece3b1baa364c00e8e08805b0104149800f072a1e341648ec5000210347ba88df01ee13a427785231c4e03941918015005a09e484e804b07b900b6149802d0482302c0948205123e03e2016c129052608941598299040a03e2007c04101263b1429786f3000203a407280df00a23adc002802d009200bc007840d09c203fc02d820b05323dd4028802f15f6033c12080fd039a37142429267022103fe0748093001e13840208eb701be01240728f950a5e0004379840d00a200bc57d802d000a0b24762823901fe044c07e8489039a0abc2428d63021d044e605809300823adc074800f09c2037c02480e51f2a14bc00086f3081a0b24028802d1d8a001401782e301ff10cc3398fad05c20b7c07f861906b211040898b630e56344c37f400f8126014402080e5005a0014074852f0a521bcc320811709921264249800f0431))) (q (q (ReplayFast.packedGroup 6 0x2c4369408180f602c4008812e80f7004c06a809d01260014008826d0df2063405780b7010201ec4aa896b125a257c371813705a202442c882fd0f023d1c06481f912a605b4093407b812601b404680050022170c88e84e707663ccc2c4807b02da02b482481f8810302044a540b781263f42040ca91153e263454a8081014a1b8c168808f205902be04e8013049602bc0fe8a34815f09b40098005013a01b40468093053e0ecc88e84e71e6616240b681f90ec61c94057803d032d02c604e801304da27dc0bd862d0126001405b826901624a5400889550df62a4404680930c5a27dc0bd80b715d22674060927301a503064ce801112aa01dc56f40b7800a063490840b1813a024c00285c3014a202c1368013013a024c00290bb034e0e7c1cc88cd090e010c91880bc813b032c009826d0182479c06e8ef10412035c0e7809d0dc609a48e68b44813b032c009826d0182479c06e80d701e20b1c7788209002202747f487810ee60a940e280b10b52061c7f140b18196004404e80b7076600f457b80b0818303041d540dd93f609d456940c1819602dc009826d0c02035c060819681af25fc13a89b28183004404e83b3007a02ac390872907a20b242d38555028a087c1c0845301de0302065c0b7002609b405c83d1027e42ec93540b9862e2ba205bc011000e02944aa8919107902c675289de814b00d402080a5013a02c459e83c3161902c601a80a504ea01f2052c035008202141e0403580824aec01a80a512d500d695d80b10dc601041d980b712da24b44ae82d520d204dc23b8783103200d405c89690ad61a0434186b50c7216aa01ac0410766257c1db803512d102de06580b70766114c93040cb876626941e283b91362269c05cc0050126481205bc30702761b8c02082fd0f121cbc03d810c8163010495d809d014a09d450b897f080e41a43c4872f140e11dc03b810c814b2c345a289b3076630fc1dc8b4109ae2c6a04ec93504ea25aa045c0a5010502161d98035800a0a7a009c28d00821dec01a808b00260ecc04283d70dde11541e283b9170e119c00280931ebd02161d983c7077a2e1c233800501261bb47af4013806a105404e80410ef600d40428269018e004a042c08b016211f401a804108aa042c0428b37028a02743bd801305a2031c2d2926f212a119a058c09d011600d4020877b082a02c416182df1d06004c0bf83d7018e3ff4377926f08ce0f4425340b1813a010422a810b006a1054009808905a2352204ec035082a115423987c08117010401a8669082a0b5422a810b05ad00d6020877b051a022c548809d0cd200d457580050126166427383d7133a2bac00280930b860ecc0838a50806b01043bd809d0cd2169c5768013006a15b409590bc813b0a340458a9101422bac020877b08aa02c404e8fa501fd02c61d983c502c62baa050c00501262db204ec0a1013a0f5a050c08b152201043bd828d04da1bbc23e87c108aa042c5288ae7028a26742d38041000215bc04480cb15c2168c0fa80a101ae460402681908143011457283e51ad50276020877b0026114c4ce83c71eb61f843f187290b0e0572045c28d013a2bac04980410ef60234576899d01161bb40098035014209a41eb80b101a611a43e040b1800a0ecc7af870e81430104576877b051a02745758013006a01b40498005031a02845738455014f2b840ee907f1fca0582050c42f01172674020877b00da0a3404e8aeb012600140468aed1552185408086690dae0284574818d15c216440458ae70f8211542f7847503ba042c0f380ad15861c7c33780fd1e8e07dc0e283a9057d02864ce866900821dec04690cd08a9022e32b80f301150276020877b00da163c57686df011a004c1098454811702340e581eb0eca09242e8408584e2021400982d11325021613886e300821dec09d82fd205a1e2408c872f020a264a01ac2ad00ea0372002c035076602140028597002200043534085810a0f3401a4085806a0ecc48c406d826a04ec4ce403580da15e42bd80110002001c2dd8005006a165c1c28033010a01fe1e883aa80db00d42cb800500da0ec4050809d0022006a036c0070a9e0d8201ac007006a16ec7d1820280af02340478a9480770a041874005802200cc0028eb7002d008e183808b148d00160198023027e165c01d89f70c5a00140c281ac8077301c05340058066008c09f80050022000405c8ee91de2179c01d84d10a9e0c0201dc033002200040588ad107b2019c952402380220004011851b0076301c92c8c5503fe165c051855103be0d84952806d0035008e0198005002200040dd81c109ea302405380230aa22e2411584cd0cc1008e00280330382004400080b70986153c8c78301000a00cc0dd80b70382130c386918f0a9e15342bc80a715fa01fc4058c090062004427a80010b760e840fd805708a2120c1308023245902de05380050066070460481bb002213d4000822b095202dc2dd843709a20ce4101844b00c102de00280330376004400081c1181200c445e846b0cc1029e0198011000200140e080310682130c19f833d230e0eaa03fc123014e001403f80b7180e06c45c68f72816f06dc03fc0a7016e302401880050022000401984f51efa3b240878b8d08d601fc0aa8110816f001401982390385029e0028033016e05040538c070381) (ReplayFast.packedGroup 6 0xa1a011c0410dd2004424d82f7048e02f2008c96d0022008c01f80071a3600b201fc3b30046008450b82f7007e09bc55d91b915e6010c59f811d1d0500fe5878023076604ec17f87890e4a00fc59f8465165100fe62b8b1d015a26d2011cb0f136a008c2398b28804704ec587802105ee027417f8789136a01dc39781890219008601f80050126139c9238023223a391427e80350766008403682f7002219fc02b8b29152e25843fa83111351015e01f80050126139c9238023006a447472284fd031a0ecc010806d05ee02040088075168a25b4371805680eb00fc002809309ce491c01a911d1c8a13f40c683b3004201b417b808100221b7402b8963084625aa02bc05709da01dc50040238046001403a823902b501d601f80050126139c2d3855519c500fe0498023006a0ecc002911d1c8a008403682f70102169c2aa80751d7e114c01f86ed1e120be41d584f9054100fe036802105ee020404980350766004401f4075935e021404b806d00420bdc13480810022259c05080db00ea29a2042c06d00420bdc134801112ce031c534402d92da2c3c1e18b3e804702140468673004201b417b80810022008c4a08a6d02761d543c48189130a063c52f4023851e008c016408d90160a3c010806d05ee02040c580050022169c6fe87471b0e348c4a091eb06dd01b6036903d14a22bbc0108081000a2b7c2b8828f1bf901b61448a51002225540508a9101260014046818d133a0ab40368ae315be0224053847315ce11f4697408d81720086379809305221944049800b800a4472004c009181601540048d1b076626c4020896915d6002c5a1808f20d202343c4400b80aa26c40208969026a002468d83b324ce0514048847d02ae2c2c59a807701e60084597809b0c8e2adc068800b04862a7204dc13d00110086310812d004100264d8809b00122baa04dc09106162d046848b2481230a2c1498aeb136200260048b0a811f0b0c14c858a811b063c5854087942227fc0a584071d05016e00080df0435008e011800f010e016c0c9805b01360682043c05b010e08ec40580051ac6021c047801101220b2411d808d1016008c0d0850903a20b6c06c90cf07250246043823b0046003c0dd408f810e08f40d0808f001e000c3278091013740f404040918c9e066c6c0408f800a003c405815f21ed0236011800f000a0692043c087001e023c0d0402382560d9c002808d1ac601bc3798367001e0014722802305d502360d08d050101003e0d0808d001e1474040408d812604e202dc12b001e000c00281328007000c48c4023800a02dc0498e4502ed000e193830b000a016c00180930119000e02d83d10616004400282dd05920244001820f06c6008c3d2893a8047050c1f5871709d6008a048c05b0616023e002808da23a2fdc040405b811a024c02d408d87a20ecc18586f9000a00442d3911d0b822fdc30f8df11bde37f46fd808303160ccc3fc879716620292041c011007a02cc0b58a15141227fc5af893480f325745808adf1526134c2c888e880b7004419382dd00462d540028eef000a1d1c52f402380220b2419383d105ba0ecc18580050b4e00f403c8023041e45241b187a5028607546b18a7114a6026c53c811b13c1008e00883d105ba01e416483270616001402d83630046020a02dc0110df2000400284bb00b5020e69d816510ea2c3203cc00f0c9d016e26484b6806b00142e140098082002459d83c1006a39ea004c009006b0b445354009806a49bc020896900ee40bc8168a9d011e002458c4035968201044b48077026e0bdc01a80830eaa01e4004878914262a74392808d015200f414791811441002617b805b008225a49378009023202c2004c04112d201dc04884ed0ebe0ecc01e90b7180e460400483270066125a03cc04112d205149378b4105ee062c13a8079014602ec08c80ef0122194c6b640bb808225a4058cb2508e6159c53540ad80ee0582048d0e116160ecc133407996822bac09b82750eaa1e143b5818b0a7e05ac0b68353012201e48488b2f21ce09f455b409195d609d4020896901220104052c0891a45024603b8b0a8047004c06a826d0026016c0408023045208fc131825300820224048873514d90246136809115da0ab408b4091810209b4052926f0e6a25ac54f82c11365008e02d8081002609b40488023028a03940e1820f02b202b40e991e7075502b6020808902e5008e048805b01020104009826d0256008c0e181b90a3e083c0ac81790262358c0568a3514d629441a18a47014a0722011c041025604940c5876d07b2013426c8397015a02c45238023035e3b141088faf044a02ea058ca9f14da26cc56988f512d502b63b68215092a1b3c45b4023809a1cd411e802300b1024602d8081008209b429f80910ece178c0b54091942a24d44ff810319be27c437180a5205d016e02d826d002e016c02082c9002602440be801a8123004c1368f330d96197202dc01302ea01040f8808100b609b400981e901aa2fcc0a286cb01220e5c3a7409197e61b2c0ba80d5024e3ebc1ec82010452075c10781be80b742dc02d4081802609b404e80b10102024400280ad0126409c7e840ad95322a7a048c08100f6027400981fd15350206040807b04d20244056808d01621d5c34680af936626ac21289ae815b021404e409180f6)) (q (ReplayFast.packedGroup 6 0x26003800d0006012400a800f0012003400380210006012400a8029002e003c016918716122c342128026801300340044015800e00840068049230e03dc00a807d035235f40678080802f001c1cc8034802b3b2400680030ecd00360038017230e003400a8a6914be0bec1368d051b3d005e1188018802b297c02b83c314d1001e0068a61000e0ecc010800d068a277c0088a3d07be28d406686f90aee001c1d980110146166401082070fd1001e006800714be015c1dc8a608027007c066400f805200840168080801b003411a800a801b04ac0028d6300163e240b78ba2801700840018016801304ac0028eee80070084028802f1a0a002401a816b0766003c00680350766002c0108d0500060f4400f864904da020a007c009006a0ecc0108051005e1424682802b007a04ac002832b001e1be400183d11f4603ac16280110f4a01e2007c035076605ac6828021001b008c3768086801303a400740018012000414583270462039c006803307ed00365238237046200cc1dd4009800200cc004800d23220a3c11a823101ce1b6c0298a5e801b0a4c000400980020a4c0008d0515be051484a86f9134a09b413e828f046200645868aad1602281c1ea87811e8e028c04c8a9280030c9c0009181028a03b40cb806d001a499c0308fa51f46024485286bf002649ac00a81a3001219fc59489a9187e016200ac3f102260c62006c145000201b4006819701da0c9c00a801b003a1be4682807b0052048401080a303010076000814500da005400d8197064e460400e84af23561afc00980a9008a00da00ec001028a01b400a801b08a6065c1939181003a3f6c30c83f1002612fc5818b2715c626a402c8b2107aa04dc03b80f300bd0076135801d000205140368015003600348c08485004a047c603805b02d6197404e402586b6065c18c86ad0116016c0b5809c803b00040a2806d002a006c00691811692060c89f8f95003a121418c835b0d8e023200ec53f001a460489f814500da065c7b6801d0b46011c11c84c0803b2d24186805d00ca11c40a7401b830e46040a286f51a36029c32788df22261874021826b06320ec4242835d00ea04f200ac145000201b48c080150dea346c0538607090a006c021826a803701fc18c4015847e00041938015007e051407681c301c100560cb8f6d028a00a401284350142025a000c0e9000600042108085009900060748003025600748d58fa304d60c9c01d8031000200e4028802f002a1214220804b236e167c0ca80a500c5000601d8031003a3e8c8d5832701d2000c1358015003604ac000806701f601a47f084850f4a027c3458176807703a400e809b235500c600e8fa3064e03a40018015003604ac018802f00de01040498485028e240401d86a10d3e358c08a4031803a3e8c8d5832701d2000c13580150036037c0958145037604a400a801b059e067401c848501fa11040ec83b1011e46dc49d816b0636132a00ec12901d2037c09581450d7a1afc37e86f5015601ac250801d21220ec40a9802f1e660c9c33f801306910076018806f028a037c35f80e9015601ac16780710732128437e86ef0d7a1b5409480ef02560c9c039801d1ade269456f814706d2457417e401d82aa3bdc00e8095083501ae044803100d502ae001804d84d6013400340a99a3619fa053c01d0a1e145c32840a18df20282006c00d028a01b2052c0050ac901260028048813f00cc04f40a3800a3f42050c005016d01160028044809b013400440979f3e0992045c5a32499016e0dd801b038101360458097076e0132020c04100b501e60208078800300041ec40958002025204ec0410211026e02080f880d700040354071800201c204bc04102d1024e00086ce8123010410f408f80020972046c0010fe1022600086a6810b0004568407f8002053203ac001107101be000841e80db000472540598082258202bc04112810136020895e8093165c1e5400180820002021c00506d603d400280c31d8a024c014821d00923e3431184ac803f0014273401b847208fc8a4836702d603a400d87350355006e0748303009a007c0da864f0e6a039402080df003608a41cb80b51f6e3eaa00fc3271c0201040448d25003e03a41b38daf000201440c581b51c1a016428190af09b2185a01fc4eb1f3500b6379800517ee3ddc7e880be804700141ed4011802209f402b40119a0a0044574806f062d004613e802105ee008c318809d0dc600fc0088007000a010406a8f332062010c0b6820902761d543c487810e4a3d1c3b9802d142226bc0368075162e33cc54d814316da249c5fd82231bd901d609d8597161201dc2768119033e2cfc37684cd03f62b3c32a82c7054d00b61e8802c80db26bc0558b0880470044037802280af000c0cb402381aa008c59e404381aa008c4b3403f8c4618b4003807f005b03540668023828a000c076401184fa00b475f84530022126c0038005004600fc845862d058602bc73d83ce807f008c22986ed093600148188a4d02e207ec3318313084e2172016c01105ee0084003826d013a008e0628f188023004424d82f7004202740218ebe80230bdc02086e90022008c22b8e8315e60472011c02304da001c02086e900220c14010849b000200fc311802c807f0bdc043826f132500b63798651086614bc29485b50cce) (ReplayFast.packedGroup 2 0x402a83270042002c001812b000a1e9400481511e9a001c5814009800a000c09587a5006a0ecc0018021140e00440b580e30ad2004a003c005000604ac3d28a5f04420dfa001c009001a001c01081430006013c7c683b30021000e001800d0292))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28779 : (runProg 6 (evenMask 217) (s28779,get4 s28779 0) p28779).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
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
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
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
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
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
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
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
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h44 h74 h76 h86 h88 h90 h100 h102 h108
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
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
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28779 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3813,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1177 u88 88),(R Z5259 u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2148 44),(R (R Z6238 u24 24) u88 88),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u90 Z2995 90),(R (R Z7512 u24 24) u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R (R (R Z294 u66 66) u78 78) u86 86),(R (R Z4216 u36 36) u100 100),(R (R (R Z294 u66 66) u78 78) u86 86),(R (R (R Z294 u66 66) u78 78) u86 86)⟩,⟨Z1427,(R (R Z5400 u86 86) u106 106),Z1427,Z1427⟩,⟨(R (R Z2397 u78 78) u106 106),Z6566,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3201,Z7750,Z3201,Z3201⟩⟩,⟨⟨Z680,(R (R Z4586 u36 36) u100 100),Z680,Z680⟩,⟨Z1645,(R (R (R Z5753 u36 36) u100 100) u102 102),Z1645,Z1645⟩,⟨(R u49 Z2597 49),Z6904,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3318⟩,⟨⟨Z964,(R Z5071 u78 78),Z964,Z964⟩,⟨Z1937,Z5860,Z1937,Z1937⟩,⟨(R (R Z2802 u86 86) u102 102),Z7199,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3861,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u90 Z1318 90),(R Z5283 u102 102),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u44 Z2243 44),(R (R Z6370 u24 24) u88 88),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3050 127),(R (R Z7532 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4298 u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1464,Z5495,Z1464,Z1464⟩,⟨Z2494,Z6631,Z2494,Z2494⟩,Z3223⟩,⟨⟨(R u79 Z743 79),Z4706,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1735 u36 36),(R (R (R Z5769 u36 36) u100 100) u106 106),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2665,Z6944,Z2665,Z2665⟩,Z3393⟩,⟨⟨(R Z992 u24 24),(R (R Z5141 u78 78) u106 106),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z2010,Z5990,Z2010,Z2010⟩,⟨(R u127 Z2850 127),Z7246,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3647⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3982,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u90 Z1336 90),(R Z5348 u86 86),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2330,Z6411,Z2330,Z2330⟩,⟨Z3099,(R (R Z7563 u24 24) u88 88),Z3099,Z3099⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4474 u36 36) u100 100),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1499,Z5640,Z1499,Z1499⟩,⟨(R u113 Z2529 113),Z6715,(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R (R Z4789 u36 36) u86 86) u100 100),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1815 u100 100),(R (R Z5786 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2699 u100 100),Z6980,(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3495⟩,⟨⟨(R Z1021 u88 88),(R Z5166 u78 78),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2044,Z6059,Z2044,Z2044⟩,⟨(R Z2907 u88 88),(R (R Z7319 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4138 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1387,(R (R (R Z5374 u36 36) u86 86) u100 100),Z1387,Z1387⟩,⟨Z2357,Z6519,Z2357,Z2357⟩,⟨(R u127 Z3152 127),Z7667,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 (R u74 Z594 74) 76),Z4542,(R u76 (R u74 Z594 74) 76),(R u76 (R u74 Z594 74) 76)⟩,⟨(R u90 Z1539 90),(R (R Z5709 u36 36) u100 100),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2548 49),Z6783,(R u49 Z2548 49),(R u49 Z2548 49)⟩,(R u63 Z3270 63)⟩,⟨⟨(R Z886 u26 26),(R (R (R Z4861 u36 36) u100 100) u106 106),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R Z1919 u102 102),(R Z5812 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2755,Z7012,Z2755,Z2755⟩,Z3540⟩,⟨⟨Z1084,(R (R Z5199 u86 86) u102 102),Z1084,Z1084⟩,⟨(R Z2081 u100 100),Z6194,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u113 Z2953 113),Z7442,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3826,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1235,(R (R Z5269 u36 36) u100 100),Z1235,Z1235⟩,⟨(R u44 Z2191 44),Z6311,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u90 Z3006 90),(R (R Z7516 u24 24) u88 88),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R (R (R (R Z299 u66 66) u78 78) u86 86) u102 102),Z4246,(R (R (R (R Z299 u66 66) u78 78) u86 86) u102 102),(R (R (R (R Z299 u66 66) u78 78) u86 86) u102 102)⟩,⟨(R u90 Z1431 90),(R Z5412 u86 86),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2401,Z6586,Z2401,Z2401⟩,⟨Z3209,Z7758,Z3209,Z3209⟩⟩,⟨⟨(R Z694 u10 10),(R Z4606 u102 102),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R Z1656 u88 88),(R (R (R Z5757 u36 36) u100 100) u102 102),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2610 49),Z6914,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3327⟩,⟨⟨Z969,(R (R (R Z5081 u78 78) u86 86) u106 106),Z969,Z969⟩,⟨Z1941,Z5915,Z1941,Z1941⟩,⟨Z2806,(R (R Z7204 u24 24) u88 88),Z2806,Z2806⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3873,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u90 (R u74 Z1322 74) 90),(R Z5296 u106 106),(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨(R u44 (R Z2263 u36 36) 44),(R (R Z6375 u24 24) u88 88),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u127 Z3061 127),(R (R Z7543 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4308 u86 86),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1471,(R (R Z5598 u36 36) u100 100),Z1471,Z1471⟩,⟨(R Z2502 u108 108),Z6659,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3227⟩,⟨⟨(R u79 Z748 79),Z4726,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R (R Z1761 u66 66) u100 100) u102 102),(R (R (R Z5773 u36 36) u100 100) u106 106),(R (R (R Z1761 u66 66) u100 100) u102 102),(R (R (R Z1761 u66 66) u100 100) u102 102)⟩,⟨Z2678,(R (R Z6951 u24 24) u88 88),Z2678,Z2678⟩,Z3452⟩,⟨⟨Z1000,(R (R (R (R Z5150 u36 36) u78 78) u100 100) u106 106),Z1000,Z1000⟩,⟨Z2024,Z6006,Z2024,Z2024⟩,⟨Z2871,Z7295,Z2871,Z2871⟩,Z3663⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z4006,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1349,(R (R Z5354 u86 86) u102 102),Z1349,Z1349⟩,⟨Z2342,Z6458,Z2342,Z2342⟩,⟨(R Z3118 u108 108),Z7582,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R Z405 u88 88),Z4494,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1504,(R (R (R Z5663 u36 36) u100 100) u102 102),Z1504,Z1504⟩,⟨(R u113 Z2534 113),(R (R Z6750 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z793 79),(R Z4795 u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1874,(R (R Z5796 u102 102) u106 106),Z1874,Z1874⟩,⟨(R u49 Z2719 49),Z6988,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3506⟩,⟨⟨Z1038,(R Z5179 u78 78),Z1038,Z1038⟩,⟨(R Z2051 u36 36),Z6071,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R Z2911 u88 88),(R (R Z7399 u24 24) u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R (R Z4152 u36 36) u78 78) u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1392,(R (R (R Z5378 u36 36) u86 86) u100 100),Z1392,Z1392⟩,⟨Z2361,Z6538,Z2361,Z2361⟩,⟨(R u127 Z3163 127),Z7677,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 (R u74 Z605 74) 76),(R (R (R Z4556 u36 36) u100 100) u102 102),(R u76 (R u74 Z605 74) 76),(R u76 (R u74 Z605 74) 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5713 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2568 113),(R (R Z6795 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u90 Z905 90),(R (R Z4865 u36 36) u100 100),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1925,Z5827,Z1925,Z1925⟩,⟨Z2764,Z7020,Z2764,Z2764⟩,Z3557⟩,⟨⟨Z1094,(R Z5204 u86 86),Z1094,Z1094⟩,⟨Z2104,Z6202,Z2104,Z2104⟩,⟨Z2961,(R (R Z7494 u24 24) u88 88),Z2961,Z2961⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3831,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1259 u26 26),(R (R Z5273 u36 36) u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2229,(R (R Z6350 u24 24) u88 88),Z2229,Z2229⟩,⟨(R u63 Z3019 63),(R (R Z7521 u24 24) u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4270 u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1435 90),(R (R Z5454 u36 36) u100 100),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6603,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3214,Z7799,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z726 15),Z4634,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5761 u36 36) u100 100) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2624 113),Z6921,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3353⟩,⟨⟨Z974,(R Z5116 u78 78),Z974,Z974⟩,⟨Z1977,Z5954,Z1977,Z1977⟩,⟨(R u63 Z2826 63),(R (R Z7208 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3879,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u90 (R u74 Z1326 74) 90),Z5310,(R u90 (R u74 Z1326 74) 90),(R u90 (R u74 Z1326 74) 90)⟩,⟨Z2303,(R (R Z6388 u24 24) u88 88),Z2303,Z2303⟩,⟨Z3071,(R (R Z7548 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R Z379 u24 24),Z4426,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1482,(R (R (R Z5610 u36 36) u100 100) u106 106),Z1482,Z1482⟩,⟨(R u49 Z2510 49),Z6667,(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u79 Z754 79),Z4771,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1787 u36 36),(R (R Z5777 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2686,(R (R Z6956 u24 24) u88 88),Z2686,Z2686⟩,Z3458⟩,⟨⟨Z1010,(R (R (R Z5154 u36 36) u78 78) u100 100),Z1010,Z1010⟩,⟨Z2029,Z6026,Z2029,Z2029⟩,⟨Z2886,(R (R Z7310 u24 24) u88 88),Z2886,Z2886⟩,Z3670⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z4018,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨Z1364,(R (R (R Z5363 u36 36) u86 86) u100 100),Z1364,Z1364⟩,⟨Z2347,Z6482,Z2347,Z2347⟩,⟨(R Z3122 u108 108),Z7644,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z531 15),Z4510,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1514,(R (R Z5669 u36 36) u100 100),Z1514,Z1514⟩,⟨(R u113 Z2540 113),Z6757,(R u113 Z2540 113),(R u113 Z2540 113)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4836,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1893,(R (R Z5801 u102 102) u106 106),Z1893,Z1893⟩,⟨(R u113 Z2733 113),Z6994,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3517⟩,⟨⟨(R Z1070 u86 86),(R Z5187 u78 78),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2064,Z6091,Z2064,Z2064⟩,⟨(R u49 Z2927 49),(R (R Z7403 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3735⟩⟩,⟨⟨⟨Z247,(R Z4174 u78 78),Z247,Z247⟩,⟨Z1401,(R (R Z5382 u86 86) u102 102),Z1401,Z1401⟩,⟨Z2365,Z6544,Z2365,Z2365⟩,⟨Z3175,Z7730,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4568 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5717 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2572 113),(R (R Z6804 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,(R u127 Z3294 127)⟩,⟨⟨Z940,Z4890,Z940,Z940⟩,⟨Z1929,(R Z5841 u106 106),Z1929,Z1929⟩,⟨Z2773,Z7173,Z2773,Z2773⟩,Z3586⟩,⟨⟨Z1129,(R (R Z5212 u36 36) u100 100),Z1129,Z1129⟩,⟨(R (R Z2131 u73 73) u106 106),Z6211,(R (R Z2131 u73 73) u106 106),(R (R Z2131 u73 73) u106 106)⟩,⟨Z2979,(R (R Z7503 u24 24) u88 88),Z2979,Z2979⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3847,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u90 Z1268 90),(R (R Z5278 u102 102) u106 106),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2237 u108 108),(R (R Z6362 u24 24) u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3031 63),(R (R Z7527 u24 24) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4282 u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u76 Z1439 76),(R (R Z5467 u36 36) u100 100),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6619,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3219,Z7839,Z3219,Z3219⟩⟩,⟨⟨(R u15 Z732 15),Z4680,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5765 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2635 113),Z6934,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3375⟩,⟨⟨Z984,(R (R Z5129 u78 78) u102 102),Z984,Z984⟩,⟨Z2004,Z5970,Z2004,Z2004⟩,⟨(R u127 Z2841 127),(R (R Z7213 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3885,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u90 (R u74 Z1331 74) 90),(R Z5323 u86 86),(R u90 (R u74 Z1331 74) 90),(R u90 (R u74 Z1331 74) 90)⟩,⟨Z2326,(R (R Z6395 u24 24) u88 88),Z2326,Z2326⟩,⟨Z3086,(R (R Z7553 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨Z390,Z4454,Z390,Z390⟩,⟨Z1494,(R (R Z5615 u36 36) u100 100),Z1494,Z1494⟩,⟨(R u113 Z2525 113),Z6703,(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u15 Z762 15),Z4780,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1808,(R (R Z5782 u36 36) u100 100),Z1808,Z1808⟩,⟨Z2695,Z6972,Z2695,Z2695⟩,Z3488⟩,⟨⟨(R Z1017 u88 88),(R (R Z5159 u78 78) u102 102),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2034,(R (R Z6046 u24 24) u88 88),Z2034,Z2034⟩,⟨Z2897,(R (R Z7314 u24 24) u88 88),Z2897,Z2897⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4038,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1375,(R Z5368 u86 86),Z1375,Z1375⟩,⟨Z2352,Z6495,Z2352,Z2352⟩,⟨(R u63 Z3128 63),Z7650,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4520 u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1525 u26 26),Z5698,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u49 Z2544 49),Z6772,(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4855,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1911,(R Z5806 u102 102),Z1911,Z1911⟩,⟨(R u113 Z2744 113),Z7000,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3528⟩,⟨⟨Z1075,(R Z5195 u86 86),Z1075,Z1075⟩,⟨(R (R Z2077 u100 100) u102 102),Z6174,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u113 Z2943 113),(R (R Z7408 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3746⟩⟩,⟨⟨⟨Z263,Z4202,Z263,Z263⟩,⟨(R u90 Z1421 90),(R (R Z5388 u86 86) u102 102),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2369,Z6558,Z2369,Z2369⟩,⟨Z3195,Z7741,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4576 u36 36) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1627 u24 24),(R Z5737 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2576 113),Z6866,(R u113 Z2576 113),(R u113 Z2576 113)⟩,(R u127 Z3298 127)⟩,⟨⟨Z951,(R (R Z5057 u78 78) u86 86),Z951,Z951⟩,⟨Z1933,Z5853,Z1933,Z1933⟩,⟨Z2781,Z7185,Z2781,Z2781⟩,Z3595⟩,⟨⟨(R Z1154 u24 24),Z5245,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u44 Z2138 44),Z6223,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z2989 u26 26),(R (R Z7508 u24 24) u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3816,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1179 u88 88),Z5266,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2150 44),Z6255,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u90 Z2998 90),(R (R Z7513 u24 24) u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R (R (R Z295 u66 66) u78 78) u102 102),(R Z4226 u106 106),(R (R (R Z295 u66 66) u78 78) u102 102),(R (R (R Z295 u66 66) u78 78) u102 102)⟩,⟨(R u76 Z1428 76),(R (R Z5402 u86 86) u106 106),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R (R Z2398 u78 78) u102 102),Z6571,(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨Z3202,Z7752,Z3202,Z3202⟩⟩,⟨⟨Z691,(R (R Z4588 u36 36) u100 100),Z691,Z691⟩,⟨(R Z1653 u88 88),(R (R (R (R Z5754 u36 36) u100 100) u102 102) u106 106),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2598 49),Z6905,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3320⟩,⟨⟨Z965,(R Z5072 u78 78),Z965,Z965⟩,⟨Z1938,Z5861,Z1938,Z1938⟩,⟨(R (R Z2803 u86 86) u102 102),Z7200,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3615⟩⟩,⟨⟨⟨Z88,Z3864,Z88,Z88⟩,⟨(R u90 Z1319 90),(R Z5284 u102 102),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u44 Z2245 44),(R (R Z6371 u24 24) u88 88),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3051 127),(R (R Z7537 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4300 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1465,(R (R Z5588 u36 36) u100 100),Z1465,Z1465⟩,⟨Z2495,Z6639,Z2495,Z2495⟩,Z3224⟩,⟨⟨(R u79 Z744 79),Z4710,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1736 u36 36),(R (R (R Z5770 u36 36) u100 100) u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2669,(R (R Z6947 u24 24) u88 88),Z2669,Z2669⟩,Z3395⟩,⟨⟨(R Z995 u24 24),(R Z5146 u78 78),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2015,Z5994,Z2015,Z2015⟩,⟨(R u127 Z2852 127),Z7275,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3649⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z3986 u86 86),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1341,(R Z5350 u86 86),Z1341,Z1341⟩,⟨Z2331,Z6414,Z2331,Z2331⟩,⟨Z3106,(R (R Z7564 u24 24) u88 88),Z3106,Z3106⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4476 u36 36) u100 100),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1500,(R (R Z5653 u36 36) u100 100),Z1500,Z1500⟩,⟨(R u113 Z2530 113),(R (R Z6717 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z4790 u86 86) u102 102),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1817,(R (R Z5787 u36 36) u100 100),Z1817,Z1817⟩,⟨(R u49 Z2706 49),Z6981,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3496⟩,⟨⟨(R Z1022 u88 88),(R Z5170 u78 78),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2045,Z6063,Z2045,Z2045⟩,⟨(R Z2908 u88 88),Z7332,(R Z2908 u88 88),(R Z2908 u88 88)⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4142 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1388,(R (R (R (R Z5375 u36 36) u86 86) u100 100) u106 106),Z1388,Z1388⟩,⟨Z2358,Z6527,Z2358,Z2358⟩,⟨(R u127 Z3153 127),Z7671,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 Z599 76),Z4546,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R (R Z1550 u78 78) u86 86),(R (R (R Z5710 u36 36) u100 100) u106 106),(R (R Z1550 u78 78) u86 86),(R (R Z1550 u78 78) u86 86)⟩,⟨(R u49 Z2549 49),Z6785,(R u49 Z2549 49),(R u49 Z2549 49)⟩,(R u63 Z3271 63)⟩,⟨⟨Z887,(R (R Z4862 u36 36) u100 100),Z887,Z887⟩,⟨(R Z1920 u102 102),(R Z5814 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2756,Z7014,Z2756,Z2756⟩,Z3542⟩,⟨⟨Z1085,(R Z5200 u86 86),Z1085,Z1085⟩,⟨(R (R Z2082 u100 100) u102 102),Z6195,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u113 Z2955 113),(R (R Z7489 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3827,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1251,(R (R (R Z5270 u36 36) u100 100) u106 106),Z1251,Z1251⟩,⟨(R u44 Z2197 44),Z6314,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u90 Z3009 90),(R (R Z7518 u24 24) u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z300,Z4250,Z300,Z300⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5413 u86 86),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6594,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3211,Z7765,Z3211,Z3211⟩⟩,⟨⟨Z695,(R Z4610 u102 102),Z695,Z695⟩,⟨(R Z1657 u88 88),(R (R (R Z5758 u36 36) u100 100) u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2621 113),Z6915,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3328⟩,⟨⟨Z970,(R (R Z5086 u78 78) u86 86),Z970,Z970⟩,⟨Z1942,Z5919,Z1942,Z1942⟩,⟨(R u63 Z2808 63),(R (R Z7205 u24 24) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3874,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u90 Z1323 90),Z5301,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u44 (R (R Z2264 u12 12) u36 36) 44),(R (R Z6378 u24 24) u88 88),(R u44 (R (R Z2264 u12 12) u36 36) 44),(R u44 (R (R Z2264 u12 12) u36 36) 44)⟩,⟨(R u127 Z3062 127),(R (R Z7544 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z376 u24 24),(R Z4310 u86 86),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1478,(R Z5599 u102 102),Z1478,Z1478⟩,⟨(R Z2503 u108 108),Z6662,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3228⟩,⟨⟨(R u79 Z749 79),Z4730,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R (R Z1763 u66 66) u102 102) u106 106),(R (R Z5774 u36 36) u100 100),(R (R (R Z1763 u66 66) u102 102) u106 106),(R (R (R Z1763 u66 66) u102 102) u106 106)⟩,⟨Z2680,(R (R Z6952 u24 24) u88 88),Z2680,Z2680⟩,Z3454⟩,⟨⟨Z1004,(R (R (R Z5151 u36 36) u78 78) u100 100),Z1004,Z1004⟩,⟨Z2025,Z6014,Z2025,Z2025⟩,⟨(R Z2881 u24 24),Z7304,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3665⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z4010 u36 36) u100 100),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1355,(R (R Z5356 u86 86) u106 106),Z1355,Z1355⟩,⟨Z2343,Z6463,Z2343,Z2343⟩,⟨Z3119,Z7584,Z3119,Z3119⟩⟩,⟨⟨(R u1 Z420 1),Z4498,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1508,(R (R Z5666 u36 36) u100 100),Z1508,Z1508⟩,⟨(R u113 Z2535 113),Z6752,(R u113 Z2535 113),(R u113 Z2535 113)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z794 79),(R (R Z4803 u36 36) u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1885,(R (R Z5797 u102 102) u106 106),Z1885,Z1885⟩,⟨(R u113 Z2727 113),Z6989,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3508⟩,⟨⟨Z1048,(R Z5180 u78 78),Z1048,Z1048⟩,⟨(R Z2052 u36 36),Z6075,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2912,(R (R Z7400 u24 24) u88 88),Z2912,Z2912⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4154 u78 78) u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1393,(R (R (R Z5379 u36 36) u86 86) u100 100),Z1393,Z1393⟩,⟨Z2362,Z6539,Z2362,Z2362⟩,⟨(R u127 Z3164 127),Z7689,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 Z608 76),(R (R Z4558 u36 36) u100 100),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5714 u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2569 113),(R (R Z6796 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,(R u127 Z3291 127)⟩,⟨⟨(R (R Z913 u66 66) u86 86),(R (R Z4866 u36 36) u100 100),(R (R Z913 u66 66) u86 86),(R (R Z913 u66 66) u86 86)⟩,⟨Z1926,Z5835,Z1926,Z1926⟩,⟨Z2767,Z7025,Z2767,Z2767⟩,Z3575⟩,⟨⟨Z1095,(R Z5205 u86 86),Z1095,Z1095⟩,⟨Z2107,Z6203,Z2107,Z2107⟩,⟨Z2965,(R (R Z7497 u24 24) u88 88),Z2965,Z2965⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3832,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1260 u26 26),(R (R Z5274 u36 36) u100 100),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2230,(R (R Z6354 u24 24) u88 88),Z2230,Z2230⟩,⟨(R u63 Z3024 63),(R (R Z7523 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R Z4274 u36 36) u86 86) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R (R (R Z5464 u36 36) u100 100) u102 102),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6604,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3215,Z7801,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z728 15),Z4638,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5762 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2632 113),Z6929,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3357⟩,⟨⟨Z978,(R (R (R Z5117 u36 36) u78 78) u100 100),Z978,Z978⟩,⟨Z1978,Z5955,Z1978,Z1978⟩,⟨(R u127 Z2834 127),(R (R Z7209 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 Z1327 90),Z5311,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2304,(R (R Z6390 u24 24) u88 88),Z2304,Z2304⟩,⟨Z3073,(R (R Z7549 u24 24) u88 88),Z3073,Z3073⟩⟩,⟨⟨Z380,(R Z4434 u102 102),Z380,Z380⟩,⟨Z1490,(R (R Z5611 u36 36) u100 100),Z1490,Z1490⟩,⟨(R u49 Z2511 49),Z6691,(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u63 Z3235 63)⟩,⟨⟨(R u79 Z757 79),Z4773,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1788 u36 36),(R (R Z5779 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2688,(R (R Z6957 u24 24) u88 88),Z2688,Z2688⟩,Z3460⟩,⟨⟨Z1011,(R (R (R Z5155 u36 36) u78 78) u100 100),Z1011,Z1011⟩,⟨Z2030,Z6035,Z2030,Z2030⟩,⟨Z2888,(R (R Z7311 u24 24) u88 88),Z2888,Z2888⟩,Z3680⟩⟩,⟨⟨⟨Z194,(R Z4022 u106 106),Z194,Z194⟩,⟨Z1366,(R (R Z5364 u86 86) u102 102),Z1366,Z1366⟩,⟨Z2348,Z6486,Z2348,Z2348⟩,⟨(R Z3123 u108 108),Z7645,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4514 u36 36) u100 100),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1515,(R (R Z5670 u36 36) u100 100),Z1515,Z1515⟩,⟨Z2541,Z6761,Z2541,Z2541⟩,(R u127 Z3263 127)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4839 u36 36) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1894,(R Z5803 u102 102),Z1894,Z1894⟩,⟨(R u113 Z2738 113),Z6995,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3521⟩,⟨⟨(R Z1071 u86 86),(R Z5188 u78 78),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2065,Z6095,Z2065,Z2065⟩,⟨(R u49 Z2930 49),(R (R Z7404 u24 24) u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3739⟩⟩,⟨⟨⟨Z258,(R Z4178 u78 78),Z258,Z258⟩,⟨Z1403,(R (R (R Z5383 u86 86) u102 102) u106 106),Z1403,Z1403⟩,⟨Z2366,Z6546,Z2366,Z2366⟩,⟨Z3177,Z7731,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4570 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5719 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2573 113),(R (R Z6805 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,(R u127 Z3295 127)⟩,⟨⟨Z941,Z4891,Z941,Z941⟩,⟨Z1930,(R Z5842 u106 106),Z1930,Z1930⟩,⟨Z2777,(R (R Z7174 u24 24) u88 88),Z2777,Z2777⟩,Z3589⟩,⟨⟨Z1141,Z5220,Z1141,Z1141⟩,⟨(R (R Z2133 u73 73) u106 106),Z6218,(R (R Z2133 u73 73) u106 106),(R (R Z2133 u73 73) u106 106)⟩,⟨Z2986,(R (R Z7504 u24 24) u88 88),Z2986,Z2986⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3848,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1287 u73 73),(R Z5279 u102 102),(R Z1287 u73 73),(R Z1287 u73 73)⟩,⟨(R Z2238 u108 108),(R (R Z6363 u24 24) u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3037 63),(R (R Z7528 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4286 u86 86) u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u76 Z1440 76),(R (R Z5469 u36 36) u100 100),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2454,Z6622,Z2454,Z2454⟩,⟨Z3220,Z7842,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z734 15),Z4682,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5766 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2636 113),Z6935,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3378⟩,⟨⟨Z985,(R Z5136 u78 78),Z985,Z985⟩,⟨Z2006,(R (R Z5974 u24 24) u88 88),Z2006,Z2006⟩,⟨(R u127 Z2846 127),(R (R Z7214 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3886,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u90 Z1332 90),(R Z5341 u86 86),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2327,(R (R Z6398 u24 24) u88 88),Z2327,Z2327⟩,⟨(R u44 Z3087 44),(R (R Z7555 u24 24) u88 88),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z392,Z4458,Z392,Z392⟩,⟨Z1495,(R (R Z5616 u36 36) u100 100),Z1495,Z1495⟩,⟨(R u113 Z2526 113),Z6706,(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u15 Z766 15),Z4781,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1812 u100 100),(R (R Z5783 u36 36) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2696 u100 100),Z6974,(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3489⟩,⟨⟨(R Z1018 u88 88),(R (R Z5160 u78 78) u102 102),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2038,(R (R Z6047 u24 24) u88 88),Z2038,Z2038⟩,⟨Z2899,(R (R Z7316 u24 24) u88 88),Z2899,Z2899⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4046,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1376,(R Z5371 u86 86),Z1376,Z1376⟩,⟨Z2353,Z6498,Z2353,Z2353⟩,⟨(R u63 Z3136 63),Z7651,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4522,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1527 90),Z5700,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2545 49),Z6776,(R u49 Z2545 49),(R u49 Z2545 49)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4857,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1912,(R Z5807 u102 102),Z1912,Z1912⟩,⟨(R u113 Z2745 113),Z7001,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3531⟩,⟨⟨Z1081,(R Z5196 u86 86),Z1081,Z1081⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R Z6178 u24 24) u88 88),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u113 Z2946 113),(R (R Z7409 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3749⟩⟩,⟨⟨⟨Z267,Z4206,Z267,Z267⟩,⟨(R u90 Z1422 90),(R (R Z5389 u86 86) u102 102),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2373,Z6559,Z2373,Z2373⟩,⟨Z3196,Z7742,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4578 u36 36) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1629,Z5739,Z1629,Z1629⟩,⟨(R u113 Z2577 113),Z6901,(R u113 Z2577 113),(R u113 Z2577 113)⟩,(R u127 Z3299 127)⟩,⟨⟨Z952,(R Z5060 u78 78),Z952,Z952⟩,⟨Z1934,Z5857,Z1934,Z1934⟩,⟨Z2790,(R (R Z7188 u24 24) u88 88),Z2790,Z2790⟩,Z3596⟩,⟨⟨Z1168,(R (R Z5248 u36 36) u100 100),Z1168,Z1168⟩,⟨(R u44 Z2139 44),Z6226,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R Z2990 u26 26),(R (R Z7509 u24 24) u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3817,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1180 u88 88),Z5267,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2153,(R (R Z6294 u24 24) u88 88),Z2153,Z2153⟩,⟨Z3002,(R (R Z7514 u24 24) u88 88),Z3002,Z3002⟩⟩,⟨⟨(R (R (R Z296 u66 66) u86 86) u102 102),Z4234,(R (R (R Z296 u66 66) u86 86) u102 102),(R (R (R Z296 u66 66) u86 86) u102 102)⟩,⟨Z1429,(R Z5404 u86 86),Z1429,Z1429⟩,⟨(R (R (R Z2399 u78 78) u102 102) u106 106),Z6578,(R (R (R Z2399 u78 78) u102 102) u106 106),(R (R (R Z2399 u78 78) u102 102) u106 106)⟩,⟨Z3203,Z7755,Z3203,Z3203⟩⟩,⟨⟨(R Z692 u10 10),(R Z4590 u102 102),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R Z1654 u88 88),(R (R (R Z5755 u36 36) u100 100) u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2608 49),Z6906,(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3324⟩,⟨⟨Z966,(R (R (R (R Z5078 u36 36) u78 78) u86 86) u100 100),Z966,Z966⟩,⟨Z1939,Z5862,Z1939,Z1939⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z7202 u24 24) u88 88),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3866,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u90 (R u74 Z1320 74) 90),Z5288,(R u90 (R u74 Z1320 74) 90),(R u90 (R u74 Z1320 74) 90)⟩,⟨(R u44 Z2248 44),(R (R Z6372 u24 24) u88 88),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3056 127),(R (R Z7539 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z353,(R Z4302 u86 86),Z353,Z353⟩,⟨Z1468,(R Z5589 u102 102),Z1468,Z1468⟩,⟨Z2496,Z6647,Z2496,Z2496⟩,Z3225⟩,⟨⟨(R u79 Z745 79),Z4718,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1737,(R (R (R Z5771 u36 36) u100 100) u106 106),Z1737,Z1737⟩,⟨(R Z2670 u36 36),(R (R Z6948 u24 24) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3397⟩,⟨⟨Z998,(R (R (R (R Z5148 u36 36) u78 78) u100 100) u102 102),Z998,Z998⟩,⟨Z2016,Z5998,Z2016,Z2016⟩,⟨Z2855,(R (R Z7293 u24 24) u88 88),Z2855,Z2855⟩,Z3651⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3998,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1343,(R Z5352 u86 86),Z1343,Z1343⟩,⟨Z2338,Z6419,Z2338,Z2338⟩,⟨Z3108,(R (R Z7565 u24 24) u88 88),Z3108,Z3108⟩⟩,⟨⟨(R Z403 u88 88),(R Z4478 u102 102),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1502,(R Z5654 u102 102),Z1502,Z1502⟩,⟨(R u113 Z2531 113),Z6728,(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4791 u86 86),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1871,(R (R Z5788 u36 36) u100 100),Z1871,Z1871⟩,⟨(R u49 Z2707 49),Z6982,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3498⟩,⟨⟨Z1023,(R (R Z5173 u78 78) u106 106),Z1023,Z1023⟩,⟨Z2046,Z6064,Z2046,Z2046⟩,⟨(R Z2909 u88 88),Z7340,(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4146 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1389,(R (R (R Z5376 u36 36) u86 86) u100 100),Z1389,Z1389⟩,⟨Z2359,Z6534,Z2359,Z2359⟩,⟨(R u127 Z3154 127),Z7672,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u76 (R u74 Z602 74) 76),Z4550,(R u76 (R u74 Z602 74) 76),(R u76 (R u74 Z602 74) 76)⟩,⟨Z1553,(R (R Z5711 u36 36) u100 100),Z1553,Z1553⟩,⟨(R u49 Z2550 49),(R (R Z6793 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,(R u63 Z3272 63)⟩,⟨⟨(R Z888 u26 26),(R (R Z4863 u36 36) u100 100),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1922 u102 102),(R Z5817 u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2761,Z7015,Z2761,Z2761⟩,Z3543⟩,⟨⟨Z1086,(R (R Z5201 u86 86) u106 106),Z1086,Z1086⟩,⟨Z2084,Z6198,Z2084,Z2084⟩,⟨(R u113 Z2956 113),(R (R Z7490 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3829,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1254,(R (R Z5271 u36 36) u100 100),Z1254,Z1254⟩,⟨(R u44 Z2198 44),Z6319,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R Z3012 u106 106),(R (R Z7519 u24 24) u88 88),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4262 u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1433 90),(R Z5415 u86 86),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6595,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3212,Z7768,Z3212,Z3212⟩⟩,⟨⟨(R Z696 u10 10),(R Z4618 u102 102),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5759 u36 36) u100 100) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2622 113),Z6917,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3351⟩,⟨⟨Z972,(R (R (R Z5092 u36 36) u78 78) u100 100),Z972,Z972⟩,⟨Z1943,Z5939,Z1943,Z1943⟩,⟨(R u63 Z2814 63),(R (R Z7206 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3875,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u90 (R u74 Z1324 74) 90),Z5305,(R u90 (R u74 Z1324 74) 90),(R u90 (R u74 Z1324 74) 90)⟩,⟨Z2295,(R (R Z6379 u24 24) u88 88),Z2295,Z2295⟩,⟨(R u127 Z3063 127),(R (R Z7545 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4330 u36 36) u100 100),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1480,(R (R (R Z5608 u36 36) u100 100) u102 102),Z1480,Z1480⟩,⟨Z2504,Z6663,Z2504,Z2504⟩,Z3229⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4758 u36 36) u78 78) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1765,(R (R Z5775 u36 36) u100 100),Z1765,Z1765⟩,⟨Z2682,(R (R Z6953 u24 24) u88 88),Z2682,Z2682⟩,Z3455⟩,⟨⟨Z1005,(R (R (R Z5152 u36 36) u78 78) u100 100),Z1005,Z1005⟩,⟨Z2027,Z6022,Z2027,Z2027⟩,⟨(R Z2883 u24 24),(R (R Z7308 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3666⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R Z4012 u36 36) u100 100),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1356,(R Z5361 u86 86),Z1356,Z1356⟩,⟨Z2344,Z6467,Z2344,Z2344⟩,⟨(R Z3120 u108 108),Z7640,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u1 Z426 1),Z4502,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1509,(R (R Z5667 u36 36) u100 100),Z1509,Z1509⟩,⟨(R u113 Z2536 113),Z6755,(R u113 Z2536 113),(R u113 Z2536 113)⟩,(R u127 Z3259 127)⟩,⟨⟨Z811,Z4827,Z811,Z811⟩,⟨Z1886,(R (R Z5798 u102 102) u106 106),Z1886,Z1886⟩,⟨(R u113 Z2731 113),Z6990,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3510⟩,⟨⟨Z1064,(R Z5185 u78 78),Z1064,Z1064⟩,⟨(R Z2053 u36 36),Z6079,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u49 Z2920 49),(R (R Z7401 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4158 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1394,(R (R (R Z5380 u36 36) u86 86) u100 100),Z1394,Z1394⟩,⟨Z2363,Z6540,Z2363,Z2363⟩,⟨(R u127 Z3165 127),Z7691,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R (R Z4560 u36 36) u100 100),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5715 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2570 113),(R (R Z6799 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,(R u127 Z3292 127)⟩,⟨⟨Z917,(R (R Z4867 u36 36) u100 100),Z917,Z917⟩,⟨Z1927,(R Z5839 u106 106),Z1927,Z1927⟩,⟨Z2768,Z7026,Z2768,Z2768⟩,Z3579⟩,⟨⟨Z1096,(R Z5206 u86 86),Z1096,Z1096⟩,⟨Z2109,Z6207,Z2109,Z2109⟩,⟨Z2968,(R (R Z7501 u24 24) u88 88),Z2968,Z2968⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z3842,(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨(R u90 Z1262 90),(R (R Z5275 u36 36) u100 100),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2235,(R (R Z6358 u24 24) u88 88),Z2235,Z2235⟩,⟨(R u63 Z3025 63),(R (R Z7524 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4276 u36 36) u86 86) u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u76 Z1437 76),(R (R Z5465 u36 36) u100 100),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6607,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3217,Z7806,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z730 15),Z4646,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5763 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2633 113),(R (R Z6932 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3359⟩,⟨⟨Z979,(R Z5125 u78 78),Z979,Z979⟩,⟨Z2001,Z5962,Z2001,Z2001⟩,⟨(R u127 Z2837 127),(R (R Z7211 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u90 (R u74 Z1328 74) 90),(R (R (R Z5317 u36 36) u86 86) u100 100),(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨Z2318,(R (R Z6391 u24 24) u88 88),Z2318,Z2318⟩,⟨Z3082,(R (R Z7550 u24 24) u88 88),Z3082,Z3082⟩⟩,⟨⟨Z383,Z4438,Z383,Z383⟩,⟨Z1491,(R (R Z5613 u36 36) u100 100),Z1491,Z1491⟩,⟨(R u49 Z2515 49),Z6694,(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u15 Z760 15),(R (R Z4774 u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1789 u36 36),(R (R Z5780 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2691,(R (R Z6958 u24 24) u88 88),Z2691,Z2691⟩,Z3464⟩,⟨⟨Z1012,(R (R (R Z5156 u36 36) u78 78) u100 100),Z1012,Z1012⟩,⟨Z2032,Z6039,Z2032,Z2032⟩,⟨Z2891,(R (R Z7312 u24 24) u88 88),Z2891,Z2891⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4030,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1369,(R Z5365 u86 86),Z1369,Z1369⟩,⟨Z2350,Z6490,Z2350,Z2350⟩,⟨Z3124,Z7646,Z3124,Z3124⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4516 u36 36) u100 100),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1516,(R (R Z5671 u36 36) u100 100),Z1516,Z1516⟩,⟨(R u49 Z2542 49),(R (R Z6765 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3264⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4849 u36 36) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1896,(R Z5804 u102 102),Z1896,Z1896⟩,⟨(R u113 Z2739 113),Z6997,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3524⟩,⟨⟨(R Z1072 u86 86),(R Z5192 u78 78),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2066,Z6096,Z2066,Z2066⟩,⟨(R u49 Z2932 49),(R (R Z7405 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3742⟩⟩,⟨⟨⟨Z261,(R Z4186 u78 78),Z261,Z261⟩,⟨Z1412,(R (R Z5386 u86 86) u102 102),Z1412,Z1412⟩,⟨Z2367,Z6547,Z2367,Z2367⟩,⟨Z3185,Z7733,Z3185,Z3185⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4572 u36 36) u100 100),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5723 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2574 113),Z6818,(R u113 Z2574 113),(R u113 Z2574 113)⟩,(R u127 Z3296 127)⟩,⟨⟨Z948,Z4892,Z948,Z948⟩,⟨Z1931,(R Z5846 u106 106),Z1931,Z1931⟩,⟨Z2778,Z7176,Z2778,Z2778⟩,Z3591⟩,⟨⟨Z1142,(R (R Z5237 u36 36) u100 100),Z1142,Z1142⟩,⟨(R (R Z2134 u73 73) u106 106),Z6219,(R (R Z2134 u73 73) u106 106),(R (R Z2134 u73 73) u106 106)⟩,⟨(R Z2987 u26 26),(R (R Z7505 u24 24) u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3849,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u90 Z1315 90),(R Z5281 u102 102),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R Z2240 u108 108),(R (R Z6364 u24 24) u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3045 127),(R (R Z7529 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4290 u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1447,(R (R Z5470 u36 36) u100 100),Z1447,Z1447⟩,⟨(R u44 Z2465 44),Z6623,(R u44 Z2465 44),(R u44 Z2465 44)⟩,Z3221⟩,⟨⟨(R u15 Z741 15),Z4694,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1712,(R (R Z5767 u36 36) u100 100),Z1712,Z1712⟩,⟨Z2645,Z6938,Z2645,Z2645⟩,Z3380⟩,⟨⟨Z986,(R (R (R Z5138 u36 36) u78 78) u100 100),Z986,Z986⟩,⟨Z2007,Z5978,Z2007,Z2007⟩,⟨(R u127 Z2847 127),Z7235,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3644⟩⟩,⟨⟨⟨Z141,Z3907,Z141,Z141⟩,⟨(R u90 (R u74 Z1333 74) 90),(R (R (R Z5342 u36 36) u86 86) u100 100),(R u90 (R u74 Z1333 74) 90),(R u90 (R u74 Z1333 74) 90)⟩,⟨Z2328,(R (R Z6399 u24 24) u88 88),Z2328,Z2328⟩,⟨(R u44 Z3091 44),(R (R Z7561 u24 24) u88 88),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z394,Z4466,Z394,Z394⟩,⟨Z1496,(R Z5623 u102 102),Z1496,Z1496⟩,⟨(R u113 Z2527 113),Z6710,(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u15 Z767 15),Z4782,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1813 u100 100),(R (R Z5784 u36 36) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2697 u100 100),Z6975,(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3491⟩,⟨⟨(R Z1019 u88 88),(R (R Z5163 u78 78) u102 102),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2039,Z6051,Z2039,Z2039⟩,⟨Z2902,(R (R Z7317 u24 24) u88 88),Z2902,Z2902⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4122 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1381,(R Z5372 u86 86),Z1381,Z1381⟩,⟨Z2355,Z6503,Z2355,Z2355⟩,⟨(R u63 Z3140 63),Z7660,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4534,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1530,Z5702,Z1530,Z1530⟩,⟨(R u49 Z2546 49),(R (R Z6779 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4859 u36 36) u100 100) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1913,(R Z5810 u102 102),Z1913,Z1913⟩,⟨Z2750,Z7009,Z2750,Z2750⟩,Z3536⟩,⟨⟨Z1082,(R Z5197 u86 86),Z1082,Z1082⟩,⟨(R (R Z2079 u100 100) u102 102),Z6186,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u113 Z2947 113),(R (R Z7410 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3756⟩⟩,⟨⟨⟨Z270,Z4210,Z270,Z270⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5393 u86 86),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2377,Z6563,Z2377,Z2377⟩,⟨Z3197,Z7744,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4580 u36 36) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1630 u24 24),Z5740,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2593,Z6902,Z2593,Z2593⟩,(R u127 Z3300 127)⟩,⟨⟨Z960,(R Z5062 u78 78),Z960,Z960⟩,⟨Z1935,Z5858,Z1935,Z1935⟩,⟨(R Z2800 u102 102),Z7191,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3602⟩,⟨⟨Z1174,Z5256,Z1174,Z1174⟩,⟨Z2144,Z6227,Z2144,Z2144⟩,⟨(R Z2991 u26 26),(R (R Z7510 u24 24) u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3823,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1181,(R (R (R Z5268 u36 36) u100 100) u102 102),Z1181,Z1181⟩,⟨Z2189,Z6310,Z2189,Z2189⟩,⟨(R u90 Z3004 90),(R (R Z7515 u24 24) u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R (R (R (R Z298 u66 66) u78 78) u86 86) u102 102),Z4238,(R (R (R (R Z298 u66 66) u78 78) u86 86) u102 102),(R (R (R (R Z298 u66 66) u78 78) u86 86) u102 102)⟩,⟨(R u76 Z1430 76),(R Z5408 u86 86),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R (R Z2400 u78 78) u102 102) u106 106),Z6579,(R (R (R Z2400 u78 78) u102 102) u106 106),(R (R (R Z2400 u78 78) u102 102) u106 106)⟩,⟨Z3208,Z7757,Z3208,Z3208⟩⟩,⟨⟨(R Z693 u10 10),(R Z4602 u102 102),(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1655,(R (R (R Z5756 u36 36) u100 100) u102 102),Z1655,Z1655⟩,⟨(R u49 Z2609 49),Z6910,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3326⟩,⟨⟨Z967,(R (R (R Z5079 u78 78) u86 86) u102 102),Z967,Z967⟩,⟨Z1940,Z5869,Z1940,Z1940⟩,⟨(R (R Z2805 u86 86) u102 102),(R (R Z7203 u24 24) u88 88),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3868,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u90 Z1321 90),Z5289,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u44 Z2254 44),(R (R Z6374 u24 24) u88 88),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3057 127),(R (R Z7542 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z366,(R Z4306 u86 86),Z366,Z366⟩,⟨Z1470,Z5593,Z1470,Z1470⟩,⟨(R Z2501 u108 108),Z6648,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3226⟩,⟨⟨(R u79 Z747 79),Z4722,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R (R Z1760 u66 66) u100 100) u102 102) u106 106),(R (R (R Z5772 u36 36) u100 100) u106 106),(R (R (R (R Z1760 u66 66) u100 100) u102 102) u106 106),(R (R (R (R Z1760 u66 66) u100 100) u102 102) u106 106)⟩,⟨(R Z2671 u36 36),(R (R Z6949 u24 24) u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3399⟩,⟨⟨Z999,(R (R (R Z5149 u36 36) u78 78) u100 100),Z999,Z999⟩,⟨Z2022,Z5999,Z2022,Z2022⟩,⟨Z2859,Z7294,Z2859,Z2859⟩,Z3661⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z4002,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1344,(R (R (R Z5353 u36 36) u86 86) u100 100),Z1344,Z1344⟩,⟨Z2339,Z6438,Z2339,Z2339⟩,⟨Z3115,(R (R Z7566 u24 24) u88 88),Z3115,Z3115⟩⟩,⟨⟨(R Z404 u88 88),Z4482,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1503,Z5661,Z1503,Z1503⟩,⟨(R u113 Z2533 113),Z6748,(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z792 79),(R (R Z4792 u86 86) u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1873,(R Z5793 u102 102),Z1873,Z1873⟩,⟨(R u49 Z2718 49),Z6984,(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3505⟩,⟨⟨Z1025,(R (R Z5177 u78 78) u106 106),Z1025,Z1025⟩,⟨Z2050,Z6067,Z2050,Z2050⟩,⟨(R Z2910 u88 88),Z7380,(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R Z4150 u36 36) u78 78) u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1390,(R (R (R Z5377 u36 36) u86 86) u100 100),Z1390,Z1390⟩,⟨Z2360,Z6535,Z2360,Z2360⟩,⟨(R u127 Z3162 127),Z7674,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u76 (R u74 Z603 74) 76),(R (R (R Z4554 u36 36) u100 100) u102 102),(R u76 (R u74 Z603 74) 76),(R u76 (R u74 Z603 74) 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5712 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2551 49),(R (R Z6794 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,(R u63 Z3273 63)⟩,⟨⟨(R Z889 u26 26),(R (R Z4864 u36 36) u100 100),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1923,Z5826,Z1923,Z1923⟩,⟨Z2763,Z7018,Z2763,Z2763⟩,Z3553⟩,⟨⟨Z1093,(R Z5203 u86 86),Z1093,Z1093⟩,⟨Z2099,Z6199,Z2099,Z2099⟩,⟨(R u113 Z2958 113),(R (R Z7491 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1257 u26 26),(R (R Z5272 u36 36) u100 100),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2215,Z6323,Z2215,Z2215⟩,⟨Z3018,(R (R Z7520 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z309 15),(R Z4266 u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 (R u76 Z1434 76) 90),(R Z5417 u86 86),(R u90 (R u76 Z1434 76) 90),(R u90 (R u76 Z1434 76) 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6598,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3213,Z7774,Z3213,Z3213⟩⟩,⟨⟨(R Z697 u10 10),Z4630,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5760 u36 36) u100 100) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2623 113),(R (R Z6918 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3352⟩,⟨⟨Z973,(R (R Z5093 u78 78) u102 102),Z973,Z973⟩,⟨Z1944,Z5947,Z1944,Z1944⟩,⟨(R u63 Z2815 63),(R (R Z7207 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3878,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u90 Z1325 90),Z5307,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2301,(R (R Z6386 u24 24) u88 88),Z2301,Z2301⟩,⟨Z3068,(R (R Z7546 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨(R Z378 u24 24),Z4422,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1481,(R (R Z5609 u36 36) u100 100),Z1481,Z1481⟩,⟨(R Z2505 u108 108),Z6666,(R Z2505 u108 108),(R Z2505 u108 108)⟩,(R u63 Z3232 63)⟩,⟨⟨(R u79 Z752 79),(R Z4768 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1786 u36 36),(R (R Z5776 u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2684,(R (R Z6955 u24 24) u88 88),Z2684,Z2684⟩,Z3456⟩,⟨⟨Z1006,(R (R (R Z5153 u36 36) u78 78) u100 100),Z1006,Z1006⟩,⟨Z2028,Z6023,Z2028,Z2028⟩,⟨(R Z2884 u24 24),(R (R Z7309 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3668⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4014 u102 102),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1361,(R Z5362 u86 86),Z1361,Z1361⟩,⟨Z2345,Z6470,Z2345,Z2345⟩,⟨(R Z3121 u108 108),Z7642,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z512,Z4506,Z512,Z512⟩,⟨Z1510,(R (R Z5668 u36 36) u100 100),Z1510,Z1510⟩,⟨(R u113 Z2538 113),Z6756,(R u113 Z2538 113),(R u113 Z2538 113)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4828 u36 36) u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1892,(R (R Z5800 u102 102) u106 106),Z1892,Z1892⟩,⟨(R u113 Z2732 113),Z6993,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3512⟩,⟨⟨Z1065,(R Z5186 u78 78),Z1065,Z1065⟩,⟨(R Z2056 u36 36),Z6087,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u49 Z2921 49),(R (R Z7402 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3733⟩⟩,⟨⟨⟨Z244,(R Z4170 u78 78),Z244,Z244⟩,⟨Z1399,(R (R (R Z5381 u36 36) u86 86) u100 100),Z1399,Z1399⟩,⟨Z2364,Z6543,Z2364,Z2364⟩,⟨(R u127 Z3166 127),Z7706,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z618,(R (R (R Z4564 u36 36) u100 100) u106 106),Z618,Z618⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5716 u36 36) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2571 113),(R (R Z6803 u24 24) u88 88),(R u113 Z2571 113),(R u113 Z2571 113)⟩,(R u127 Z3293 127)⟩,⟨⟨Z922,(R Z4883 u106 106),Z922,Z922⟩,⟨Z1928,(R Z5840 u106 106),Z1928,Z1928⟩,⟨Z2769,Z7032,Z2769,Z2769⟩,Z3581⟩,⟨⟨(R Z1100 u24 24),(R Z5207 u86 86),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2121,Z6210,Z2121,Z2121⟩,⟨Z2977,(R (R Z7502 u24 24) u88 88),Z2977,Z2977⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3843,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u90 Z1265 90),(R (R Z5276 u36 36) u100 100),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2236 u108 108),(R (R Z6359 u24 24) u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3030 63),(R (R Z7525 u24 24) u88 88),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4278 u86 86) u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1438,(R (R (R Z5466 u36 36) u100 100) u106 106),Z1438,Z1438⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6615,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3218,Z7807,Z3218,Z3218⟩⟩,⟨⟨(R u15 Z731 15),Z4678,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5764 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2634 113),Z6933,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3372⟩,⟨⟨Z980,(R (R (R Z5128 u36 36) u78 78) u100 100),Z980,Z980⟩,⟨Z2002,Z5963,Z2002,Z2002⟩,⟨(R u127 Z2840 127),(R (R Z7212 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3882,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 (R u74 Z1330 74) 90),(R (R Z5320 u86 86) u106 106),(R u90 (R u74 Z1330 74) 90),(R u90 (R u74 Z1330 74) 90)⟩,⟨Z2319,(R (R Z6394 u24 24) u88 88),Z2319,Z2319⟩,⟨(R u44 Z3085 44),(R (R Z7551 u24 24) u88 88),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z386,Z4446,Z386,Z386⟩,⟨Z1493,(R (R Z5614 u36 36) u100 100),Z1493,Z1493⟩,⟨(R u49 Z2524 49),Z6695,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u63 Z3239 63)⟩,⟨⟨(R u15 Z761 15),Z4776,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1791,(R (R Z5781 u36 36) u100 100),Z1791,Z1791⟩,⟨(R Z2694 u100 100),Z6960,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3465⟩,⟨⟨Z1016,(R (R (R Z5158 u78 78) u102 102) u106 106),Z1016,Z1016⟩,⟨Z2033,Z6043,Z2033,Z2033⟩,⟨Z2896,(R (R Z7313 u24 24) u88 88),Z2896,Z2896⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4034,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1371,(R (R Z5366 u86 86) u106 106),Z1371,Z1371⟩,⟨Z2351,Z6494,Z2351,Z2351⟩,⟨(R u63 Z3127 63),Z7648,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4518 u102 102),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1520,Z5694,Z1520,Z1520⟩,⟨(R u49 Z2543 49),Z6767,(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4850 u102 102),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1897,(R Z5805 u102 102),Z1897,Z1897⟩,⟨(R u113 Z2743 113),Z6999,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3527⟩,⟨⟨(R Z1074 u86 86),(R Z5193 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2076,Z6098,Z2076,Z2076⟩,⟨(R u113 Z2940 113),(R (R Z7407 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3745⟩⟩,⟨⟨⟨Z262,(R Z4190 u86 86),Z262,Z262⟩,⟨(R (R Z1418 u12 12) u26 26),(R (R Z5387 u86 86) u102 102),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨Z2368,Z6555,Z2368,Z2368⟩,⟨Z3194,Z7739,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4574 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1606,Z5726,Z1606,Z1606⟩,⟨(R u113 Z2575 113),Z6826,(R u113 Z2575 113),(R u113 Z2575 113)⟩,(R u127 Z3297 127)⟩,⟨⟨Z949,Z4893,Z949,Z949⟩,⟨Z1932,(R Z5852 u106 106),Z1932,Z1932⟩,⟨Z2779,Z7181,Z2779,Z2779⟩,Z3594⟩,⟨⟨(R Z1153 u24 24),(R Z5238 u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u44 Z2137 44),Z6222,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R Z2988 u26 26),(R (R Z7506 u24 24) u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3854,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u90 (R u74 Z1317 74) 90),(R Z5282 u102 102),(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨Z2241,(R (R Z6366 u24 24) u88 88),Z2241,Z2241⟩,⟨(R u127 Z3049 127),(R (R Z7530 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4294 u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1452,(R (R Z5471 u36 36) u100 100),Z1452,Z1452⟩,⟨Z2478,Z6624,Z2478,Z2478⟩,Z3222⟩,⟨⟨(R u79 Z742 79),Z4698,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1733 u36 36),(R (R (R Z5768 u36 36) u100 100) u106 106),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2647,Z6939,Z2647,Z2647⟩,Z3392⟩,⟨⟨Z990,(R (R Z5139 u78 78) u102 102),Z990,Z990⟩,⟨Z2009,Z5982,Z2009,Z2009⟩,⟨(R u127 Z2849 127),Z7245,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3645⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z3978 u78 78),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u90 (R u74 Z1334 74) 90),(R (R Z5345 u86 86) u106 106),(R u90 (R u74 Z1334 74) 90),(R u90 (R u74 Z1334 74) 90)⟩,⟨Z2329,Z6410,Z2329,Z2329⟩,⟨Z3093,(R (R Z7562 u24 24) u88 88),Z3093,Z3093⟩⟩,⟨⟨Z397,Z4470,Z397,Z397⟩,⟨Z1497,Z5626,Z1497,Z1497⟩,⟨(R u113 Z2528 113),Z6714,(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z768 15),(R Z4788 u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1814 u100 100),(R (R Z5785 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2698 u100 100),Z6979,(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3493⟩,⟨⟨Z1020,(R (R Z5164 u78 78) u102 102),Z1020,Z1020⟩,⟨Z2040,Z6055,Z2040,Z2040⟩,⟨Z2906,(R (R Z7318 u24 24) u88 88),Z2906,Z2906⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4126 u78 78) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1382,(R (R (R (R Z5373 u36 36) u86 86) u100 100) u102 102),Z1382,Z1382⟩,⟨Z2356,Z6511,Z2356,Z2356⟩,⟨(R u127 Z3151 127),Z7665,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u76 (R u74 Z593 74) 76),Z4538,(R u76 (R u74 Z593 74) 76),(R u76 (R u74 Z593 74) 76)⟩,⟨(R u90 Z1533 90),(R (R (R Z5708 u36 36) u100 100) u102 102),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2547 49),Z6781,(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R u63 Z3269 63)⟩,⟨⟨Z864,(R (R Z4860 u36 36) u100 100),Z864,Z864⟩,⟨(R Z1918 u102 102),(R Z5811 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2753,Z7010,Z2753,Z2753⟩,Z3538⟩,⟨⟨Z1083,(R (R (R Z5198 u36 36) u86 86) u100 100),Z1083,Z1083⟩,⟨(R Z2080 u102 102),Z6191,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u113 Z2952 113),Z7411,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3758⟩⟩,⟨⟨⟨Z272,(R (R Z4214 u36 36) u100 100),Z272,Z272⟩,⟨(R u90 Z1424 90),(R (R Z5399 u86 86) u106 106),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R (R Z2396 u78 78) u102 102) u106 106),Z6564,(R (R (R Z2396 u78 78) u102 102) u106 106),(R (R (R Z2396 u78 78) u102 102) u106 106)⟩,⟨Z3200,Z7746,Z3200,Z3200⟩⟩,⟨⟨(R (R Z669 u73 73) u78 78),(R (R Z4584 u36 36) u100 100),(R (R Z669 u73 73) u78 78),(R (R Z669 u73 73) u78 78)⟩,⟨(R Z1631 u24 24),Z5752,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2594,(R (R Z6903 u24 24) u88 88),Z2594,Z2594⟩,Z3317⟩,⟨⟨Z962,(R (R (R Z5063 u36 36) u78 78) u100 100),Z962,Z962⟩,⟨Z1936,Z5859,Z1936,Z1936⟩,⟨(R Z2801 u86 86),Z7195,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3613⟩,⟨⟨(R Z1176 u88 88),(R (R Z5258 u36 36) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 Z2147 44),Z6230,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2992,(R (R Z7511 u24 24) u88 88),Z2992,Z2992⟩,Z3811⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28779 ok28779)
