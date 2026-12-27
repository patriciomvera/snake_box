import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s13414 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 990910678431400024) (lf 57349) (lf 57349)) (lf 129207314784459) (lf 2105591) (lf 117653516222536)) (node (lf 44531361882121) (lf 48934106603593) (lf 3195211) (lf 13154115664)) (node (lf 1482805) (lf 15638257863) (lf 12214255632) (lf 846753701128798220)) (node (lf 68723570860061) (lf 16712130803) (lf 1116992771199516716) (lf 909834888814346290))) (node (node (lf 1409392645) (lf 121509793849541) (lf 3326211) (lf 13825114190)) (node (lf 14564139157) (lf 68725718605909) (lf 3277145) (lf 1044950569250971730)) (node (lf 16443187381) (lf 7449976939) (lf 360476) (lf 882803393432010772)) (node (lf 16912982196) (lf 113643749955258445950812216) (lf 14362001452) (lf 107764488208440))) (node (node (lf 13355786375) (lf 44535388905489) (lf 3277077) (lf 107761267105800)) (node (lf 1867956) (lf 876645) (lf 3260781) (lf 7748434226463977652232)) (node (lf 31339772813353) (lf 7852679251) (lf 13690830876) (lf 6936804525309719674918)) (node (lf 1026932878448541828) (lf 16980599003) (lf 100060390490166) (lf 1098986073835339836))) (node (node (lf 1155085) (lf 51132995624981) (lf 3326259) (lf 945837291984273428)) (node (lf 128655344099466) (lf 7852597349) (lf 3219847) (lf 8560262102494514708488)) (node (lf 103916399648939) (lf 68727597867061) (lf 112155286831144) (lf 828755797172748330)) (node (lf 44535120453641) (lf 139105067049149) (lf 1135009369000837178) (lf 972888583340490826)))) (node (node (node (node (lf 155655) (lf 1044956072983199836) (lf 155655) (lf 155655)) (lf 8634058123378647646346) (lf 8658067521) (lf 138546787287112)) (node (lf 5570453523) (lf 12691900403601495457864) (lf 3211601) (lf 127556503011423)) (node (lf 64325255864341) (lf 15503777959) (lf 136347495497744) (lf 107761535418380)) (node (lf 35738221912093) (lf 16577880279) (lf 1135009369000722476) (lf 107764085784626))) (node (node (lf 10000375941) (lf 120960038027460) (lf 3227913) (lf 138552290541646)) (node (lf 14564139145) (lf 68725718556701) (lf 3162467) (lf 118754504335448)) (node (lf 9002857885867424759956) (lf 16846250187) (lf 1135006070465789980) (lf 846758099175309332)) (node (lf 11806492703664705601592) (lf 141303956283609) (lf 1135043453861691436) (lf 990893079265935416))) (node (node (lf 79791760605864921497911300) (lf 1513254010118275088) (lf 3162407) (lf 74774039224328)) (node (lf 30239321546759) (lf 942187) (lf 3482023) (lf 7969822176946659196936)) (node (lf 35737953542185) (lf 16846332147) (lf 16912449564) (lf 7969840207837843128358)) (node (lf 98531217821735768226848834) (lf 16846250203) (lf 12214403126) (lf 9002983988851651575868))) (node (node (lf 42334217805837) (lf 64327403610133) (lf 3277117) (lf 81371108990996)) (node (lf 59927477723149) (lf 1908965) (lf 3441023) (lf 666609716033650700)) (node (lf 137451571470506) (lf 112434528969722038816768052) (lf 136347495497768) (lf 909834888277475370)) (node (lf 57730333810761) (lf 139104664395965) (lf 136347495497792) (lf 1098989372907094090)))) (node (node (node (node (lf 1138821) (lf 1099005865581510760) (lf 1138821) (lf 1138821)) (lf 44535388921869) (lf 2105593) (lf 16912449608)) (node (lf 46732801187861) (lf 1794139) (lf 3342673) (lf 972886377539240006)) (node (lf 12685058227) (lf 66527500754985) (lf 14362001424) (lf 1044942875085570060)) (node (lf 68723570810925) (lf 2039929) (lf 138546787123244) (lf 7453331383668640809016))) (node (node (lf 13221666949) (lf 1695823) (lf 3195149) (lf 16643981396)) (node (lf 51131384569877) (lf 139103053766861) (lf 3178857) (lf 7969624018563054534664)) (node (lf 101717107957927) (lf 13429788191944845590572) (lf 4832362524) (lf 945863683820109844)) (node (lf 581699) (lf 136904835801273) (lf 12080119860) (lf 891820490975920188))) (node (node (lf 9195012228) (lf 133605361377491) (lf 3195179) (lf 891789698409218060)) (node (lf 126456052375686) (lf 1925349) (lf 3277173) (lf 107761266982920)) (node (lf 12416639157) (lf 16577880243) (lf 360488) (lf 1044942876830400550)) (node (lf 127008023109831) (lf 2072701) (lf 1116992771199762486) (lf 909835989533933638))) (node (node (lf 81000834017453136196747268) (lf 135804250415315) (lf 3522881) (lf 846774592856358962)) (node (lf 92487031301390908245950482) (lf 1892455) (lf 138546787147820) (lf 882798994848563212)) (node (lf 35738222026797) (lf 139104933028021) (lf 16643981352) (lf 990899681570291754)) (node (lf 58829174300683) (lf 1139548161054572732) (lf 136347495596096) (lf 127556503011408)))) (node (node (node (lf 1204363) (lf 59929625501773) (lf 3219847) (lf 8043744298613848326220)) (node (lf 98966046916740) (lf 137453719216338) (lf 3277139) (lf 972888576562495562)) (node (lf 16443154611) (lf 16712016103) (lf 4295295004) (lf 8560262104693537964044)) (node (lf 95509714830349899516968988) (lf 66528306077753) (lf 138546787188780) (lf 8560136028093227171896))) (node (node (lf 2617319431) (lf 1695942) (lf 3326221) (lf 136354072559706)) (node (lf 319523) (lf 16913244364) (lf 3309929) (lf 7969741112153366380552)) (node (lf 135252279746738) (lf 13429788191944442740780) (lf 112155286896668) (lf 107762072518676)) (node (lf 1630403) (lf 9445854497302006923448) (lf 113261777895476) (lf 972885284268736572))) (node (node (lf 5033517067) (lf 1089990970752647314) (lf 3195187) (lf 76973062479884)) (node (lf 57728185999369) (lf 1990887) (lf 3424633) (lf 1044942874817134600)) (node (lf 136351858475188) (lf 9224480056519836713138) (lf 100060390408232) (lf 882803394908405802)) (node (lf 1035945575395639430) (lf 68726792364093) (lf 102259413745722) (lf 990900782826750022))) (node (node (lf 112159649513604) (lf 135254427492562) (lf 3227975) (lf 891816086688284732)) (node (lf 133603213631667) (lf 7047274535) (lf 327696) (lf 882806691430072332)) (node (lf 33539064504349) (lf 1117027414004498612) (lf 98960878764076) (lf 8560262121186212380714)) (node (lf 99740291233317385788735498) (lf 1007711) (lf 16912449600) (lf 990907379896516690))))) (node (node (node (node (node (lf 155653) (lf 1044953873959944280) (lf 155653) (lf 155653)) (lf 129207314800843) (lf 2056439) (lf 119852807913544)) (node (lf 1204243) (lf 66526426882133) (lf 3244363) (lf 115461875032146)) (node (lf 33538661834773) (lf 15638257831) (lf 524304) (lf 9002857861673805905932)) (node (lf 35738221977645) (lf 16712130791) (lf 102258876825644) (lf 107764085555250))) (node (node (lf 9463472261) (lf 112713566560397) (lf 3350935) (lf 117661569302606)) (node (lf 1515657) (lf 68725718605901) (lf 3244381) (lf 115455969452114)) (node (lf 12685058197) (lf 7315742795) (lf 98960341893148) (lf 801722102901522452)) (node (lf 532543) (lf 113643749955258445145505848) (lf 14630469676) (lf 972885284000301112))) (node (node (lf 13356032135) (lf 1513254010252525640) (lf 3293461) (lf 891787499385962504)) (node (lf 1867908) (lf 827459) (lf 3309933) (lf 9002812823478508863496)) (node (lf 35737953558569) (lf 7852679219) (lf 138546787287068) (lf 882806693174902822)) (node (lf 125357547602052) (lf 16980598971) (lf 918834384642506806) (lf 990895278289190972))) (node (node (lf 24740957921293) (lf 64327135158293) (lf 3424567) (lf 972858889748545556)) (node (lf 33538124898317) (lf 7852630117) (lf 3391869) (lf 972852293551194120)) (node (lf 138001394393259) (lf 66528305913909) (lf 524328) (lf 882808892466626602)) (node (lf 57730333745223) (lf 141304224719069) (lf 117660227125306) (lf 990902981850005578)))) (node (node (node (node (lf 155659) (lf 120959433277532) (lf 155659) (lf 155659)) (lf 8634058124478159274122) (lf 8658034753) (lf 14362001480)) (node (lf 12013707411) (lf 1549304248486510664) (lf 3244369) (lf 13154222175)) (node (lf 64325524299797) (lf 1108013067185733798) (lf 13690830864) (lf 945863683283238924)) (node (lf 68723839311917) (lf 16577880247) (lf 4832362540) (lf 1098986073164251186))) (node (node (lf 1155205) (lf 112713499443340) (lf 3293449) (lf 981902372551442516)) (node (lf 118759605043336) (lf 68725718491165) (lf 3195235) (lf 1044956066809110620)) (node (lf 1499191) (lf 16846250155) (lf 102259413696540) (lf 891820488291565588)) (node (lf 11806492703664705601592) (lf 136905641238745) (lf 837768491032854580) (lf 101162318168120))) (node (node (lf 9740205152082650513412) (lf 102158438020456222141603906) (lf 3211559) (lf 666609717040283660)) (node (lf 10847144904496058220550) (lf 876611) (lf 3178869) (lf 882808890184925192)) (node (lf 66524816023605) (lf 16443662547) (lf 98959536521256) (lf 9002857875967457067046)) (node (lf 98531217785703672605851654) (lf 16846250171) (lf 1116992771199664182) (lf 9003002003250161090620))) (node (node (lf 80999653353768227677749252) (lf 64327672045589) (lf 3350935) (lf 107763280371750)) (node (lf 1400999) (lf 16443547845) (lf 3473791) (lf 6936723446222775697420)) (node (lf 137451504287914) (lf 112434676543674628493180980) (lf 1117004865827602472) (lf 107763548684330)) (node (lf 48933703852041) (lf 1153060609606975708) (lf 138546787188800) (lf 115461874925648)))) (node (node (node (node (lf 1204357) (lf 134153572876396) (lf 1204357) (lf 1204357)) (lf 59929625469003) (lf 3162371) (lf 1135043453861691464)) (node (lf 10182836931262867980292) (lf 121510733439179) (lf 3162451) (lf 990900776048754758)) (node (lf 103915996995733) (lf 66527500509225) (lf 14630469648) (lf 107761535647756)) (node (lf 68723570810909) (lf 66528440393817) (lf 112155286896684) (lf 846777890384609336))) (node (node (lf 1613957) (lf 44535523139655) (lf 3244301) (lf 119861129461846)) (node (lf 51131384569869) (lf 14832845004) (lf 3211625) (lf 6567707497755597504520)) (node (lf 135801968418983) (lf 13429720636300764741676) (lf 112155286831132) (lf 972885281584381972)) (node (lf 614467) (lf 9445854497302812360888) (lf 1135006070465888308) (lf 909834889485434940))) (node (node (lf 1138699) (lf 1089990970954113218) (lf 3244331) (lf 972854491702034444)) (node (lf 31338833174537) (lf 1990885) (lf 3309941) (lf 945863683014803464)) (node (lf 136901614297269) (lf 16846315731) (lf 136347495268392) (lf 107763280478246)) (node (lf 1035945575865442498) (lf 68727732084845) (lf 117659958689846) (lf 108864805142598))) (node (node (lf 81000834017453136398098436) (lf 135804250415303) (lf 3547567) (lf 107764085678130)) (node (lf 92487031319405306755432466) (lf 7449944167) (lf 14362894422) (lf 9002776796880513089548)) (node (lf 35738222026781) (lf 1135043461982863588) (lf 819754091852234796) (lf 1044942877098836010)) (node (lf 99740291233317385855918146) (lf 1153060609204125884) (lf 14362001472) (lf 13154222160)))) (node (node (node (lf 873778601320824964) (lf 51132727140365) (lf 3227907) (lf 117661435084876)) (node (lf 1220745) (lf 137453719216330) (lf 3178841) (lf 111057922941002)) (node (lf 134702322573461) (lf 16712016101) (lf 138546786926620) (lf 1098955282677858316)) (node (lf 139100906021045) (lf 66528305946681) (lf 13690830892) (lf 846777892263657528))) (node (node (lf 4764803079) (lf 44535523156041) (lf 3178773) (lf 138553095848026)) (node (lf 352291) (lf 778331) (lf 3178861) (lf 882798994580127752)) (node (lf 135252279746726) (lf 7449927759) (lf 589852) (lf 1098986071150985236)) (node (lf 1663171) (lf 9445854496202495295672) (lf 117659824472116) (lf 990899682778251324))) (node (node (lf 11476770955) (lf 64327403610195) (lf 3227955) (lf 846758100181942292)) (node (lf 32438613270539) (lf 1990891) (lf 3449251) (lf 107761267212296)) (node (lf 1531963) (lf 2007157) (lf 918834384642424872) (lf 6936804527508742930474)) (node (lf 8486466157489704943750) (lf 114852675792889672658288700) (lf 918836583665762362) (lf 1044943978355294278))) (node (node (lf 13691363466) (lf 135254427492550) (lf 3260743) (lf 990895278490615868)) (node (lf 1089971177462849682) (lf 6912794663) (lf 4832198672) (lf 7969822179145682452492)) (node (lf 68723570860085) (lf 1135041812513980596) (lf 12080021548) (lf 1098971775352274986)) (node (lf 120410416455883) (lf 974943) (lf 13690830920) (lf 1044950575425060946))))) (node (node (node (node (node (lf 548869) (lf 118760410021976) (lf 548869) (lf 548869)) (lf 8634058124478226456770) (lf 17181917430) (lf 688200)) (node (lf 3422724115) (lf 66526426882121) (lf 3342667) (lf 118760409915480)) (node (lf 64325524299827) (lf 16577781959) (lf 112155286896656) (lf 891820487754694668)) (node (lf 35738221977629) (lf 16712130775) (lf 102259413696556) (lf 990899682107162674))) (node (node (lf 1122437) (lf 121509793849485) (lf 3178761) (lf 119860592590926)) (node (lf 1777801) (lf 51133398229021) (lf 3277149) (lf 990910671653404760)) (node (lf 16443220149) (lf 7315742763) (lf 98960878764060) (lf 8117369114535909539860)) (node (lf 516155) (lf 136905775456473) (lf 16643981356) (lf 1044942878038360120))) (node (node (lf 1122313) (lf 12396576851988690042896) (lf 3326229) (lf 972852292678778888)) (node (lf 15302295684) (lf 876647) (lf 3342701) (lf 6936804508817045258248)) (node (lf 66524816023607) (lf 7718199347) (lf 14362001436) (lf 7969822193439333613606)) (node (lf 1026932878448541828) (lf 16846315739) (lf 100061195796534) (lf 8117513251714218213436))) (node (node (lf 42333143965709) (lf 64327672078421) (lf 3178813) (lf 990873288258060308)) (node (lf 59927477723179) (lf 16443580645) (lf 3416479) (lf 6567707499954620760076)) (node (lf 1126003273486450858) (lf 68727329169461) (lf 138546787123240) (lf 9002857878166480322602)) (node (lf 48933166964745) (lf 141304224719037) (lf 138550948364346) (lf 1044946177378549834)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1098999268511744092) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1679437) (lf 17249050873) (lf 14630469704)) (node (lf 14161191059) (lf 16711885015) (lf 3260753) (lf 134153572876383)) (node (lf 103916265447603) (lf 1908841) (lf 13825064976) (lf 972885281047511052)) (node (lf 68723839311901) (lf 16577781943) (lf 112155286831148) (lf 882808893406150712))) (node (node (lf 13221601413) (lf 990904631520952460) (lf 3326217) (lf 14362001492)) (node (lf 33537050976269) (lf 12839492372788973043788) (lf 3342691) (lf 120953527591004)) (node (lf 31339772796967) (lf 15772246187) (lf 918836583665713180) (lf 909834886801080340)) (node (lf 1441222253865320508) (lf 141303956185305) (lf 9297996781644673400884) (lf 8560262128882793775160))) (node (node (lf 9740205152083120300038) (lf 102158438020455122562727954) (lf 3326247) (lf 846753702135431180)) (node (lf 12282290311) (lf 106994141370981130044981282) (lf 3195253) (lf 891820487486259208)) (node (lf 66524279119913) (lf 16443662515) (lf 100059182366760) (lf 909834888009039910)) (node (lf 98531217821732469624815622) (lf 16846119099) (lf 9150503894947532996662) (lf 9003056046445689634876))) (node (node (lf 81000833945388945089052676) (lf 1761367) (lf 3408193) (lf 107763548807210)) (node (lf 1392806) (lf 2007269) (lf 4496654376) (lf 882796795825274892)) (node (lf 1548349) (lf 139104664576181) (lf 13825065000) (lf 945863685296504874)) (node (lf 57729796874249) (lf 1153060609606975676) (lf 1117004865827602496) (lf 118760409858128)))) (node (node (node (node (lf 1597573) (lf 1044953868054364248) (lf 1597573) (lf 1597573)) (lf 51132458688525) (lf 3187075) (lf 113263388508236)) (node (lf 10182981059645083369476) (lf 138003542139083) (lf 3195219) (lf 108858899685446)) (node (lf 134702859460787) (lf 13282196222757368004680) (lf 16643981328) (lf 1098986070614114316)) (node (lf 68723570745373) (lf 70926621122665) (lf 589868) (lf 7969840217733447778360))) (node (node (lf 1105927) (lf 13893189830) (lf 3260685) (lf 136353804124246)) (node (lf 10478164998020038606868) (lf 16913244378) (lf 3228009) (lf 882786899952041992)) (node (lf 101167352135846) (lf 13429788191944845393964) (lf 524316) (lf 990899680093896724)) (node (lf 680003) (lf 9445854497302812229816) (lf 98961684234292) (lf 107764756643900))) (node (node (lf 2885787659) (lf 981902380672499858) (lf 3260715) (lf 990868890211549196)) (node (lf 57728185999399) (lf 1876163) (lf 3342709) (lf 972885280779075592)) (node (lf 16711622839) (lf 16846315699) (lf 138546786959400) (lf 1098986072358944806)) (node (lf 963883583311200390) (lf 68727329366109) (lf 119858981978166) (lf 945864786552963142))) (node (node (lf 9463480452) (lf 135804116164807) (lf 3162439) (lf 107764488331320)) (node (lf 102816619602099) (lf 7986815079) (lf 4832067600) (lf 882803392895139852)) (node (lf 68723839311931) (lf 9298276040563618513076) (lf 837768490630152236) (lf 107763548913706)) (node (lf 99739700883462732043010058) (lf 1056863) (lf 14630469696) (lf 134153572876368)))) (node (node (node (lf 872488965) (lf 59928820162573) (lf 3260675) (lf 119860458373196)) (node (lf 1777813) (lf 137453652033738) (lf 3211609) (lf 972892974609006674)) (node (lf 12685090997) (lf 136355080093924) (lf 4832198684) (lf 882798995385434132)) (node (lf 12685099188) (lf 66527500640313) (lf 688172) (lf 9002857885863061717048))) (node (node (lf 4765048839) (lf 44535523155985) (lf 3195157) (lf 666607518017028104)) (node (lf 417827) (lf 778327) (lf 3195245) (lf 7969759126551875895304)) (node (lf 1515577) (lf 2105577) (lf 136347495497756) (lf 990873288056635412)) (node (lf 1728707) (lf 16980599027) (lf 136351522422836) (lf 1044942878306795580))) (node (node (lf 13624254603) (lf 48933972369429) (lf 3277107) (lf 107762072412180)) (node (lf 10994736873683535806474) (lf 1089999768121016514) (lf 3539321) (lf 1098986070345678856)) (node (lf 33539064487979) (lf 66528306159701) (lf 12214255656) (lf 882806693443338282)) (node (lf 48933703852103) (lf 139105067245789) (lf 12482773050) (lf 108864805371974))) (node (node (lf 112159649513604) (lf 135254360342726) (lf 3342663) (lf 108864805265478)) (node (lf 1089973376486105234) (lf 108203214782563847118569510) (lf 360464) (lf 828739304498331660)) (node (lf 33539064438813) (lf 1135043461982748852) (lf 1135006070465789996) (lf 882808893003497522)) (node (lf 129206509478091) (lf 115457138689183988937637950) (lf 1135019264605519944) (lf 115461875138642))))) (node (node (node (node (node (lf 90119) (lf 1098997069488488536) (lf 90119) (lf 90119)) (lf 8634004080183119200394) (lf 8658067577) (lf 136347495596104)) (node (lf 5570207763) (lf 66526426865737) (lf 3178833) (lf 120959433171036)) (node (lf 64324987412501) (lf 16577781927) (lf 589840) (lf 909834886264209420)) (node (lf 68723839311925) (lf 16712130743) (lf 918836583665713196) (lf 1044942877635706930))) (node (node (lf 13221568645) (lf 121509793800333) (lf 3211529) (lf 136353267253326)) (node (lf 1777849) (lf 68725718605853) (lf 3318163) (lf 1044953867785855064)) (node (lf 16443154581) (lf 7181262891) (lf 12080021532) (lf 882808890990231572)) (node (lf 516151) (lf 136905775456441) (lf 16912449580) (lf 107764488437816))) (node (node (lf 9740205138888510980100) (lf 12396576851988690042896) (lf 3522845) (lf 1044909887320743944)) (node (lf 15302295684) (lf 942183) (lf 3285391) (lf 882806691161636872)) (node (lf 66524279136297) (lf 16577896691) (lf 14630469660) (lf 882808892198191142)) (node (lf 1630279) (lf 16846315707) (lf 12214337590) (lf 8560262131081817030716))) (node (node (lf 42334217707533) (lf 51133264076821) (lf 3244349) (lf 1044916484390510612)) (node (lf 59926403964941) (lf 15638241477) (lf 3539325) (lf 882786900220477452)) (node (lf 137451571470514) (lf 112434676557187077582389300) (lf 589864) (lf 891820489767960618)) (node (lf 57729259986953) (lf 141304224522429) (lf 589888) (lf 111063828627530)))) (node (node (node (node (lf 1106053) (lf 127556503044200) (lf 1106053) (lf 1106053)) (lf 59928820162635) (lf 2105597) (lf 16643981384)) (node (lf 14161436819) (lf 16644776150) (lf 3293521) (lf 909835982755938374)) (node (lf 12416622771) (lf 66527500755017) (lf 688144) (lf 990899679557025804)) (node (lf 33538661785629) (lf 16577650871) (lf 136347495432236) (lf 7305757431078695960632))) (node (node (lf 1220741) (lf 120960037978252) (lf 3178765) (lf 14630469716)) (node (lf 51129237020685) (lf 12839492372788972978204) (lf 3457383) (lf 882782501905465352)) (node (lf 93696104730989123407757334) (lf 13429788191944845590604) (lf 12482723868) (lf 107762072289300)) (node (lf 1441222253865320504) (lf 141303956185273) (lf 918833285130879028) (lf 972878681830260792))) (node (node (lf 9740205152083120300036) (lf 102158438020456222074355730) (lf 3162411) (lf 107761535541260)) (node (lf 15503646887) (lf 1892581) (lf 3228021) (lf 909834885995773960)) (node (lf 66524816023593) (lf 16577880275) (lf 4295327784) (lf 107763280248870)) (node (lf 98531217821735768159698950) (lf 9298289549712696230074) (lf 113261912113206) (lf 1098981670956924988))) (node (node (lf 81000834017446539126980612) (lf 119311441748167) (lf 3440961) (lf 93465736896554)) (node (lf 32439284441139) (lf 1876165) (lf 138546786959395) (lf 6789167508031340363788)) (node (lf 35738222026805) (lf 139104933028069) (lf 14630469672) (lf 972885283060777002)) (node (lf 57730333745161) (lf 1153060609606779068) (lf 13825065024) (lf 120959433146448)))) (node (node (node (lf 1138823) (lf 59928551710733) (lf 3195139) (lf 13690896460)) (node (lf 83418980840616371454885892) (lf 138003407855819) (lf 3227987) (lf 945866978798223434)) (node (lf 12148170901) (lf 13282128667113555558440) (lf 16912449552) (lf 990868890010124300)) (node (lf 95509714816837451367415836) (lf 66528306077785) (lf 136347495497772) (lf 8117414170323392626744))) (node (node (lf 1543577607) (lf 1695946) (lf 3293453) (lf 138552827412566)) (node (lf 778267) (lf 138553297944780) (lf 3260777) (lf 882796795556839432)) (node (lf 1107986675685277862) (lf 110016824868412175078228012) (lf 138546787123228) (lf 1044942875622440980)) (node (lf 1614019) (lf 9187586568371679461560) (lf 1135006070465953844) (lf 945863686504464444))) (node (node (lf 5033271307) (lf 1089988771729391762) (lf 3162419) (lf 1044912086343999500)) (node (lf 57727112241161) (lf 1925351) (lf 3252619) (lf 990899679288590344)) (node (lf 16711622837) (lf 16309182643) (lf 918833285130780712) (lf 8560262118987189125158)) (node (lf 1035941177349128326) (lf 68727329366077) (lf 136351656640566) (lf 972886384317235270))) (node (node (lf 112159649513604) (lf 118761685926086) (lf 3211591) (lf 107764756766780)) (node (lf 133602945179827) (lf 7047274567) (lf 4832165904) (lf 6936804511016068513804)) (node (lf 33539064504365) (lf 1135043461982863540) (lf 98960341893164) (lf 1098986072627380266)) (node (lf 99740291179273090748661770) (lf 1007735) (lf 16643981376) (lf 972892981387001938)))) (node (node (node (lf 1409359877) (lf 59929625468941) (lf 3285391) (lf 138552156323916)) (node (lf 14563844233) (lf 1810525) (lf 3227993) (lf 990907373118521426)) (node (lf 12416622741) (lf 1925227) (lf 112155286667292) (lf 7453250299084138692628)) (node (lf 16912982202) (lf 113643749955258445950943288) (lf 138546787287084) (lf 891820490707484728))) (node (node (lf 11208302727) (lf 44535523123217) (lf 3227925) (lf 846751503112175624)) (node (lf 1474692) (lf 778319) (lf 3244397) (lf 882803392626704392)) (node (lf 35737953558581) (lf 2097384) (lf 138546787188764) (lf 882803394639970342)) (node (lf 125358017388738) (lf 16980599019) (lf 138550545711156) (lf 107764756873276))) (node (node (lf 13624500363) (lf 64327672045651) (lf 3309875) (lf 891794096455729172)) (node (lf 90068884532266470469812234) (lf 7315726437) (lf 3187075) (lf 9002956938666584981512)) (node (lf 67624059232307) (lf 68727597867093) (lf 4832362536) (lf 7969822195638356869162)) (node (lf 57729796874311) (lf 139105067245757) (lf 1135009369000771642) (lf 111063828398154))) (node (node (lf 13691363460) (lf 1777753) (lf 3162443) (lf 111063828521034)) (node (lf 1089973376620322962) (lf 16577798375) (lf 98960878764048) (lf 882808890453360652)) (node (lf 68723570860077) (lf 8121147447) (lf 100059853537324) (lf 891820490304831538)) (node (lf 113813212455051) (lf 2105595) (lf 13825065032) (lf 1098993770953605202))))))
set_option maxRecDepth 524288 in
private def p13414 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x7520b4c3cd02d1135e02184d68337066c43343bb881e0eea453c0850686041c04a8849909203ca452c15b01c1228e1d8831c8a7303cc229853891430e5c144489f865a0822039c21d010201ca44ec411080907de02b832303ed221617b81e70076072a418c2f703ce221240ec10b106202b42698857103914e619280e70a71226e09880d0913307b418b44178896105a0fbc21703ed20861c7827c86f3015c1918217104207da08dc11b06f1225e149808c838702241a281c2912b002c079489382ea15da26ec46b09b921ee112887a88c303cc230842088cb115c23241af89ba11ac0d7444386d6110c2694891882610ea199c3250665223e16c82d306392236009801900ed222e192833703022162418c263068220c2444c39906d1221601d8884910f0124430c861062d221611981ca91070bbc41a4881801e208a2e8c1430ba121fe19381f690fb141c18384728a0f0b840838506909711dc20b45078686212a11ec23b0bfe08f428341c985ee072243dc293107d21e6137887780820762434c0571071213e02b807090970e5c134836890570bac41542e785ce06fa0e0c2e703812116018887490830bb40614833812a0c1c1b447e380aa01c228ac15d064a14e20e6c1e705ee00ec0e644eb84de21a2274c34306d10d461aa835089cb084c10a87e289c71454313823f0c1d0de61a6837886570cac07044e185da030226fc43909890d461a88404835b06340d6444785d6208a204c44709cd06b620481ac89af0c240ec44d185ca0c7203ec05d00f91326180831c898f009405f44a7817a212a12ec7f704b911ce00f8844877f0b8c4194215842e08520e2c3bf10c906ae0dd81c48347068c0d5447181ce213a125c20f108106be0d181ae81bf02ec06f40dd817603720fcc1b303f107260d881c8839b06c40e6412f834e04ba065c0b9019507de0d981f681e702f407941a9834606a20e5c1b10395073e0d881ce836b06d4125424f836a093a235c47308e10036235800c887311ac21c442d88d610b2230c46b08c1123e253848e886f129c21b42fd89920bf2257c4e509c512b626384d0894b131c25244a1898e1282234c4c708d1128e26b84a28917135c245448389ae120a233c4d708cd10ce26b8432893b138424e448989c21222254c4df0951104e26f84128927137c24943fd89d60ff2255c4e907f90bf625782fc859b12ac16644a989520b32210c4ad05990036210800c883b1074006441b8836003220bc4170019104e209800c849b00c423a41f5836607d20f9c1b303e5070e0da824c836f06dc0e1482b836e20aa046c1bd011921661938858907f06ec41f41c1836e070243ac2e71045209e0178826902f06ec40b41bf836e06fa105c1bb041508160dd820484a706f41294255837a09520ecc1b903b1075e0dc81d683a706e40e941d583720752104c1bb041109660de825883b706e40ed487382aa21c2093c2ed024d206e018881a89b702140788849012d110e25384430129118e26d8462860f215c26942d5860e0c0c1d941db80860c240ed4015802a0b540614871870e04e23fbc7f704b609a439847f78fee098c3994257837a095a437c303104a003c06847f984c61fe23fdc2630ff5111e23984468387009c0e1486d86060c7226cc4db09b1100e177885084bb1cec403825d0ffd0fae200840307d5095e1ab808f04ad20ae016882a838b08840e2408d811a0962435c86b007e0342435c307080903c605e80f090d306f4046825690cf0f0c0b34865881e1012431c1bd04ad218625c842b894e10aa42fc1b90602075a42ec32d00be03822c9c2ed0232031a29cc0bb00aa037a282c5050a72018c2c942138e1e1c4c109870690b720a42174215842a202a42cc0bb00b2037a062c2ef006603121bac2ed06e9215e253844290ab0cf42024853805602fa222c46b0889214601980c28a1b0b5c16c83ce877b0c2428641ab881206aa093c1270779213e02a8838909b0b8c1eb833690970d0c1348085012a03c4424c4570875211e03f840d08090ebe1d383af08092116134809488af137c22b43bd805e031203fc3bf077a0b7203dc07b002201fa421c7f30fbe210610b8708907f0174104483d85d220d601580c28f5f0d1c16e838306f11d7e1668835066d109e27084268df71bec3d7875e87770f0c20243b7877610041db483b881e0faa41cc01d043a02040374837859a20d625d84df095120ce1ea826b06d512fe26b84be8f470bbc3d1483187ae0daa417c38f02711ebe07387ae9057089c0e2481d84c6021c04b444d871e09e2220c4c70881070601681c088930ba4060433980b601d219ac3a5075a1012103c1bb040d0b0619c82c10669081e196805f040d0fce415844887e30fc41ff83f281f7046c07d442388461132227c81d089d11fe26f847e88eb06dc0e24415882a11d2416c1b705de0712415c4df0961206e0db881a9053137c22744b3864a0c8c3b44499824602fa20fc41f0931106620c84b288bb107c22e4477883211da413c11f017d209617480c2904706dc0e14821866e207e23f881d89be12ea225c4e10895206e17581c488a3112c27084509033137c224445388b6135c229450d808603421bec1fb046d06b60d181ac86ef0df4169837681f7022c1a680fa8477090411d850c902f00b440b40998052026240bc2230389) (ReplayFast.packedGroup 6 0xac40f80c7021e19d224dc1b70c8912062018684844f0aec15e82250526186202cc0590d1507e6015807483eb077c0e441d585760af413781d503f618aa02cc2270cb207d402c86a903f2083424b868d057e0af40db864903da02041228487082a124c0e681b50d2a18043514227805a125c41141f5892e07d445a865883eb125c0db864903da07e4106868d057e0204122848708fe07d434d822110461ab4018826b0cd101660fc820d092e1a3415f81e900b2099435682270442196434d81f509021224445824480b307e40f4820d092e1a3415f88190936127c23f848b048a222c32c802d04461a6c02c83390cdd222e04081b70c912226245849e90ff1a9434f88190da71b4c0da4867891611e2178c21b0cb107e6460868a80b30afc15d8059064e07e204fc2f1013d207e084888883e70c8c0f9881f065d125e177849690bf0b14197485b857e083c0f9824309121202421c411067d0a2e1cb82bd0515206615e88a0892f125c3458745843a193c107867f041a17ee02e802b00ed125e3a2868d092e0afc34585fb1032121c121481985a211fc24981f30cfe017443d822500521a0a2fdc7450d1a125c16982bf0c9e17ec11582e90d12090c24684a1103a1a1424b8689057e1a2c1218487082a072433e849108722064167809f0c8211c433680eb115a19aa2f4c0250bd117ee34684970bf5207615e8397051209a412d865d112e1a0a3a2c74505d21a223a2c6870d1a1d143d6c2190d1513ae12f826b0d0613ac32e47458d0e125c169868b057e0ab41218683090e123420a84a503921d0433e826b04ca1974275868483eb0afc15d81f48c070aec301474185761d020dac2bb057a0d040da449785d20b3c34481df03da07a433e86410d0a027e43b826f0d06027c054828d0cba19d413183990c6100a61a082bb057a093c043865d005201da156c2bb057a0d0412f82ad092e06d2156c2bb07aa097c156474187aa0ab2385c20d11811b4e249849a8d1b100c34641f3857e0aec19181f283930afc15e81c88c0309bc30041f580ae07d2303c28d063916d611088c08b230f5c1718330807f00fc0284381847a17ea184c05f113d010e021830886c70c6c18c82dc86571d9c3b981e70d750196033806486130c240eb416382c60caa16bc2d705a20c721b0c363070216d41b0860687030d7c2c8434f86a60d3c2024349860603421a3c349068e10121bdc2ed06f5013e1c1838105b901360aa813a8003013c000804c8d930c14202404180a2010411c45758aea224c2be45e980820142285c3ff067d01fe18d831900fd05d60ba850a8b9b008440e434d82320d3207bc38b01ed172e1c7813a88c302f423045c381ca222a2e0c04104f90a0e141860e8ab7156c2e185c10bd9170e0a1814f0b9917060a385c28ab30c7c070424b8ab2092c0a3814f0b81092e2e581430bd10846421824b042116363d387a1043a1be2141c2830c09147e112807c843f163410f851e84231c4c10887e683c71f4c0f187f08d83098c38545d78872131416045638ac6157e0a1814f0bad15662af8569028a15622f2c54f0aa605142a6455b8ad615840a2855a8497092c10e87068b8f11c442d80dc8ae31b143a080d70f310dd61ba87b88ac717dc0a385c68abb158c2ae81450ae1177602c887e8bb7053c0a3857e8bb30d041a186c08b0f1ad436e82630da5002600480468353053c0d442838506182a297c27d051d13963a287ad01ae1b221abc6cb0f7a07b43da408f86ae023a0b9c1730a62162c0be85d882e713940c481730b09139628e81710a55087e0b981890b0d08560be85da82eb08540ba818d0a5d08562f281730a91084e10984e5042a087c3f3408f811e09622e7c37f028a06a2281c5cf0a05142e29a85dd030217e20d4c40b03510dd63de81ef0d950aae28587ec81fb006407e42a785560a9c30e434d869a0dd2309c11102d51826015833881ef054407b44dd831a068c26e85b688cb11940cb40b5855202d22dbc40706be0e8207bc0f7027116862d282850b4110261af83da86c7184c30483630b6d02d61ed8409016916461b285bc80cb019428e43f381ea20ba1d1c2f9115a0fcc18b41a9835213741d14589801e219a2c1c1e70fb90bee00c807482f7010442f416f85f60e8a03cc079030e05bc2c440798b0605ec2c8405b80b601e2448c891012d234e02081d691a3217411545658686021407945198aca065428c48cf810a22fa444c2e11111226616f8898903b0b8c40e4073803a01ca253c107094d1456072851481bb039c06e48cd804a209206ec055064a0372465c2930411232617f84048a171b540f087d6847708ec285823f0c29173e2f7823f0bcd17262e7823f0b91128e46488cb03ce128a465c8c90da2077c36c48c98d9a128c0f687d28947128c3f848c785f2032a251c1ed03c21f6a24bc4a3092d231615e86349187016c07048c185de06fa45fc34301e1049617681250181072e17681ca917b0bb445c48bb90ae024a45cc0250185229622b80bd095203cc18f88a4916f040406248b5805a208a459c323095121060158840916300bc06148af805e02fa01ec233007922b617c803901ae032a24cc02f09310bee26c84aa83970484060403d807a0bec0e548ab80be0cb410548a9869a03f2433c01700e90c1e183836a883710cc20d41d58082)) (q (ReplayFast.packedGroup 6 0xdf415c41ad857a008c1b8863706b60fe41fa816d07b6139c23581ad0be506fe34481ed0c8106a6011834705da0dca04fc2eb037d00c6018823681070b941b940318046020c11c81d1006209cc0dd84050652027c16e4083868e008a018c03100460aec11b8239068e07440d4808305ca18340dec68503d21a22041c1bb05ba07f415d860d010618720d4c1bb05d606a40df4031822608e40e88237037600c2089c023013f0b9419f408d85da008a018c05903ea1012011c031092e0afc04685ff0046022606381b7011207740f5864281131a440f0864480470afc04685ff013e00c4011849706021a9c04481eb03a9027e15f808d0bfe075c00788d30062125c4118200811b023424b8113037a027c12881f3847207440f940c78d0a077433e409f811a00c415e860b013e07ec11a80c701120c0443b8200818f023404f81fb046a00c40118497018e1a9c180821a818f0af4305849703ba07ac0638023092e086410dc88103b1086618081d5836e191a089c08d03aa044c0fd809e84031a140f586408227023414e808d057a07542798023092e1a3402c82350602044c31641d5806207520fac38903e708dc10182dc811b0aec018808d057a18cc15f862503ab09dc0e8849704f210041c2831d067d023615d82bd0c66075413a8031092e1a340fa81f30c5e02340df868504d219720f9c2bb03e507d615f82bb0c4a08dc15e863303aa09d40e881bd092e1a340fe82dd03e70d4c0f9889d0c7107ce15d862f06be18ec207834e83ab0aec15f82390c4906a60fe82dc80630afc15d8031035208dc31241138d42098c08941a9806208dc15f82bd0c461a340d481d50c520d7c146862683ab00c41e0829d057e0f0415e862304e221920e4c14f0ad9070615d862e83530afc3108031046d01de15e862c80b30f141e482dc8063008c0e086890382008c24b81a900b2008c0e086ab00ee125c346821b0c2e11d413580310ccd070603b8497037e1a3402c807703820aec30e86870d160f540fa861e838301dc0e48219043619640e0868a839301dc24b81bf00b21a1a0dac7ad0d0d06a640b865680ef0afc15e81a9036a01da0d4c1d5035201dc0fd820100b2125c34682bf0c4e0eb431081f303921a7c1318687108a19920e4c1bb039107ce15f807703f606a431386210bfe07541d682010376125c346825f04d607cc34181c9852e09440e441d580ee07ec02c8023092e1a3415f81d50c4106a603b82bf03f6016434681a90c5207d61e0883a835307ec15f835f0c4101de15d862f05761a3403b863906be18ec02c827f004617d415d83fb07e205b40d4856e80ef0a3403b41f3836e211431e866103c209bc32f41d58d5609ac089c6890cce00c4411405985760af402c81130c660afc15e81b583f6188a089c059013f0af430d860b04821442044c0230d11016624b82bb00b2022404f883f0412004423a864f036a187204fc2210112008c3448497057e0aec3128607060208e2044c295052601640dd8023092e1a3415f808904420ac40fd86890d061a2c310862904c60f5c04f835f06ca197433b86270b72044c1d683590393232416e408981120a4c24b868d037e1a0c131809d0cb906d610e868a813f0bfc1c482dc8113185c30282410a1d016602c8201040608f415f861480b30afc15d862503fa0aca011c05903aa1d1401140838482144a03ec23b070101de15d82bd0c6500a6137829311960b6c129402383aa0724014807d0d1a016415d82bd013e193c0f9867f0046121c24980770d060d040da824f04c6020c044865d0132045c339407784de089a011c1f30cfe017411282bf048607b4320802300ed07ce42d81ed014a190204fc1d5005201f43468059057e07cc1218491091e10e425c809f0c8211c4336824d05f207d2126c89901ae07d6075866a813f0b8404f80a9062a0e6433a41f383aa125c0f688b90c8107260e481d5892e21420e4c02900fa1a3402c82e1057a1a1c10c82ad07aa1a0c0f9826f0cfe07240f6864110f20b6427581d50c35072634680590432125c15f8243091a12943a0826b11621972014c059057e00a412681f50d0e19f410c81c910ce090a0fac059049a216c014868d092e0afc15d802d0486121c2468415094a07d4349868f07aa1d041358817055e197c32880b3018a048c33c402d841a086410e8475005a1952126c497049900a624b8029049b077c0f6867d018f06dc321402980b2216c014867d0b6a1a3a014c05910b61a3417082bf03620bdc0e4847b08f2105423b841f091612c41218315041a087406388c10d0619fc327805d0051031e17088c10cfe193c149887b011e180c18f867306ba02f4166407d8d1a016415f82bd018e093403e828b04320ab434e81e9072e099412188890511093615e86850d0607a41cb825b0da60a2203ec0c7092e01f40f681e9093501f602c84970d1a0afc42d82c70d3a1a64110824d0cc6098c0da84950912090c10e8653005a01f2163c05910b6125c34682c704d2096c330869704420932163c68d072e0b8440c84a1093a12dc2668315058e22dc1b4428b8d4a1a7c0f4825b10fd031e346848103d20afc0638243091a128414540c780b212040f4885b0d1a0e5c170849704320874385867f0d0e193c149887b05b6207404684a1093a197425b84cd04d20c5428382c70ce6) (ReplayFast.packedGroup 6 0x99e3e18717015a1cf20c3c239030d08f6431825c844f08ac16e822e838320441358808832710440e0408784c6021a07ec105044d02e6088816105a60b4407e80e0812302e4048418d81ae0e8a0c3c20d0511059e0c3826702cd061e400880704d61cca0a3c23d0b8a051c2f8415182a204ea0c2c1850326061c0c68526829b0e240a6814b06d215aa0a6c561029a17b21c4c55706d216ba130c2610ffd064e2d881930a6906162a485f9030a16fa11dc23b0c610e1620883b2870720343fc806e870301fc1d7437780f215d21b9c02f022e02fa1b8c14d06d2163a1b6c59d0b2a0a1c2d243698292053c2de43658b32063428e4363869604e21afc2630f6d0d7610e86fe86b7176c2c781430b010d661c7828e86ab10441d381c085430a842d1427185c209c20f1c3550d95077e3a180d70d8d07760c78523031614a20b8c171031214b20dac1e3036a1f5c0ef8802836b07740da435581ae1d1a1a9c4030d950c5616f831486a31e8436381ed0f490d2e200833e862b0be406b8314868b100c407427181ae09c21a0c6ef01ca1bda176c2cf05b20dca043c01f010d04360d0819f021a0bb2195c32b0eea038c389432b81d20ca607286f0863f1e9c37c80e70eb9079e0f380e901c61d820f3c79b01ce1d6a034c1e70656039c0344317881e0fb20c7c183031e064429b431590c20002157c2af02710c2e0cf861303410c1e40286db03d61fca178c7a107321fd2176c3cd02d50bae0ff8236858f0f841634285817e0304007828483cf1c1438881e70d5d016e015805a85bb0a4c45542c787ce101215dc239115506a615c81a90455099e134826710190abe1c6838b04010ab6194840485570b4446142a984d6202a14dc355079d0a5e3da86cb03c21ec205bc0b702510a2e14582970f9a0e6c3e3429787320e743e44291860e025a034c80f0b061b6a033c06900ce13d2145c79d0f320e5c3ca4289840e0842142c2cf01a109ce14282730a610a160c581890a7d09e6118820684eb14640c4818b0a3507d60fa88be84e706542f5427180720be44434265863e0b3212fc13b009a0bfc18e420b8652082a065c3250195096e3d4879307b21eaa11fc629047e145a096c12d094d07060e0840484a316842ca424f89f208fc2b641e383c61fb2027c2a9009d093608388ce848f0e1414683b480df1cd4398825f0e75013e20384088017013c1da40038016000c03742438026209211ec14f0ba108ee142862c844f0d0c17183d7064a0dac265882908ae037a043c109010d086e1c283b480b308dc0214015802a016203fc01500fd013e00a804e843300541b14203802a211a00dc0150035080600a82dc83f7085c3a641f588be123c12341f3810a0d0c23041a38316068a011c0230d01079607d86f483af120c2ee41d1881e0cfa0e4c26f09ad06be26b81af0275070e1c1830a837b06f415541c1802a0f1c1e58362837f176436183450dbd06f60de86cd03ba1b420dec1e503d61f4a057c7010f8602bc39441bb83ce1e7a0dcc8130fd2085c38a40f188a603c20dac1e90fb503ce0ae80f308a621620d7c305071e21da0d6c40d077106a614982b482f70d2c12c41798f721c9c13487c082cf1cec1328734828b0a440e1411b824e0eda089c34301e5037e0ae889501bd03fe1c2828d04f103ee10e870b0f05019603284fa81df0d3c12c404d870e0132065c0e5066e113c42c40c78b5a16cc0b8857c8177110404940b786a203fa043c341010e20ca05ac323041e0cda04cc7cf01ce1d92047c08f1041024620b80ca80e300840568070811b0be418b408b87561342044c325066d01de0178824806302ec02a8412805b0c040e9402380ee0afc01685ff011200c40468023011600b403b8089057e17fc0df88d305b20af4311803104e6023415d8625004602441b983c110c902460168089057e17fc01882bd051a188a044c08d10a101de04682bf005a17fc044802d057e17fc15e8623051a189c2f781c907ea06bc03b4031805a08040de817b018d00b60468031005a008c208840f06e501de011835b07f60fd41d081e9073d00c603b8023069600b420082bb057a18cc13c8077057600b401183fb0752103c2fa863b0c7209fc317837701ee1754018854680ef00b41ff802306960a640168023046e07ec1f182b8805b008c1a38077005a024408981f2812306ec0dc8234805b00b40e04077805a01da045c3ab099100c60a284dc805b00b40458391035100b611b802305da0aec15e80310c66008c0458391005a0264158861b0a8a0f0404880b51036046c0b385e3016e16ec0bc8676816f0aec15e863304060f0427980b70045024615d82bd006218cc10180230a8a0f0427980910b7602de1b682dd11920cfa05ac0230cd20874325882b0cb9026615d82bd0c660f041f7402d85760af431983c100460fa414d81fb0c3606d41758817005a0bc4356408b8062008c1ad83f9057602dc1fa82bd0c6613cc4628545035a16ec048808b02da02d431b83c106de0fa414d82030f5e1012045c2bd006215140d685bb0122231401181d10cb603bc439808b01360264288863f01021932077c2bb057a18cc2e980fb0ce203bc2f181d5879a059a0e8c1850be506b615e80310a8a231401183710c6e06b40c685f2835b00c446282bd0a8a008c1b88637055206b415d86330cf6))) (q (q (ReplayFast.packedGroup 6 0xc24398825d0289000e08f800308061ad2001c0b3016a031c090811f06660d741eb835105c6043c08080fb08061ccc3978081043a07ac1b1805f00060dac3fb8007054212441434007810200742168439008e001c41c4003843a132c26984cf086e12fc0018149066e0b1445241b787e2059c1c1854283570c240ea885c81f7047c087836c816702d40638121023e0ccc1ae83d706a20b8c08782c906861b9407d8337098610dc390803305de06dc0d586b30e4a1c8c059807286db100c39040b5823e0484199835d07ae031c201835105c61b9c396872f06f202d411984c30e5610dc43485e90d690d8e39080890e39031e441883d018e048408f833306ba0d4408783630e42016c080871d09660da606f84bb0b210d8e0e8836281130f5c1718325011212ec06fc82908ae037a065c15d01950d8e10680c7023e0d8c39b83510242047c199835d07ae043c080836906861c821b4c2e3066e130425684f109de1d7c1b383110aa90d8e19183250c121c7a06fc34301bd088e015851e818f17ec08f810f04461c841b18121023e0ccc1a1811d044a0fc4111820d06ba0f5c1a8810f02021cd416084bb1052115c063871d064a037a063c32d118607540634363823a048411283f1023e0ccc1ae83d706a2167a1aec11d023e0d6a1a8c11f023a0d441adc4030e4d0d461a8811f01d2100c30486e686a3047c08e840306a203943934351823e100c38e403f8d96039435d4027804e00fa0c7c0850686110a079c10b010a0d0c0794189831e06220c8c1b3032107a617081e88683069c203837f07f9018e0318578840b08e4102406389fe018c292433388061cea194c8cd005d0a86113820684e300ec42581cc826f0204138409d87e6135c09b409b813a026a0c5c8b9016d026e429811f013600ba063c2a10b4d01e603c80c707a20ddc0bf818b0b550c9e1d28192860b1ff440982630e71084e109873885f70c9441b8332843f087c3da42f187ae065a098c10f02620a12175c0ad0a410b7e43680b68597100c3c542c3880602da157c26f03b5002600f808100e610d42188441084e002404942a785d20c0445142a585ca0eac1518082832f14540ae845508d2065a151c3e307ba0d1c182429d855e034405b42998fc6137c044429183da0632141c343010a0a4211dc2e308b612fc1974195832a08ec141428b8a12018c29e4289820e15920c1c27510261f9c39c87890eea06cc193815d03050a1e1188244830306043c1428187ee16da109c0ad0e25052616582c3066d023e047882e828305240a0857e80df01bc109861684eb09d440882e3101d09d616f82e11025060635f81ed0f0d030e0c080c30a7e05fc295418183021662133c20f0bb9097e3e0877d020e1c9a10fc35d0f7d07ce194871280ab1dd402a871283bb1b6c36782170d5d06260c481dc832306c43e8417784be15042a482a30a8d03f607280fc80f305dc03c4183820e07ca0bbc18302ee06442ef40af815e099a0a3c147043d09ce17887f084bf0a9c13940af84be02ba00dc2eb0035096e12d87f484e7187c152863a84bf02c405986e883d30e5c1b340d581aa07a412f81ef0da1097e0f487f084b71b740f6881084770a1c140863483d307ac0f486d8832b08ec141416381021ed20a5c3690295030e0be81950bc102de0618843018600bc1d583a5082201340c98825089200440b180b68497005414e416390aa058c07642158dce077e360871482e30a3c017414782e2085429940c383be051c061834b027615720efc0c3028e0d2c09d8562828f092c06181470186077a127c05d03f1046e285833f081e046a125c60901d9052e2a785530296152a120c3010115074e12084fc8377004c17d40c381da0cf40dd82e9104a0c7400880c2837703b441e81bb05d2209412f831d00220c044648239030e09842ad41bb85ae03b441e858d05d2209418e801106022324070823907860f34130807d056e096c30f406580ca1412043c39905c2021a033c273051101960338064830314740c08584816f209403b8013016d066e3d281bb0d8d051e1a884f7028e1e820b9c24f0acd051e37c80810d8d04d637f876301ce1efa091c2b90531046e304830a81b3179c0a7860e805b08dc01640d386b61792061c163119102ae02181d2805f030c1a0802f01560cfc207855104ea100c093849906ea0a2c2b4402f805e030e0558341023500be1a080ab115e045c1b180ab005e030c069835b06da1e8a069c0ab115e034c01780c3059e03442c4812301d60d0406c814703cd034e1a080ab01a622bc08b8123026a0db40a38571071209cc0cd8172828f092c0a382870abe17da1b4c36906e215da1a0c07701550c16464820083a7172c0e983050275036606980eb06821bec06c83910715034e27280d3071a1ae21c8c71901ce1de206ac7ed0daa07b440140d381aa034c370438d81b2034c3ab438b902a036437143418dc61ac407386bc83bf077c3d241e783ce0d0437e41db846e076a13bc4d7089a0ef413b4389871207bc20187a48713100c36341c3870e070a130c22f04560a54105420384c207620e1c1c304050e0e05980ad0e69098628686c880df0e0c037826b04c1070e06781c286cb0ab410242dd855a0822169c40d076507060e0873684ab0a4c12a4189832a06242d941fb83f61bb2144c3650b15) (ReplayFast.packedGroup 6 0x55e01183d70292028c001811d0202220c0ab86bb007e057405a4157800a016a07ec0050146048407e88c10db903f608f8121014600140ab81490006040417183d702a603f20abc8c10b0d03f61eb82e30242028c08781bf0292000c08080fd06d6132c22b828902b6055c20186ae82af028c00388830d75054e01080ad0505052600280a3021e052400288c10006007c0be8153021e04841658005023a1df441e8157015a1bd20c0c293061105f60878153000a0b9c3c4415787ae0b8c37a81e501d20a64038875903561e020a9c10f000a054c460878882a7043c09082cb023a0014460877d07ae1e0c051818102a6083c3c085fb03c9054e0e885fc8293230435f403380660014416402984aa0064014412f84d2032e00f818e818704ac1de40b588ca0a22038c0e90646015c42684df00e1016620181211025008e09080a300b100160518121000a008c02cc4030db9008e09080050046100c3fa4023804602d4002812108062042011c4030242047405a800503da074403387c0800b100c02c8005016a047405183570f6a008c0ab808109e901660018005003e054c02c82e100460834087810107ae030c0978783050609ac3f782250fbe0c8c065823b02921daa097c02300b204bc00240c382a6000c00280590046043c061812f0e11030e115801f05c204041eb820d01d20a6406187830ed602140be88bb08bd05f6144815b10b900160a9805905c2008c0518003023a043c08084030d961afc1eb800502fa12ec22b828902b6057435d88d10146016417081530806047436583d70202043c0018023000a05f425d829f0d7e0d0c05e8061044a07d436782f9036622ca0bec20d05820cbc07483230d5e089436740058d7e0d0c04283d7041a08bc11486d700ba09ac1df828301fa132c26780050d7612fc42f88a482a7016401180a308061fcc36d812f83da14ea02cc0b5068a02d4051805908061b6202cc059080602d4080810f00060834011811d0f7a1fc4097871105c60f5c1358809003e08943f283230f0e0214106832f1176130a097c3d701d2030e2eb807280b3000c00f82e3004602d408e810f0202016414183d70113100c3de405988061e1a011c4030045012e1eb834306d6132c0db84ce806f021443e4023816a08340518003023a043c090827502a6055c058802304b620343fa881110261b7438a82250fd200dc3aa850b01d60c5c0b280c2806f0be406b88990c1212c425a8777105212fc2e140238006054c0ab80b1024202d413a820d0146043c01181810f0a1bd43c187870d7e1e2411283d70f020c8c19784bb097a105423f841910621dfc01b823100861cfc06b808c806f099c30487588047000c0a981570162048405a810f023e06f4011880b101e084c3a9822500b21f7417b80eb0305008e0a98157037a000c0588121016a09d410683d7004620243888751044a1f9406580eb0ee5008e0a9815707ae000c05880bd068606f40fa801f0046048405a8275041a040409e8089058a0bd4179823b049a0a240d3817d02be213426184c1085612b41b38395061e0c44255804b08c600dc097408982a6055c1eb8343037a083408081910dda03ac19580888323054c0ab8121016a09d4106824f0006021408081f903d206cc0c880590e9907e619184b301d61d320f4c0bd03d107d609080b504ea083405186d70db61b6435786b7044a0f5c02c86cf0d9a064419182f703e906f61a180bd000602c409080b504ea083405181bd0dae1b6c36c86af044a0f5c17c86cf03660c8c0fac4a909760cba0dec0030162048405a810f023e06f4405880f0426089417c8609030506f600180b1024202d413a820d023a04041eb81bd10121c4411287e5019618243b941bd87ae0d0c04280bd0162083417c80d7037a017c3f782250fbe06cc19181e988c205f43af41bd87ae226425884b5036f115c25f828902fa0b020abc121016a09d4051811d0f6a1b2c3de815705221d1a0abc0b5023a1ef43df81210f82043c3be83430006021405186cb003e1bfc13a820d0202036c3d8804300b207fc0fc40db817a06c401d82f701d61d8c19282fb0842118406d800c82a7048405a8275041a028c001811d021e04040308021015a017c1ab86cb0efa1efc3e087bd010202f40428343026e1d1c0a987b105ee03ac09a876303620bea0a9c3bd008604ac11881f482930a240ad8006828b111404940b5880602d41748301063a054c41e8355045621741de80ec81f70d0c26d400990261c5436e80e9001102d61748835080608bc05a82e902ae0c7417f852f01f60ac40d440fb911e090c12c408981121bc2063c215015a0d7c3e040b5823e048405182e902ae06f418e82ff111e09ec42a822f045608e414a820b003208f430240b385c61efa054c7dd0ece0bc4382405f8e1202b43da401d815a0084042834302ba212404b40038806000c08f8738800f0aac41a4003823e000c06384030dcd000e20180030242047c199835d07ae0d4400e87370e5e087416084c501521ad40f68006803b047c02f811f00060a9c05a812106660d741a8811d021e04041b1885d03aa0aea001c11f0006100c00e88cd0e6d017e10e872e803b047c090811d06ba0ccc1eb8403036e1ccc0878721016602d41a8810103d2132c2678829092612fc28a871d065a017c160820d1196)) (q (ReplayFast.packedGroup 6 0x214080800d00661f74153880504d211cc25388a7087a04ac0038427077a1c4c3a9803900621fcc0408046801b00144608019107a008c01d81b1001a007400480010006007c0a48085017a001408e810f0e2600a4209841d085e1174144817f0fe6020403540298e26015402b81ab0fcd003600288c10062007400c80090002000c011801f0292021405e8005023a043c08f8101107a084c3898029035603ac3f387530366015c01c8891001a09a423e8805054e1f7401e87f280630014460801d0032008c05187f3060e078415387dc80531dd40ae80b501c620f40f9401d801200040a48101005200cc08080030292008c00482e300020f5c097801f003a00641868343010a0014090811f027a00c441e803f054e00dc05680e90b9a014c05a81a502be012401d8093087610fc42b841508ae119c25f84d3049a0664198836708160b14190837f02de0af415f81ce80931f643e881810fa900de00c8101023e0484001800502920004004802305c60f5c097883d007e007c00e80370e1d00fe171803f0e1900de00c883d000200240a480030046001408e810f0242047c15383d705c6007c08080370506061c025403787ae098c01b80c703be1fac0748073043a175a01bc18104220acc0ea81468063040400181490046007c0008009003a00143b880310de21734029876d0ed20a4c159402987ae0b8c072832501be12ec198401d87ae0b8c13580b1050500660188018800f00040a4815b02ba001c3ba4019829200241a180010006008c00f8085017a00140908101006609d400c8713015a203c02c8029003a025c3ba843b082a00dc3ee81b100760bdc4428891095208c40f882070fcd00de0018001015a008c00f81010292021404b843d084e002407d812b077a1fcc3a980810072035c02440298032040400180050292008c0008009006604844078037100a1c4c056801f010a02f408f82a9060a016c02f87dd005209bc3f381b30fe6076c10880810ea601b401c841a80bf040438982a9060a016c056801f010a02f40d8803b0176107202dc05500ae06043f340598032008c019880f03da1fca00cc121006609d40a480090002008c0028003023e040400c803f0e1a00dc388403f87ae02b40748153032e014c134816704ba1f840c0876e8033000400483d7024200cc13a8149000a000c08f810100321c4405680e902a6065c02987fb03821dcc0c087e4803300040048121006609d40a48023000a000c080803f00321bc40f9832506d100661eb801f010a02b407485cd02a6065c135876d0ee200643b48053842e01c200cc343017a0a4c01480a900a609b412a825300320b6c104405385ee06c413881cd00a611dc1328208805309bc014403f824200cc13a803f0202000c004800101d20f5c0a480ad016a056c1a18023003e021405e8005023a043c0d580eb00b200e417c80d7118e13b42258091059a014c2ac405983f601c43a6403f80020024090803304ea05241a18003004602f4002811f020200fc13582150e1e060438381b3064601642108423004603ac45686ec80b30bdc17c8705055e1bb201fc3d7019500d607280e90de5002605380050242002446088068013016400080030046007c0a48005023a043c0908101001207bc4608811107a021438a80ad01d2024c21d843f105210cc28a877703561fa40dc884e8013048401980010146000c08087f500621c5405680088063001403d4001823a048400080330f810006051811d0066000414b8001023a00cc0e3803f0f690006080811d00060524011808d00660d0c00f80850242047c01a805b0f7a00c4153817909b6025c21e842702c60002018c11d000600140a48023011a00cc07e87b100be00d400f8085021e06ac01d81b100c204d43b18031085e01cc3da405f8202047400181490046023401980fd006a007c04287b3028a12140fb805f0f6208cc3da405f8066047408080030292008c04680b301fa1ecc0428035003e02f40d98057028a12140fb83430646108419d84d500b61ef433b8121023e071c15381790f720dac27484db11220f4c1c9834100720bf202dc0350202047400180050292008c0468033016603f40308343003e021401b87b9043e1ed409b874701b603cc3d887bb00b6098c2e387b70ec609bc0c081da806b0474046803300c2087c08e803300060234030803500bd00060958000806b040408e80030292008c046803301861ef400f80850242047c040815702f21ee404a84a7087a04ac21380018002011c064803506921d1a0abc08d0046020408e8003000a052401980c30f7a007c04280bd054e1ec40d8803b008e109421484130062122c02b8763048a09e43d940c3823a00cc08080030292008c04680b301fa0d0c00f80850f6a020418a82490e8e121c06d84570f62030c12640fd806604743df40f385c6007c13583d5031d023600288c1023a001403d86fe80b7000c011801f02920214051811d0202136c04b812b087a0ef420c874703c6023201fc023000a04740f581ed11821ee43d882a70f79008e0518023000a230436d4023800a2304051811d0d96052400280a30006040407e802305c60f5c01f88c10d5e02b40748153032e09ac35d86d70302077403886ce807f000c0118149000a028c08e81570162230436b805b0d7600fc07982230d9d) (q (ReplayFast.packedGroup 6 0x4001c003001e0034008800701d606740d08013008601c40054013878600fc0b5400d8022003c003802f001a06840ce803b081e0f0c1dd803110d60e3c1284011804a0b0c001c003001e07440d0400f800e00f400880c509c209d40e8800f004a001c00d802d030a02241ab818d014e1bac3a58749072e00e2008c0c509c20744457800f0a16009400d813101d6059403c83570dfe0064031400f818a009400381d1030a0d5c015878c8017001c0ac802508060a1405b4007908601ac201831906360cd400a83a503260ec4025801b119a001c004800b0536098400b829c80170e9420880090036008a003c411067e0c6418d8007075e005400580110472001c0058411067e0c6418d83af002a0e041aa841110ea003c07f8202801708e42088009067e006c11581fd04320d3c003835510ba0ec413b80ec800f006c2088009067e233418d8319000e012c19a8327002a002c11580b703fa00dc14d8870801700cc003c41100120cfc009831b0436002c0fe80068067104419f831906360cd400a83270096004c43a800f048e080c11c401180c221d2004c009046e00ca004c005001200d42ca400980660144201801b004a011400081cb0006030405f884303a20b440088209021a0624004835706c101160128051080600bc05b803700920d2c285884303a2013411c80cf03b20724417834d06e6014c02a8177033e0adc0ba804480ab08e40e4812280a708e401b8067018202fc168801104120c2c0b44049809200f2028c403004a014407580b680a3009420180010006074405380d500a90126181882505d2004402440418a06138c2e78040809f138c0b9814f0a0500b60d0802c808b0d4c04487970f960d6c04387c480831724280403d804a01b201cc28b0b2d00de1de8238806b074c2cd402d830a0d4a012c0a5098e000446680350bd200b41a5802b004900d64668842801b2334006802d108600aa012c27b0039003600d8025001a0c7a012c025119a17a401a840300a208e4421834b044e170400e4035808200ce03e8004805b0034016401f80060ba4201818b060621bc00f831c805b17a402c402b8bce183c0a78566804308fc308401d832a0a3c01840058806006c384801d0fe6001407480e70f6a00b43b54005803a001436880030fe200843a780d70aa1008600e800101820b3c05f800f104e1cbc0e587f5000a1b443f9801b0e1203ac44d876b0f06039c01980530af5007600d8709003a22f40928127016e1ed439780eb015a1dac0718520803b00d400d8021042208ac3f987a10e12039c3b580eb016e23341a58385003900863f987f50f42006c384802b0f6a12643978021006a039c3b5885d01d605843a782c30f0604b405287ec806b1e843fa802b0f6a126439781090fe600ec08887830686021401a834b070a04e4069403580361c2441288cd001e0b0c075830301a21dac09580f101b900ae3f987f500361c2407483d7006a01dc015872e806b0d2c1c281d104e616a2019c033008a000c037845101b900ce0988783020e02141a1853902b600040ce402d800202fc00880c105a2100c2708827000600b407580b901c2056c3fa872f008a1e0c083808502261164225806e805b001420186d080530a04027401984be0064165810b0e41008e156822a8027000c194801300520eac0118035045208bc02e803300530eac014808b05fe00f4176402981160eac176803901160bfc19e8029005a00dc04583ab05ae0b6415282ff048201f42978065111a05ea01cc08b07560b5c12082350052081201bc08b060601ca009c44700b6004c02f403380960b5c20782e5007200cc1208037005208a411c820a80e7029404f80b680cb027c050821100c901c61ac82c680df1fc43a788ad0da100e619e8038801301bc004870280df002404c4059894602940da4043833a010c0d040538032041c1ad404387d60eea015c0e905d5006e41e811b107a0744441802b00ea01740dd807b0b12006c106833910a6000441e8053108220d407682cf01a204cc07a838502ea01441ab80430ace016406c879880b303643c986c50f221d6c02c878e80db0ba4001840305bd01ae001832880cf03d404e401d803a0532020c02500810196057854080c3004c077405f8756022c011802902f5016e1d5808b06020bfc2974049875a0e940244059906208cc0eb847880af011c15c405580f60684033806508061bfa029c09b10a62104094404d819a04ea025c07f06690126202801505b9011e1be82b4807f0454270403d87ca0f7c202403b829600ec00f81410a9e04fc2a6403b8a9615dc0a58143003e15ca01cc2e5068e080201bc8c9063900d616b888f010600ce17282a280631e8c45c802e805b10141e083648053103c1e088c88047223c041401f803e05541c3802905a60dbc02681ad051a135c0e1401f805a21cc011801f1152004c2c9402d82aa0e1c1c28029803e1122011c02302aa0e1c1c283870325008e43980f906f6007e1c380f7009a21cc0aa8411003e046420183b305aa091c18d8219107a095c0e282ad04960ad4116806e803f045c439401d82a2156a00cc103020a0cca006c2ef1171002601a877b01c61c6a003c02d0469001600084c680071124000c00500320b9c0008003003a006408f883d0425000e00e80190012000c011801f0292) (ReplayFast.packedGroup 3 0xf80250006000420180b7077a001c00280d303361652002c001000602dc1de8239005e03ac003801b00d200ac0f3800503a205b40054003801a000400180090156074402b40098002001c00e838f0012006c13e808f0562100c0d4400383a2003c0008003035e001c015800106960164013813a801f000c000800702e1000e00380030472013c0024003801a003c000800307e6001c00480ab046e00ac0cf817504420d5a007c0010012003c02380aa801f00042e58027003606a4410400d8012006c201822e801709fc01080410a0605cc27181a3062611bc236853b09b212bc01486048003)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13414 : (runProg 6 (evenMask 217) (s13414,get4 s13414 0) p13414).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h34 h48 h76 h80 h82 h84 h86 h88 h100 h104 h106 h118
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u77 := (R u80 (R u79 Z742 79) 80)
  have u75 := (R u80 (R u79 Z743 79) 80)
  have u71 := (R u80 (R u79 Z744 79) 80)
  have u95 := (R u80 (R u79 Z745 79) 80)
  have u111 := (R u80 (R u79 Z746 79) 80)
  have u16 := (R u80 Z758 80)
  have u78 := (R u80 (R u79 (R u76 Z785 76) 79) 80)
  have u72 := (R u80 (R u79 (R u76 Z789 76) 79) 80)
  have u96 := (R u80 (R u79 (R u76 Z790 76) 79) 80)
  have u112 := (R u80 (R u79 (R u76 Z791 76) 79) 80)
  have u24 := (R u88 Z1182 88)
  have u87 := (R (R u88 (R (R (R Z1229 u72 72) u84 84) u86 86) 88) u96 96)
  have u120 := (R (R u88 (R (R (R Z1234 u72 72) u84 84) u86 86) 88) u96 96)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u23 := (R u87 Z1129 87)
  have u119 := (R u127 (R u120 (R u87 Z2841 87) 120) 127)
  have good : Claims4 f s13414 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z7759 u34 34),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1905,(R u127 Z3249 127),(R (R Z5768 u100 100) u106 106)⟩,⟨Z366,Z2244,Z3663,(R (R Z6543 u34 34) u104 104)⟩,⟨Z1288,(R u113 Z2623 113),(R (R (R Z4834 u48 48) u72 72) u112 112),(R Z6985 u104 104)⟩,⟨Z1510,(R u127 Z3045 127),(R Z5350 u86 86),(R Z7589 u34 34)⟩⟩,⟨⟨(R u1 Z40 1),Z1955,Z3327,(R (R (R Z5819 u48 48) u106 106) u112 112)⟩,⟨(R u76 Z607 76),Z2354,Z3729,Z6663⟩,⟨(R u82 Z1329 82),(R u49 Z2701 49),(R (R (R (R Z5084 u48 48) u78 78) u86 86) u112 112),(R Z7097 u34 34)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),Z3094,(R (R (R Z5404 u48 48) u86 86) u112 112),(R (R Z7645 u34 34) u104 104)⟩⟩,⟨⟨(R u65 Z118 65),Z2043,Z3417,(R Z5991 u34 34)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R u49 Z2510 49),Z3814,Z6812⟩,⟨Z1396,(R u49 Z2920 49),(R (R (R Z5161 u48 48) u78 78) u112 112),Z7332⟩,⟨(R Z1761 u100 100),(R u127 Z3153 127),(R (R Z5598 u96 96) u100 100),(R Z7696 u34 34)⟩⟩,⟨⟨Z247,Z2143,Z3561,Z6147⟩,⟨(R (R Z1074 u81 81) u86 86),(R u49 Z2543 49),Z3868,Z6875⟩,⟨Z1478,Z2978,(R (R Z5259 u84 84) u96 96),(R Z7432 u118 118)⟩,⟨Z1825,Z3213,(R Z5671 u100 100),(R Z7743 u34 34)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z7763 u34 34),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1922,(R u63 Z3268 63),(R (R Z5773 u100 100) u106 106)⟩,⟨(R u1 Z426 1),(R Z2263 u48 48),Z3690,(R Z6559 u34 34)⟩,⟨Z1304,(R u113 Z2636 113),(R (R Z4866 u72 72) u100 100),(R (R Z6994 u34 34) u104 104)⟩,⟨Z1514,(R u127 Z3056 127),(R Z5362 u86 86),(R (R Z7595 u34 34) u118 118)⟩⟩,⟨⟨(R u65 Z66 65),(R (R Z1971 u104 104) u118 118),Z3353,(R (R Z5834 u48 48) u112 112)⟩,⟨(R u76 Z611 76),Z2367,Z3765,(R Z6683 u118 118)⟩,⟨Z1337,(R u113 Z2743 113),(R Z5114 u78 78),(R Z7121 u104 104)⟩,⟨(R Z1628 u24 24),Z3109,(R Z5417 u86 86),(R Z7669 u104 104)⟩⟩,⟨⟨Z164,(R (R Z2056 u48 48) u56 56),Z3498,(R Z6023 u118 118)⟩,⟨Z925,(R u49 Z2518 49),Z3830,Z6824⟩,⟨Z1405,(R u113 Z2943 113),(R (R (R Z5189 u48 48) u78 78) u112 112),Z7348⟩,⟨Z1786,(R u127 Z3164 127),(R (R (R Z5613 u48 48) u100 100) u112 112),Z7726⟩⟩,⟨⟨Z267,Z2152,Z3602,(R Z6163 u118 118)⟩,⟨Z1096,(R u113 (R u82 Z2571 82) 113),Z3883,(R Z6894 u104 104)⟩,⟨(R (R Z1497 u77 77) u95 95),Z2989,(R (R Z5275 u84 84) u100 100),(R Z7445 u34 34)⟩,⟨Z1835,Z3222,(R (R Z5715 u96 96) u100 100),(R Z7747 u34 34)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z7767 u34 34),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1928,(R u127 (R u120 Z3295 120) 127),(R (R (R Z5785 u48 48) u100 100) u112 112)⟩,⟨Z478,Z2295,Z3696,Z6583⟩,⟨(R u82 Z1319 82),Z2656,(R (R (R Z4890 u48 48) u72 72) u112 112),(R Z6998 u34 34)⟩,⟨Z1518,Z3071,(R (R Z5372 u86 86) u96 96),Z7635⟩⟩,⟨⟨(R u65 Z70 65),Z1977,Z3373,(R (R (R Z5848 u48 48) u106 106) u112 112)⟩,⟨Z690,Z2382,Z3793,Z6726⟩,⟨Z1369,(R Z2775 u56 56),(R (R (R Z5138 u78 78) u96 96) u100 100),(R Z7131 u34 34)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z3117,(R (R (R Z5538 u48 48) u96 96) u112 112),(R Z7688 u34 34)⟩⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z2121,Z3519,Z6067⟩,⟨(R (R Z967 u81 81) u84 84),(R u113 Z2526 113),Z3847,(R (R Z6841 u34 34) u104 104)⟩,⟨(R u76 Z1423 76),(R u113 Z2953 113),(R (R (R (R Z5204 u48 48) u84 84) u86 86) u112 112),(R Z7359 u34 34)⟩,⟨Z1808,Z3177,(R Z5636 u106 106),(R Z7733 u34 34)⟩⟩,⟨⟨Z272,Z2218,Z3619,Z6407⟩,⟨Z1259,Z2594,(R Z4311 u86 86),(R Z6936 u34 34)⟩,⟨Z1502,Z3004,(R (R (R Z5308 u48 48) u84 84) u112 112),(R Z7449 u34 34)⟩,⟨Z1887,(R Z3228 u118 118),(R (R Z5736 u96 96) u106 106),(R (R Z7751 u34 34) u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1938,Z3320,Z5802⟩,⟨(R (R Z510 u78 78) u106 106),(R (R Z2344 u77 77) u111 111),Z3703,Z6611⟩,⟨(R u82 Z1323 82),(R u120 Z2678 120),(R (R (R Z5062 u78 78) u84 84) u96 96),Z7028⟩,⟨Z1526,Z3086,(R (R Z5381 u86 86) u100 100),Z7640⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R (R Z2028 u71 71) u104 104) u111 111) u119 119),Z3380,(R (R Z5864 u48 48) u112 112)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z2400 u78 78) u106 106) u112 112),Z3799,Z6774⟩,⟨(R (R Z1390 u75 75) u95 95),(R Z2779 u56 56),(R (R Z5148 u78 78) u100 100),(R (R Z7135 u34 34) u118 118)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z3122,(R (R Z5562 u48 48) u112 112),(R Z7692 u34 34)⟩⟩,⟨⟨(R u1 Z213 1),(R Z2134 u106 106),Z3555,(R Z6095 u118 118)⟩,⟨Z990,(R u113 Z2531 113),Z3860,(R Z6845 u34 34)⟩,⟨(R (R Z1442 u84 84) u96 96),Z2961,(R (R Z5237 u84 84) u100 100),(R Z7413 u34 34)⟩,⟨(R Z1815 u100 100),Z3197,(R (R Z5653 u96 96) u100 100),(R Z7737 u34 34)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R (R Z2238 u75 75) u111 111),Z3645,Z6499⟩,⟨Z1274,(R u49 Z2598 49),(R (R (R (R Z4780 u48 48) u72 72) u84 84) u112 112),(R Z6972 u34 34)⟩,⟨Z1506,(R Z3015 u106 106),(R (R Z5330 u86 86) u100 100),Z7480⟩,⟨Z1897,(R u63 Z3239 63),(R (R (R Z5749 u48 48) u96 96) u112 112),(R Z7755 u34 34)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z7760 u34 34),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1911,(R u127 Z3253 127),(R (R Z5769 u100 100) u106 106)⟩,⟨Z406,Z2245,Z3665,(R Z6547 u34 34)⟩,⟨Z1294,(R u113 Z2624 113),(R (R (R (R Z4855 u48 48) u72 72) u96 96) u112 112),Z6991⟩,⟨Z1511,(R u127 Z3049 127),(R (R Z5352 u86 86) u96 96),(R (R Z7590 u34 34) u104 104)⟩⟩,⟨⟨(R u65 Z62 65),Z1957,Z3328,(R (R Z5824 u48 48) u112 112)⟩,⟨(R u80 (R u76 Z608 76) 80),Z2356,Z3745,(R Z6667 u118 118)⟩,⟨(R u82 Z1331 82),(R u49 Z2706 49),(R (R Z5104 u78 78) u96 96),(R Z7100 u104 104)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z3096,(R (R (R Z5408 u48 48) u86 86) u112 112),(R Z7647 u34 34)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z2051 u48 48) u56 56),Z3418,Z5995⟩,⟨(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R u49 Z2512 49),Z3816,Z6817⟩,⟨Z1399,(R u49 Z2921 49),(R (R Z5177 u78 78) u106 106),(R Z7333 u34 34)⟩,⟨(R (R Z1762 u100 100) u106 106),(R u127 Z3154 127),(R Z5599 u96 96),(R Z7714 u104 104)⟩⟩,⟨⟨Z261,Z2146,Z3575,Z6151⟩,⟨Z1084,(R u49 Z2546 49),Z3874,(R Z6876 u118 118)⟩,⟨Z1482,Z2981,(R (R (R (R Z5264 u48 48) u84 84) u96 96) u112 112),(R Z7434 u34 34)⟩,⟨Z1826,Z3215,(R (R Z5694 u48 48) u112 112),(R Z7744 u34 34)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z7764 u34 34) u118 118),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1923,(R u63 Z3271 63),(R (R (R Z5775 u48 48) u100 100) u112 112)⟩,⟨(R u65 Z440 65),(R (R Z2267 u12 12) u48 48),Z3691,(R (R Z6563 u34 34) u118 118)⟩,⟨Z1307,(R Z2645 u119 119),(R (R (R Z4872 u48 48) u72 72) u112 112),(R Z6995 u34 34)⟩,⟨Z1515,(R u127 Z3057 127),(R (R (R Z5363 u86 86) u96 96) u100 100),(R Z7596 u34 34)⟩⟩,⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z1973 u104 104) u118 118),Z3357,(R Z5838 u106 106)⟩,⟨(R u76 (R Z615 u75 75) 76),Z2368,Z3767,Z6691⟩,⟨Z1341,(R u113 Z2744 113),(R (R Z5128 u78 78) u100 100),(R Z7128 u34 34)⟩,⟨(R Z1629 u16 16),Z3111,(R Z5521 u96 96),(R (R Z7671 u104 104) u118 118)⟩⟩,⟨⟨(R Z165 u12 12),Z2104,Z3500,Z6031⟩,⟨(R Z940 u23 23),(R u49 Z2519 49),Z3842,(R Z6829 u34 34)⟩,⟨Z1407,(R u113 Z2946 113),(R (R Z5194 u84 84) u86 86),Z7352⟩,⟨Z1788,(R u127 Z3165 127),(R Z5615 u100 100),Z7729⟩⟩,⟨⟨Z268,Z2155,Z3613,(R Z6255 u34 34)⟩,⟨(R u88 (R u87 Z1156 87) 88),(R u113 Z2575 113),Z3884,Z6921⟩,⟨(R (R Z1499 u77 77) u95 95),Z2990,(R Z5283 u84 84),(R (R Z7446 u34 34) u104 104)⟩,⟨Z1836,(R Z3224 u118 118),(R (R Z5716 u96 96) u100 100),(R (R Z7748 u34 34) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7768 u34 34) u118 118),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1932,Z3317,(R Z5788 u100 100)⟩,⟨(R Z480 u12 12),Z2326,Z3697,Z6587⟩,⟨Z1320,Z2667,(R (R (R Z4894 u48 48) u72 72) u112 112),(R (R Z6999 u34 34) u118 118)⟩,⟨Z1519,Z3074,(R (R Z5373 u86 86) u100 100),(R Z7636 u104 104)⟩⟩,⟨⟨(R u82 (R u65 Z71 65) 82),Z1978,Z3375,(R (R Z5853 u48 48) u112 112)⟩,⟨Z691,(R (R (R Z2396 u78 78) u106 106) u112 112),Z3794,Z6735⟩,⟨Z1382,(R Z2776 u56 56),(R (R Z5139 u78 78) u96 96),(R Z7132 u34 34)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z3119,(R Z5541 u96 96),(R Z7689 u34 34)⟩⟩,⟨⟨Z194,(R Z2130 u106 106),Z3521,Z6083⟩,⟨Z978,(R u113 Z2527 113),Z3848,(R Z6842 u34 34)⟩,⟨Z1424,(R u113 Z2955 113),(R (R Z5206 u84 84) u86 86),(R (R Z7360 u34 34) u118 118)⟩,⟨(R Z1812 u100 100),Z3182,(R (R Z5639 u48 48) u112 112),(R (R Z7734 u34 34) u104 104)⟩⟩,⟨⟨Z273,Z2223,Z3620,(R Z6411 u34 34)⟩,⟨Z1260,(R u49 Z2595 49),(R (R Z4680 u48 48) u112 112),Z6945⟩,⟨Z1503,(R Z3012 u106 106),(R Z5327 u86 86),(R Z7450 u34 34)⟩,⟨Z1892,(R Z3229 u118 118),(R (R (R Z5739 u48 48) u96 96) u112 112),(R (R (R Z7752 u34 34) u104 104) u118 118)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z1939,Z3321,(R (R Z5803 u48 48) u112 112)⟩,⟨(R u80 (R u76 Z602 76) 80),(R (R Z2345 u77 77) u111 111),Z3725,(R Z6623 u118 118)⟩,⟨Z1324,(R u120 Z2684 120),(R (R Z5072 u78 78) u84 84),(R Z7036 u118 118)⟩,⟨Z1533,Z3087,(R (R (R Z5386 u48 48) u86 86) u112 112),(R Z7641 u118 118)⟩⟩,⟨⟨(R u1 Z92 1),Z2031,Z3412,(R (R Z5865 u48 48) u112 112)⟩,⟨(R u49 (R u1 Z830 1) 49),(R u63 (R u15 Z2417 15) 63),Z3810,(R Z6783 u34 34)⟩,⟨(R (R Z1392 u75 75) u95 95),(R u63 Z2823 63),(R (R (R (R Z5153 u48 48) u78 78) u100 100) u112 112),(R Z7136 u34 34)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z3123,(R (R Z5573 u48 48) u112 112),(R Z7693 u34 34)⟩⟩,⟨⟨(R u65 Z226 65),Z2139,Z3557,Z6127⟩,⟨Z1031,(R u113 Z2534 113),Z3861,(R (R Z6846 u34 34) u118 118)⟩,⟨Z1447,Z2965,(R Z5238 u84 84),Z7423⟩,⟨Z1817,Z3200,(R Z5654 u96 96),(R Z7738 u34 34)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),(R (R Z2240 u75 75) u111 111),Z3647,Z6519⟩,⟨(R Z1285 u81 81),(R u49 Z2610 49),(R (R (R Z4789 u72 72) u86 86) u100 100),Z6977⟩,⟨Z1507,(R Z3016 u106 106),(R (R (R Z5336 u48 48) u86 86) u112 112),(R Z7488 u118 118)⟩,⟨Z1899,(R u63 Z3242 63),(R (R (R Z5757 u48 48) u100 100) u112 112),(R Z7756 u34 34)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z7761 u34 34) u118 118),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1918,(R u127 (R (R (R Z3263 u95 95) u111 111) u119 119) 127),(R (R (R (R Z5770 u48 48) u100 100) u106 106) u112 112)⟩,⟨(R u1 Z414 1),Z2250,Z3670,(R Z6551 u34 34)⟩,⟨Z1295,(R u113 Z2634 113),(R (R Z4859 u72 72) u100 100),(R Z6992 u34 34)⟩,⟨Z1512,(R u127 Z3050 127),(R (R Z5353 u86 86) u100 100),(R Z7593 u34 34)⟩⟩,⟨⟨(R u82 (R u65 Z64 65) 82),Z1959,Z3351,(R (R Z5828 u48 48) u112 112)⟩,⟨(R u80 (R u76 Z609 76) 80),Z2357,Z3746,Z6675⟩,⟨(R u82 Z1332 82),(R u49 Z2707 49),(R (R Z5105 u78 78) u100 100),Z7103⟩,⟨(R u63 (R u15 Z1569 15) 63),Z3105,(R (R (R Z5413 u48 48) u86 86) u112 112),(R Z7649 u34 34)⟩⟩,⟨⟨Z141,(R Z2052 u48 48),Z3420,Z6011⟩,⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R u49 Z2514 49),Z3817,Z6818⟩,⟨Z1401,(R u49 Z2932 49),(R (R (R Z5179 u48 48) u78 78) u112 112),Z7338⟩,⟨(R Z1763 u106 106),(R u127 Z3162 127),(R (R Z5601 u96 96) u106 106),Z7719⟩⟩,⟨⟨Z262,Z2148,Z3598,Z6155⟩,⟨Z1085,(R u113 Z2569 113),Z3875,Z6888⟩,⟨(R Z1495 u95 95),Z2984,(R (R Z5267 u84 84) u96 96),Z7443⟩,⟨Z1827,Z3216,(R (R Z5704 u48 48) u112 112),(R Z7745 u34 34)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z7765 u34 34),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1924,(R u127 Z3291 127),(R (R (R Z5779 u48 48) u100 100) u112 112)⟩,⟨(R u65 Z441 65),(R u76 Z2278 76),Z3692,(R Z6567 u34 34)⟩,⟨Z1315,Z2647,(R (R (R Z4879 u48 48) u72 72) u112 112),(R Z6996 u34 34)⟩,⟨Z1516,(R u127 Z3062 127),(R (R Z5364 u86 86) u96 96),(R Z7633 u34 34)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1975 u118 118),Z3359,(R (R (R Z5839 u48 48) u106 106) u112 112)⟩,⟨Z688,(R Z2369 u48 48),Z3774,(R Z6695 u118 118)⟩,⟨Z1343,(R u113 Z2745 113),(R Z5129 u78 78),(R Z7129 u34 34)⟩,⟨(R (R Z1630 u16 16) u24 24),Z3114,Z5531,Z7679⟩⟩,⟨⟨(R Z166 u12 12),Z2108,Z3506,Z6059⟩,⟨(R u87 Z960 87),(R u49 Z2524 49),Z3843,(R Z6839 u34 34)⟩,⟨Z1409,(R u113 Z2947 113),(R (R Z5195 u84 84) u86 86),(R Z7354 u34 34)⟩,⟨Z1789,(R u127 Z3166 127),Z5623,Z7731⟩⟩,⟨⟨Z269,Z2189,Z3615,(R Z6311 u34 34)⟩,⟨(R (R (R u87 (R Z1181 u71 71) 87) u95 95) u119 119),(R u113 (R u82 Z2576 82) 113),(R (R Z4191 u84 84) u86 86),(R Z6922 u34 34)⟩,⟨Z1500,Z2998,(R (R (R Z5288 u48 48) u84 84) u112 112),(R Z7447 u34 34)⟩,⟨Z1837,(R Z3225 u118 118),(R Z5723 u96 96),(R (R Z7749 u34 34) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z7846 u118 118),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1933,Z3318,(R (R Z5792 u48 48) u112 112)⟩,⟨(R Z483 u12 12),Z2329,Z3699,(R Z6595 u118 118)⟩,⟨Z1321,(R Z2668 u56 56),(R (R (R Z4899 u48 48) u72 72) u112 112),(R Z7000 u34 34)⟩,⟨Z1520,Z3082,(R (R (R (R Z5378 u48 48) u86 86) u100 100) u112 112),Z7638⟩⟩,⟨⟨Z88,(R (R (R Z2024 u104 104) u111 111) u119 119),Z3376,(R (R Z5858 u48 48) u112 112)⟩,⟨(R Z694 u16 16),(R (R (R Z2397 u78 78) u106 106) u112 112),Z3795,(R Z6738 u34 34)⟩,⟨(R (R Z1388 u75 75) u95 95),(R Z2777 u56 56),(R (R (R (R Z5144 u48 48) u78 78) u96 96) u112 112),(R Z7133 u34 34)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z3120,(R (R Z5544 u100 100) u106 106),(R (R Z7690 u34 34) u104 104)⟩⟩,⟨⟨(R u1 Z200 1),(R Z2131 u106 106),Z3522,Z6087⟩,⟨Z979,(R u113 Z2528 113),Z3849,(R Z6843 u34 34)⟩,⟨(R u76 Z1430 76),(R u113 Z2956 113),(R (R Z5207 u84 84) u86 86),(R Z7361 u34 34)⟩,⟨(R Z1813 u100 100),Z3194,(R (R Z5643 u48 48) u112 112),(R Z7735 u34 34)⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),Z2229,Z3642,(R Z6455 u34 34)⟩,⟨Z1262,(R u49 Z2596 49),(R (R (R Z4758 u72 72) u78 78) u100 100),(R Z6961 u34 34)⟩,⟨Z1504,Z3013,(R Z5328 u86 86),(R (R Z7451 u34 34) u118 118)⟩,⟨Z1893,(R u63 Z3235 63),(R (R (R Z5743 u48 48) u96 96) u112 112),(R (R Z7753 u34 34) u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1940,Z3323,(R (R Z5807 u48 48) u112 112)⟩,⟨(R u80 (R u76 Z604 76) 80),(R (R Z2347 u77 77) u111 111),Z3726,Z6655⟩,⟨(R u82 Z1325 82),(R (R Z2697 u84 84) u100 100),(R (R (R Z5078 u78 78) u86 86) u100 100),(R Z7072 u34 34)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),Z3091,(R (R (R (R Z5399 u48 48) u86 86) u106 106) u112 112),Z7642⟩⟩,⟨⟨(R u1 Z104 1),Z2034,Z3413,Z5959⟩,⟨(R u49 (R u1 Z831 1) 49),(R u63 (R u15 Z2420 15) 63),Z3811,Z6788⟩,⟨Z1394,(R u120 (R u88 Z2903 88) 120),(R (R Z5155 u78 78) u100 100),(R Z7154 u104 104)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R u127 Z3151 127),(R (R Z5582 u48 48) u112 112),(R Z7694 u34 34)⟩⟩,⟨⟨(R u65 Z227 65),Z2140,Z3559,(R Z6131 u34 34)⟩,⟨(R Z1046 u23 23),(R u113 (R Z2540 u81 81) 113),Z3864,(R Z6847 u34 34)⟩,⟨Z1452,Z2968,(R (R (R Z5243 u48 48) u84 84) u112 112),(R Z7424 u34 34)⟩,⟨Z1823,Z3209,(R (R (R Z5659 u48 48) u96 96) u112 112),(R (R Z7739 u34 34) u118 118)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z2241 u75 75) u111 111),Z3651,(R Z6535 u34 34)⟩,⟨(R Z1286 u81 81),Z2619,(R (R (R (R Z4795 u48 48) u72 72) u86 86) u112 112),(R Z6980 u118 118)⟩,⟨Z1508,(R Z3017 u106 106),(R Z5339 u86 86),(R Z7578 u34 34)⟩,⟨Z1900,(R u63 Z3247 63),(R Z5760 u100 100),(R (R Z7757 u34 34) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z7762 u34 34),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1920,(R u63 Z3265 63),(R (R Z5772 u100 100) u106 106)⟩,⟨(R u1 Z415 1),Z2256,Z3689,(R Z6555 u34 34)⟩,⟨Z1298,(R u113 Z2635 113),(R (R (R (R Z4864 u48 48) u72 72) u100 100) u112 112),(R Z6993 u34 34)⟩,⟨Z1513,(R u127 Z3051 127),(R Z5354 u86 86),(R Z7594 u34 34)⟩⟩,⟨⟨(R u65 Z65 65),Z1968,Z3352,(R (R Z5833 u48 48) u112 112)⟩,⟨(R u80 (R u76 Z610 76) 80),Z2358,Z3756,Z6679⟩,⟨(R u82 Z1334 82),(R u49 Z2719 49),(R (R (R Z5111 u48 48) u78 78) u112 112),(R Z7118 u34 34)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z3106,(R (R (R Z5414 u48 48) u86 86) u112 112),(R (R Z7650 u34 34) u118 118)⟩⟩,⟨⟨(R Z163 u12 12),(R Z2053 u56 56),Z3458,Z6019⟩,⟨(R (R u82 (R Z915 u81 81) 82) u86 86),(R u49 Z2515 49),Z3823,(R Z6819 u34 34)⟩,⟨Z1403,(R u113 Z2940 113),(R (R (R Z5183 u48 48) u78 78) u112 112),(R Z7343 u34 34)⟩,⟨Z1765,(R u127 Z3163 127),(R (R (R Z5604 u48 48) u96 96) u112 112),Z7724⟩⟩,⟨⟨Z263,Z2149,Z3601,Z6159⟩,⟨Z1086,(R u113 Z2570 113),Z3879,(R Z6891 u34 34)⟩,⟨(R (R Z1496 u77 77) u95 95),Z2987,(R (R (R (R Z5273 u48 48) u84 84) u100 100) u112 112),(R Z7444 u34 34)⟩,⟨Z1828,Z3219,(R (R (R (R Z5713 u48 48) u96 96) u100 100) u112 112),(R (R Z7746 u34 34) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7766 u34 34) u118 118),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1927,(R u127 (R u120 Z3292 120) 127),(R (R (R Z5784 u48 48) u100 100) u112 112)⟩,⟨(R u65 Z452 65),(R (R (R Z2289 u100 100) u106 106) u112 112),Z3694,Z6571⟩,⟨(R u82 Z1316 82),Z2655,(R (R (R (R Z4885 u48 48) u72 72) u106 106) u112 112),(R Z6997 u34 34)⟩,⟨Z1517,(R u127 Z3063 127),(R (R Z5371 u86 86) u96 96),Z7634⟩⟩,⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z1976 u104 104) u118 118),Z3372,(R (R (R Z5843 u48 48) u106 106) u112 112)⟩,⟨Z689,(R Z2372 u48 48),Z3789,(R Z6721 u34 34)⟩,⟨Z1366,(R Z2774 u56 56),(R (R (R Z5134 u48 48) u78 78) u112 112),(R (R Z7130 u34 34) u104 104)⟩,⟨(R (R Z1631 u16 16) u24 24),Z3115,(R Z5533 u96 96),(R Z7680 u118 118)⟩⟩,⟨⟨(R Z167 u12 12),Z2109,Z3517,(R Z6063 u34 34)⟩,⟨(R u87 Z961 87),(R u113 Z2525 113),Z3845,(R Z6840 u34 34)⟩,⟨Z1412,(R u113 Z2952 113),(R (R (R Z5197 u84 84) u86 86) u96 96),(R (R Z7355 u34 34) u104 104)⟩,⟨Z1791,Z3175,(R (R Z5628 u48 48) u112 112),(R Z7732 u118 118)⟩⟩,⟨⟨Z270,Z2217,Z3616,(R Z6343 u118 118)⟩,⟨Z1236,(R u113 (R u82 Z2577 82) 113),(R Z4309 u86 86),Z6934⟩,⟨Z1501,Z3002,(R (R (R Z5303 u48 48) u84 84) u112 112),(R Z7448 u34 34)⟩,⟨Z1838,(R Z3227 u118 118),(R (R (R Z5728 u48 48) u96 96) u112 112),(R (R Z7750 u34 34) u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1934,Z3319,(R (R (R Z5798 u48 48) u106 106) u112 112)⟩,⟨Z484,Z2338,Z3701,Z6607⟩,⟨(R u82 Z1322 82),(R Z2670 u56 56),(R (R (R Z4900 u48 48) u72 72) u112 112),(R Z7018 u104 104)⟩,⟨Z1525,Z3085,(R (R Z5380 u86 86) u100 100),Z7639⟩⟩,⟨⟨(R u1 Z90 1),(R (R (R (R Z2027 u71 71) u104 104) u111 111) u119 119),Z3378,(R (R Z5859 u48 48) u112 112)⟩,⟨(R u15 Z734 15),(R (R Z2398 u78 78) u112 112),Z3797,(R Z6769 u34 34)⟩,⟨(R Z1389 u95 95),Z2778,(R (R Z5147 u78 78) u96 96),(R Z7134 u34 34)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z3121,(R Z5550 u100 100),(R Z7691 u34 34)⟩⟩,⟨⟨(R u1 Z201 1),(R Z2133 u106 106),Z3553,Z6091⟩,⟨Z980,(R u113 Z2530 113),Z3854,(R Z6844 u34 34)⟩,⟨(R u76 Z1436 76),(R u113 Z2958 113),(R Z5226 u84 84),Z7389⟩,⟨(R Z1814 u100 100),Z3195,(R (R Z5648 u48 48) u112 112),(R Z7736 u34 34)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z2237 u75 75) u111 111),Z3644,(R Z6495 u34 34)⟩,⟨Z1265,(R u49 Z2597 49),(R (R (R Z4774 u72 72) u84 84) u100 100),Z6971⟩,⟨Z1505,(R Z3014 u106 106),(R (R Z5329 u86 86) u96 96),(R Z7452 u34 34)⟩,⟨Z1894,(R u63 Z3237 63),(R (R (R Z5748 u48 48) u96 96) u112 112),(R Z7754 u34 34)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1944,Z3324,(R (R Z5813 u48 48) u112 112)⟩,⟨(R u76 Z606 76),Z2348,Z3727,Z6659⟩,⟨(R u82 Z1328 82),Z2700,(R (R Z5079 u78 78) u86 86),Z7074⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),Z3093,(R (R Z5402 u86 86) u106 106),(R Z7643 u34 34)⟩⟩,⟨⟨(R u65 Z117 65),Z2037,Z3415,Z5987⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R u63 (R u15 Z2421 15) 63),Z3813,(R Z6808 u34 34)⟩,⟨Z1395,(R u120 (R (R (R Z2906 u104 104) u118 118) u119 119) 120),(R (R Z5156 u78 78) u100 100),(R Z7322 u34 34)⟩,⟨(R (R Z1759 u100 100) u106 106),(R u127 Z3152 127),(R (R Z5583 u48 48) u112 112),(R (R Z7695 u34 34) u118 118)⟩⟩,⟨⟨(R u65 Z239 65),Z2142,Z3560,Z6135⟩,⟨Z1048,(R u49 Z2542 49),Z3866,Z6873⟩,⟨Z1454,Z2977,(R (R (R Z5258 u84 84) u96 96) u100 100),Z7429⟩,⟨Z1824,Z3210,(R Z5662 u96 96),(R (R Z7741 u34 34) u104 104)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),Z2242,Z3661,(R Z6539 u34 34)⟩,⟨(R Z1287 u81 81),(R u113 Z2622 113),(R (R Z4816 u72 72) u100 100),(R Z6982 u34 34)⟩,⟨Z1509,(R u63 Z3025 63),(R (R Z5341 u86 86) u96 96),(R Z7588 u34 34)⟩,⟨Z1901,(R u127 Z3248 127),(R (R (R Z5764 u48 48) u100 100) u112 112),(R Z7758 u34 34)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13414 ok13414)
