import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1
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
private def s36151 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8658034753) (lf 990868890009763852) (lf 57349)) (node (lf 1564823) (lf 927848737299611694) (lf 8560199075189475590194) (lf 1564823)) (node (lf 14295801989) (lf 1135002771931103278) (lf 14295801989) (lf 14295801989)) (node (lf 7047274567) (lf 105015977410596) (lf 7047274567) (lf 7047274567))) (node (node (lf 1122439) (lf 3424553) (lf 8707610881700160389140) (lf 1122439)) (node (lf 7046897673) (lf 117653516156963) (lf 7046897673) (lf 7046897673)) (node (lf 43435743043599) (lf 1135012667535753280) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584211051) (lf 129749620613168) (lf 7584211051) (lf 7584211051))) (node (node (lf 720655664502898824) (lf 3342675) (lf 990893079265738788) (lf 720655664502898824)) (node (lf 12416606357) (lf 7600842263873569800208) (lf 12416606357) (lf 12416606357)) (node (lf 7986667591) (lf 8265123242996786741326) (lf 7986667591) (lf 7986667591)) (node (lf 16443662549) (lf 1062972121162809418) (lf 16443662549) (lf 16443662549))) (node (node (lf 6107144219) (lf 3383707) (lf 8560199068592405823526) (lf 6107144219)) (node (lf 1548349) (lf 837755297698627612) (lf 1548349) (lf 1548349)) (node (lf 1008927827197329564) (lf 1062924286098661384) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 16846119099) (lf 7453232278088559411208) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1204359) (lf 3187075) (lf 1098955282677366796) (lf 1204359)) (node (lf 1319057) (lf 116561320263734) (lf 8117513249515194957880) (lf 1319057)) (node (lf 8486466157489704943750) (lf 9298239972726016966702) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642341) (lf 127556167467044) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13624369291) (lf 3424567) (lf 7305757411287486660628) (lf 13624369291)) (node (lf 12684976269) (lf 1008919577168183374) (lf 12684976269) (lf 12684976269)) (node (lf 16174932113) (lf 9298122889031309770816) (lf 16174932113) (lf 16174932113)) (node (lf 8855513644349823500462) (lf 882810542673657912) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161240211) (lf 3318163) (lf 1062957271447273508) (lf 14161240211)) (node (lf 31339772796967) (lf 7600923328666862616592) (lf 31339772796967) (lf 31339772796967)) (node (lf 1794139) (lf 1135030265627770976) (lf 1794139) (lf 1794139)) (node (lf 8121147447) (lf 1062972122370768988) (lf 8121147447) (lf 8121147447))) (node (node (lf 51129237069837) (lf 878307490117713936) (lf 828760191729549360) (lf 51129237069837)) (node (lf 1581245) (lf 963856087936237596) (lf 1581245) (lf 1581245)) (node (lf 17248821469) (lf 909832137485139980) (lf 17248821469) (lf 17248821469)) (node (lf 139105067245805) (lf 6936777487219280986120) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 2483200005) (lf 3244301) (lf 7748515293456293724172) (lf 2483200005)) (node (lf 6912598055) (lf 981886984287633466) (lf 8707773033276978577468) (lf 6912598055)) (node (lf 58829979623499) (lf 1117009268035223606) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449960491) (lf 1044940128051331110) (lf 7449960491) (lf 7449960491))) (node (node (lf 9731940485) (lf 3547567) (lf 882796790993436708) (lf 9731940485)) (node (lf 96218744414351) (lf 1008923977362178134) (lf 96218744414351) (lf 96218744414351)) (node (lf 133605092925651) (lf 1135020364117164108) (lf 133605092925651) (lf 133605092925651)) (node (lf 17248952557) (lf 909834883244310596) (lf 17248952557) (lf 17248952557))) (node (node (lf 14295474325) (lf 3178861) (lf 1099005860212703268) (lf 14295474325)) (node (lf 9076653869361651925142) (lf 7896134284241535614992) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120410684874907) (lf 9298276029010826690656) (lf 120410684874907) (lf 120410684874907)) (node (lf 8658034805) (lf 7453115184498247565320) (lf 8658034805) (lf 8658034805))) (node (node (lf 121508719730843) (lf 1134996725959720976) (lf 909830483788398640) (lf 121508719730843)) (node (lf 1564855) (lf 1080980469271363612) (lf 1564855) (lf 1564855)) (node (lf 1990885) (lf 81370236190740) (lf 1990885) (lf 1990885)) (node (lf 9335178535360133824700) (lf 8117414143935113560072) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4765048839) (lf 3375389) (lf 8707908114877520871436) (lf 4765048839)) (node (lf 7046750245) (lf 963877535526600768) (lf 9002920942854914785348) (lf 7046750245)) (node (lf 8634058124478159274122) (lf 1116994970222952506) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930661) (lf 107758515421232) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13892706439) (lf 3293515) (lf 115454224236580) (lf 13892706439)) (node (lf 7583703057) (lf 1117024659922944112) (lf 7583703057) (lf 7583703057)) (node (lf 117112149942421) (lf 1117015860944044108) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846315699) (lf 945864779774967878) (lf 16846315699) (lf 16846315699))) (node (node (lf 14429905047) (lf 3228021) (lf 6936777503711955402790) (lf 14429905047)) (node (lf 16711688377) (lf 9150593946049359642640) (lf 16711688377) (lf 16711688377)) (node (lf 68725718491165) (lf 122604673695752) (lf 68725718491165) (lf 68725718491165)) (node (lf 1153058410180968632) (lf 74770012209160) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 270351) (lf 1008892084880695324) (lf 1062970465587003440) (lf 270351)) (node (lf 1597507) (lf 954865387261345838) (lf 1597507) (lf 1597507)) (node (lf 7047258181) (lf 1044916484390510612) (lf 7047258181) (lf 7047258181)) (node (lf 2056431) (lf 8707854069482969071624) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 548869) (lf 17249050873) (lf 747674507178983436) (lf 548869)) (node (lf 8191210140627507527822) (lf 1008901984982138926) (lf 8560280139982768406578) (lf 8191210140627507527822)) (node (lf 47834057990151) (lf 963886880167477294) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040927463) (lf 122608700391460) (lf 16040927463) (lf 16040927463))) (node (node (lf 1138699) (lf 3260715) (lf 882786895388868628) (lf 1138699)) (node (lf 1400875) (lf 119859854393420) (lf 1400875) (lf 1400875)) (node (lf 12322920488879339913230) (lf 8855365002464456196160) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7449960527) (lf 860288695843356722) (lf 7449960527) (lf 7449960527))) (node (node (lf 5570207763) (lf 3277145) (lf 882808885621522468) (lf 5570207763)) (node (lf 16443138197) (lf 8264925050528321617936) (lf 16443138197) (lf 16443138197)) (node (lf 118211661586583) (lf 9150593980134220103758) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641205973) (lf 1004423677276291154) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10537361547) (lf 95668450910254) (lf 8707908129171172032550) (lf 10537361547)) (node (lf 68723839311901) (lf 9150422815860589019164) (lf 68723839311901) (lf 68723839311901)) (node (lf 1135030266232471708) (lf 666609717040283660) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 68727732084797) (lf 801715503818473480) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 1335435) (lf 3260675) (lf 8117396131735627300876) (lf 1335435)) (node (lf 15101075617) (lf 1008913531129298998) (lf 9003056044246666379320) (lf 15101075617)) (node (lf 1908935) (lf 954865387798216758) (lf 1908935) (lf 1908935)) (node (lf 136905372803303) (lf 129749620613156) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 15944059559947) (lf 3391803) (lf 7453367392674450538516) (lf 15944059559947)) (node (lf 12617859212) (lf 1135020366734786638) (lf 12617859212) (lf 12617859212)) (node (lf 16175079569) (lf 9298140903429819285568) (lf 16175079569) (lf 16175079569)) (node (lf 62129722695729) (lf 1004413779926663224) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1243008891726479364) (lf 3473761) (lf 1044943972181000228) (lf 1243008891726479364)) (node (lf 65424633159703) (lf 8265006115321614434320) (lf 65424633159703) (lf 65424633159703)) (node (lf 67626072694859) (lf 8265123247394833252438) (lf 67626072694859) (lf 67626072694859)) (node (lf 16712130791) (lf 1062977070374420584) (lf 16712130791) (lf 16712130791))) (node (node (lf 51129237020685) (lf 927848735286345744) (lf 990889780730806320) (lf 51129237020685)) (node (lf 16980123837) (lf 1116978477548535836) (lf 16980123837) (lf 16980123837)) (node (lf 876645) (lf 1044912086343999500) (lf 876645) (lf 876645)) (node (lf 141304224719085) (lf 7748434226463977652232) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 10000343173) (lf 3375377) (lf 9002893890470824935436) (lf 10000343173)) (node (lf 100617059360903) (lf 1080966176089964602) (lf 9002956967253887303740) (lf 100617059360903)) (node (lf 99739700883462732043010058) (lf 954868686601584698) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16846266603) (lf 1004400584847409194) (lf 16846266603) (lf 16846266603))) (node (node (lf 1171471) (lf 3260741) (lf 1044926379994693668) (lf 1171471)) (node (lf 1071961176664260774) (lf 1008926174237950042) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 133604958691475) (lf 131955623329868) (lf 133604958691475) (lf 133604958691475)) (node (lf 7986913395) (lf 1004418178778546244) (lf 7986913395) (lf 7986913395))) (node (node (lf 10537312389) (lf 3309933) (lf 7453250308979743342630) (lf 10537312389)) (node (lf 4362543159) (lf 9298086833846011674640) (lf 4362543159) (lf 4362543159)) (node (lf 9224371956933029609626) (lf 630578720997998600) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8121032761) (lf 8707493781512778776584) (lf 8121032761) (lf 8121032761))) (node (node (lf 121508719763613) (lf 878301993364799516) (lf 909834881834975280) (lf 121508719763613)) (node (lf 35738222010401) (lf 8265105201110486532124) (lf 35738222010401) (lf 35738222010401)) (node (lf 1990887) (lf 828743701672427540) (lf 1990887) (lf 1990887)) (node (lf 1056863) (lf 8560172030501967134728) (lf 1056863) (lf 1056863)))) (node (node (node (lf 13355786375) (lf 3522845) (lf 801722100888141844) (lf 13355786375)) (node (lf 3825524745) (lf 1008913531800387648) (lf 8560280149878373056580) (lf 3825524745)) (node (lf 59929625469003) (lf 1117009268303659066) (lf 59929625469003) (lf 59929625469003)) (node (lf 13429788193594314408036) (lf 122608834625584) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 18143082815497) (lf 3457357) (lf 134148203610148) (lf 18143082815497)) (node (lf 63225878470707) (lf 1135043458626453624) (lf 63225878470707) (lf 63225878470707)) (node (lf 134705007206549) (lf 1135043453861691468) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727597867123) (lf 1044943972181000255) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10805747849) (lf 3252619) (lf 8560118003799113007142) (lf 10805747849)) (node (lf 67624059232299) (lf 9298275985030361579536) (lf 67624059232299) (lf 67624059232299)) (node (lf 12839492372788972978204) (lf 1004410478170505224) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 8389615675) (lf 882780298319003656) (lf 8389615675) (lf 8389615675))) (node (node (lf 778255) (lf 1080971123422527516) (lf 1099008059235991600) (lf 778255)) (node (lf 680003) (lf 7896071250339426730030) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 1099000914557960212) (lf 7315693605) (lf 7315693605)) (node (lf 2023647) (lf 666609713886167052) (lf 2023647) (lf 2023647))))) (node (node (node (node (lf 286739) (lf 17249018097) (lf 846753699786522636) (lf 286739)) (node (lf 6509830173) (lf 1116988376039227438) (lf 8560136028093227171896) (lf 6509830173)) (node (lf 12027736550504384708614) (lf 1117009267498352686) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911047) (lf 111063492804644) (lf 16040911047) (lf 16040911047))) (node (node (lf 5033517067) (lf 3457327) (lf 1044916484390125588) (lf 5033517067)) (node (lf 10994736881380117200906) (lf 131954482479180) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16040714439) (lf 981901279884951616) (lf 16040714439) (lf 16040714439)) (node (lf 16175194343) (lf 1004411580500721714) (lf 16175194343) (lf 16175194343))) (node (node (lf 82814444134824463330082835) (lf 3440987) (lf 1044938474622779428) (lf 82814444134824463330082835)) (node (lf 16443220117) (lf 7084369458605781860368) (lf 16443220117) (lf 16443220117)) (node (lf 1108007568553951382) (lf 1117010369560117334) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980549861) (lf 1062972121699680338) (lf 16980549861) (lf 16980549861))) (node (node (lf 14698111123) (lf 878287698908119056) (lf 990885382684278826) (lf 14698111123)) (node (lf 12953559227) (lf 954868684588318748) (lf 12953559227) (lf 12953559227)) (node (lf 778327) (lf 105012756086796) (lf 778327) (lf 778327)) (node (lf 68727329366077) (lf 891787497708060680) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 7158066364012550996100) (lf 3326211) (lf 7453331359479384997900) (lf 7158066364012550996100)) (node (lf 352291) (lf 864793387331960867) (lf 8560172059089269456956) (lf 352291)) (node (lf 1613961) (lf 8855301946572114755638) (lf 1613961) (lf 1613961)) (node (lf 16175145189) (lf 134155384815652) (lf 16175145189) (lf 16175145189))) (node (node (lf 42333143965709) (lf 3309885) (lf 8707773011286746021908) (lf 42333143965709)) (node (lf 129754989936780) (lf 123159530987616) (lf 129754989936780) (lf 129754989936780)) (node (lf 50033618214931) (lf 9150666030031676768320) (lf 50033618214931) (lf 50033618214931)) (node (lf 13577380161132323242032) (lf 1099000916973879352) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 151734483853316) (lf 3162467) (lf 1044946171204288548) (lf 151734483853316)) (node (lf 101717107957927) (lf 927820693310636048) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357961242) (lf 8855446079352376918102) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577880247) (lf 5460866824533992112136) (lf 16577880247) (lf 16577880247))) (node (node (lf 85837127537679366701088780) (lf 963877532305375248) (lf 882806686598234160) (lf 85837127537679366701088780)) (node (lf 16980091037) (lf 8043708243428550230044) (lf 16980091037) (lf 16980091037)) (node (lf 942183) (lf 1062972117002059788) (lf 942183) (lf 942183)) (node (lf 139104664527069) (lf 7231952413996934955016) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 13221666949) (lf 3490065) (lf 7748542315054057996300) (lf 13221666949)) (node (lf 819750800901554310) (lf 105558217064483) (lf 7453376426261984362564) (lf 819750800901554310)) (node (lf 129207314800843) (lf 8855301948771138011194) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943787) (lf 1004413778987139114) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301985295) (lf 3211591) (lf 846770192460890148) (lf 5301985295)) (node (lf 4362477615) (lf 1135026963804553306) (lf 4362477615) (lf 4362477615)) (node (lf 8043744303020015894674) (lf 1008923970718318668) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7718199347) (lf 1044957722250641476) (lf 7718199347) (lf 7718199347))) (node (node (lf 1237139) (lf 3408241) (lf 846767993437683750) (lf 1237139)) (node (lf 12953526455) (lf 1080980468466057232) (lf 12953526455) (lf 12953526455)) (node (lf 68725987057755) (lf 105012487553032) (lf 68725987057755) (lf 68725987057755)) (node (lf 141303956283625) (lf 666607514862911496) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 121508719730829) (lf 89620667269148) (lf 1098986069003108400) (lf 121508719730829)) (node (lf 96718788228421268288176160) (lf 9298140883638609985564) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1925315) (lf 891794096455729172) (lf 1925315) (lf 1925315)) (node (lf 909407) (lf 7748542312855034740744) (lf 909407) (lf 909407)))) (node (node (node (lf 13355901063) (lf 3490079) (lf 909808493555646484) (lf 13355901063)) (node (lf 3288637449) (lf 1080971125838446656) (lf 9003074065242245660740) (lf 3288637449)) (node (lf 51132458639373) (lf 9298276008120105762874) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175177963) (lf 122609640030256) (lf 16175177963) (lf 16175177963))) (node (node (lf 10035244958226898321416) (lf 3457359) (lf 945853783786012708) (lf 10035244958226898321416)) (node (lf 12550856883) (lf 702640711807500304) (lf 12550856883) (lf 12550856883)) (node (lf 1098999269653364884) (lf 1080980472626806862) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1675405039932162148) (lf 1099000917913403462) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 828750302433935496) (lf 3187075) (lf 8560136018197622521894) (lf 828750302433935496)) (node (lf 94905178124558541550600218) (lf 954858788983521308) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103053766869) (lf 1004413776705437704) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980599027) (lf 990866690986508296) (lf 16980599027) (lf 16980599027))) (node (node (lf 1319055) (lf 819750800632234030) (lf 7305793456577180106802) (lf 1319055)) (node (lf 1728707) (lf 9298023799943902789678) (lf 1728707) (lf 1728707)) (node (lf 15906709733) (lf 93464864047140) (lf 15906709733) (lf 15906709733)) (node (lf 9445859000902036996286) (lf 747674506507878412) (lf 9445859000902036996286) (lf 9445859000902036996286))))) (node (node (node (node (lf 1204357) (lf 17248952513) (lf 945832893065068556) (lf 1204357)) (node (lf 1319069) (lf 864791194952532022) (lf 8707746009480191049784) (lf 1319069)) (node (lf 13893165191) (lf 9298140893534214635566) (lf 13893165191) (lf 13893165191)) (node (lf 15503777959) (lf 122609640030244) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624254603) (lf 3227955) (lf 7305712375291212873748) (lf 13624254603)) (node (lf 12550758539) (lf 138549404860492) (lf 12550758539) (lf 12550758539)) (node (lf 1974479) (lf 1135023667215827008) (lf 1974479) (lf 1974479)) (node (lf 16040943791) (lf 1044957721042681906) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161191059) (lf 3178845) (lf 909834881834975268) (lf 14161191059)) (node (lf 134152768077972) (lf 8855274904083629555728) (lf 134152768077972) (lf 134152768077972)) (node (lf 189124053827670) (lf 1117012568583372890) (lf 189124053827670) (lf 189124053827670)) (node (lf 2023543) (lf 1099000918718709842) (lf 2023543) (lf 2023543))) (node (node (lf 8043618171440365453450) (lf 878301992559493136) (lf 6936777505910978658346) (lf 8043618171440365453450)) (node (lf 16980091067) (lf 9150449837458353291292) (lf 16980091067) (lf 16980091067)) (node (lf 1827031) (lf 882782499154460684) (lf 1827031) (lf 1827031)) (node (lf 114852675792889672658419772) (lf 1044909887320358920) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 4630585349) (lf 3211529) (lf 8707709956493916209164) (lf 4630585349)) (node (lf 1466531) (lf 102265520750650) (lf 8117459208518689669180) (lf 1466531)) (node (lf 1663051) (lf 1008906378532192310) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 1004411579695415334) (lf 1925227) (lf 1925227))) (node (node (lf 86321394720907) (lf 3440961) (lf 91262686642212) (lf 86321394720907)) (node (lf 25841409253391) (lf 131955624009840) (lf 25841409253391) (lf 25841409253391)) (node (lf 12470512451469747699730) (lf 963883575726948428) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16175194349) (lf 909830485197799484) (lf 16175194349) (lf 16175194349))) (node (node (lf 10537312403) (lf 3342691) (lf 1098993765584617508) (lf 10537312403)) (node (lf 135801968418983) (lf 1080943082922934288) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510733439131) (lf 9298239994716249522262) (lf 121510733439131) (lf 121510733439131)) (node (lf 9150697582724241866934) (lf 6789032397843495747592) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85837127663781805736230924) (lf 1008913528579162128) (lf 1044936275599491120) (lf 85837127663781805736230924)) (node (lf 516151) (lf 9298086840443081441308) (lf 516151) (lf 516151)) (node (lf 942115) (lf 81370236092436) (lf 942115) (lf 942115)) (node (lf 9445872513900345131228) (lf 8117396129536604045320) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 2617319431) (lf 3227925) (lf 8117513225325939146764) (lf 2617319431)) (node (lf 8486322024707295297670) (lf 927847087293972544) (lf 7748542345840383574084) (lf 8486322024707295297670)) (node (lf 1053962173398212802) (lf 116560715415610) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 9224444023324234301610) (lf 105015708942384) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13892722831) (lf 3162443) (lf 103358119936036) (lf 13892722831)) (node (lf 62126769446959) (lf 1117015865977405536) (lf 62126769446959) (lf 62126769446959)) (node (lf 121510330785989) (lf 1008926169741606988) (lf 121510330785989) (lf 121510330785989)) (node (lf 16443662515) (lf 1098986069003329604) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282159251) (lf 3506545) (lf 990883183661023270) (lf 12282159251)) (node (lf 16711622839) (lf 8265105194513416765456) (lf 16711622839) (lf 16711622839)) (node (lf 68725718605853) (lf 1004393985495842824) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445854497302812360888) (lf 8117233999950018412552) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8117414157133615939724) (lf 116561320050716) (lf 1062960569982206000) (lf 8117414157133615939724)) (node (lf 1153027620231151800) (lf 9298239962830412316700) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8929278100447367282850) (lf 945837291984273428) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105583) (lf 9002920909869565952008) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1140924423) (lf 3227941) (lf 1062930883167944724) (lf 1140924423)) (node (lf 7046733833) (lf 1135014321366990912) (lf 8707854105766852788298) (lf 7046733833)) (node (lf 12249124504285601153036) (lf 981890277923455040) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16980517101) (lf 127556167467056) (lf 16980517101) (lf 16980517101))) (node (node (lf 79724190736521) (lf 3195219) (lf 1098976173398310948) (lf 79724190736521)) (node (lf 16308986035) (lf 9150287701274697891856) (lf 16308986035) (lf 16308986035)) (node (lf 1761367) (lf 8265105228598277226574) (lf 1761367) (lf 1761367)) (node (lf 136905641320661) (lf 1044946171204460618) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 101165808402568) (lf 3416479) (lf 8707745999584586399782) (lf 101165808402568)) (node (lf 9224227824150620029098) (lf 7084369465202851627036) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709890928797) (lf 1004423672310235144) (lf 123709890928797) (lf 123709890928797)) (node (lf 16846315739) (lf 747672308155727880) (lf 16846315739) (lf 16846315739))) (node (node (lf 1269903) (lf 864786790463569966) (lf 7748524321546269409330) (lf 1269903)) (node (lf 11953940561512599404548) (lf 981880382318805038) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15906676933) (lf 105015306240036) (lf 15906676933) (lf 15906676933)) (node (lf 8658067553) (lf 882782497342259212) (lf 8658067553) (lf 8658067553)))))) (node (node (node (node (node (lf 90117) (lf 8657969249) (lf 1044912086343516172) (lf 90117)) (node (lf 1826967) (lf 116561320198190) (lf 8117513246216660074546) (lf 1826967)) (node (lf 1026937276495052932) (lf 954876382377787438) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047274535) (lf 103360468844580) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731907717) (lf 3506473) (lf 801722100888240148) (lf 9731907717)) (node (lf 10920940896786848202788) (lf 117653516156995) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 12322920488879339946054) (lf 954876383585747008) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7584211047) (lf 129757338239024) (lf 7584211047) (lf 7584211047))) (node (node (lf 1204243) (lf 3178841) (lf 1044936275599491108) (lf 1204243)) (node (lf 16443187379) (lf 954858788178214928) (lf 16443187379) (lf 16443187379)) (node (lf 5839052823) (lf 8855419053356566134862) (lf 5839052823) (lf 5839052823)) (node (lf 139104933028069) (lf 1098989367538212938) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3959644179) (lf 3473791) (lf 8707773021182350671910) (lf 3959644179)) (node (lf 35738222026781) (lf 954865386053386268) (lf 35738222026781) (lf 35738222026781)) (node (lf 9298167940976811344028) (lf 1062972116733624328) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 9298289549712696230074) (lf 8117315064743311228936) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1335431) (lf 3195139) (lf 7231925394598193938444) (lf 1335431)) (node (lf 1581217) (lf 963870386754863158) (lf 8560235107285029503032) (lf 1581217)) (node (lf 1630405) (lf 9298276001523035996206) (lf 1630405) (lf 1630405)) (node (lf 7584161893) (lf 127550328922148) (lf 7584161893) (lf 7584161893))) (node (node (lf 13624500363) (lf 3506487) (lf 7748479269057321205780) (lf 13624500363)) (node (lf 15906349227) (lf 1008919579315667022) (lf 15906349227) (lf 15906349227)) (node (lf 1974497) (lf 8265123235300205346880) (lf 1974497) (lf 1974497)) (node (lf 1974385) (lf 882806688410271800) (lf 1974385) (lf 1974385))) (node (node (lf 14161436819) (lf 3375457) (lf 1098986069003108388) (lf 14161436819)) (node (lf 65424767508519) (lf 954868683783012368) (lf 65424767508519) (lf 65424767508519)) (node (lf 51133398278219) (lf 1117024663211278448) (lf 51133398278219) (lf 51133398278219)) (node (lf 7986798647) (lf 1098999263142862940) (lf 7986798647) (lf 7986798647))) (node (node (lf 51129505521685) (lf 89619861962768) (lf 846774590507466800) (lf 51129505521685)) (node (lf 12953559197) (lf 981870486714155036) (lf 12953559197) (lf 12953559197)) (node (lf 15101304993) (lf 1004413776973873164) (lf 15101304993) (lf 15101304993)) (node (lf 139105067245789) (lf 7231925392399170682888) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 4630683653) (lf 3260685) (lf 8117450174931155845132) (lf 4630683653)) (node (lf 6912663591) (lf 981891933633462330) (lf 9002920938456868274236) (lf 6912663591)) (node (lf 58829979639883) (lf 9150566945342316298294) (lf 58829979639883) (lf 58829979639883)) (node (lf 8255266891) (lf 1044926379995160614) (lf 8255266891) (lf 8255266891))) (node (node (lf 10537279629) (lf 3178821) (lf 891803990382395428) (lf 10537279629)) (node (lf 131403384971431) (lf 1080981571400237142) (lf 131403384971431) (lf 131403384971431)) (node (lf 118211795902611) (lf 117661971955788) (lf 118211795902611) (lf 118211795902611)) (node (lf 17248952553) (lf 1004413780731969604) (lf 17248952553) (lf 17248952553))) (node (node (lf 1220741) (lf 3195245) (lf 1099008059235991588) (lf 1220741)) (node (lf 9076653869361651826838) (lf 8043708236831480463376) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029675210) (lf 9298276037806919712880) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8121131113) (lf 7748263089678137262088) (lf 8121131113) (lf 8121131113))) (node (node (lf 88521223348365) (lf 1135014318145765392) (lf 990895278289027120) (lf 88521223348365)) (node (lf 1564847) (lf 1117009266290393116) (lf 1564847) (lf 1564847)) (node (lf 1876163) (lf 122605479002132) (lf 1876163) (lf 1876163)) (node (lf 9445872510601273245884) (lf 8560136001704948105224) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 9597689991) (lf 3391773) (lf 9003074034455920082956) (lf 9597689991)) (node (lf 3825606695) (lf 981890282822516800) (lf 8560235113882099269700) (lf 3825606695)) (node (lf 51132458688581) (lf 1135009369000869946) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129722662989) (lf 122608700391472) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 13892968591) (lf 3342667) (lf 120952453464100) (lf 13892968591)) (node (lf 62126769446929) (lf 1117024662070427760) (lf 62126769446929) (lf 62126769446929)) (node (lf 134704470319253) (lf 1135030259721961548) (lf 134704470319253) (lf 134704470319253)) (node (lf 16309182643) (lf 1004418178912763974) (lf 16309182643) (lf 16309182643))) (node (node (lf 10134659209) (lf 3277173) (lf 7453286337776762372134) (lf 10134659209)) (node (lf 1531963) (lf 9298167898639304491024) (lf 1531963) (lf 1531963)) (node (lf 12839492374438441861196) (lf 801715506838388744) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 2056315) (lf 801715503818375176) (lf 2056315) (lf 2056315))) (node (node (lf 778273) (lf 1008895937198424092) (lf 1098999263142838320) (lf 778273)) (node (lf 565315) (lf 9297996778346138517550) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 1044957719029415956) (lf 7047258149) (lf 7047258149)) (node (lf 2056415) (lf 8707908112678497615880) (lf 2056415) (lf 2056415))))) (node (node (node (node (lf 90119) (lf 17249050865) (lf 6567788564747913576460) (lf 90119)) (node (lf 1318945) (lf 1008913530592428078) (lf 9003001997752602951730) (lf 1318945)) (node (lf 12027736550504854511682) (lf 981901278676992046) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16577798375) (lf 108864469516324) (lf 16577798375) (lf 16577798375))) (node (node (lf 2885787659) (lf 3309867) (lf 891794094777827348) (lf 2885787659)) (node (lf 10994520702000933650442) (lf 123156241842252) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13893198023) (lf 9150512907644345892928) (lf 13893198023) (lf 13893198023)) (node (lf 7449927727) (lf 1004403883919212594) (lf 7449927727) (lf 7449927727))) (node (node (lf 5570224147) (lf 3293529) (lf 909830483788398628) (lf 5570224147)) (node (lf 12685090965) (lf 8855220860888101011472) (lf 12685090965) (lf 12685090965)) (node (lf 135804116164759) (lf 981902380738756694) (lf 135804116164759) (lf 135804116164759)) (node (lf 16712114405) (lf 1044950569250971730) (lf 16712114405) (lf 16712114405))) (node (node (lf 12550643867) (lf 107215269134371) (lf 828755793683021866) (lf 12550643867)) (node (lf 1423205656265465914) (lf 9297996768450533867548) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1826911) (lf 105012755988492) (lf 1826911) (lf 1826911)) (node (lf 68727732019293) (lf 828737101985349640) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 1597579) (lf 3285391) (lf 8707691942095406694412) (lf 1597579)) (node (lf 1335331) (lf 1080963977066709046) (lf 7305793462074738245692) (lf 1335331)) (node (lf 1630345) (lf 864791189114060854) (lf 1630345) (lf 1630345)) (node (lf 16175145191) (lf 129757338239012) (lf 16175145191) (lf 16175145191))) (node (node (lf 42332338626571) (lf 3506491) (lf 7748515297854340235284) (lf 42332338626571)) (node (lf 15839232170) (lf 1135020368882270286) (lf 15839232170) (lf 15839232170)) (node (lf 131956429406352) (lf 8855446067257749012544) (lf 131956429406352) (lf 131956429406352)) (node (lf 13577380161132323242088) (lf 1004418177973239864) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 151734483853330) (lf 3490145) (lf 1098987168514752548) (lf 151734483853330)) (node (lf 93696104730989123407855654) (lf 8855301925681393827856) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 50033349713947) (lf 8855419057754612645974) (lf 50033349713947) (lf 50033349713947)) (node (lf 16712130775) (lf 1099005860212703327) (lf 16712130775) (lf 16712130775))) (node (node (lf 51131384569877) (lf 116559172468752) (lf 1044932977064558640) (lf 51131384569877)) (node (lf 139101174472861) (lf 1134992876326453276) (lf 139101174472861) (lf 139101174472861)) (node (lf 942181) (lf 1044957718492545036) (lf 942181) (lf 942181)) (node (lf 141304224719069) (lf 8117369107938839773192) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 13221568645) (lf 3408145) (lf 7453376395475658784780) (lf 13221568645)) (node (lf 127005875364007) (lf 1116999922454822970) (lf 8560280145480326545468) (lf 127005875364007)) (node (lf 99740291179273090748661770) (lf 7896071256936496496698) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726091) (lf 846770194809847850) (lf 15906726091) (lf 15906726091))) (node (node (lf 1140973575) (lf 3293509) (lf 1062940778772611108) (lf 1140973575)) (node (lf 1071961176664260750) (lf 1008926176385433690) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 133605361377491) (lf 136353669906508) (lf 133605361377491) (lf 133605361377491)) (node (lf 8255348851) (lf 990899676537126980) (lf 8255348851) (lf 8255348851))) (node (node (lf 14295474325) (lf 3342701) (lf 8707628905994274553894) (lf 14295474325)) (node (lf 66524816023607) (lf 963886878154211344) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956382669815962) (lf 1004379691844468744) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 113643749955258445950943288) (lf 9002641686692668473352) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 103914386137229) (lf 837759151358033948) (lf 990899676335603760) (lf 103914386137229)) (node (lf 96716463925156082222497824) (lf 9298122869240100470812) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1892547) (lf 1004406080929234964) (lf 1892547) (lf 1892547)) (node (lf 1007727) (lf 8707745983091911983112) (lf 1007727) (lf 1007727)))) (node (node (node (lf 11208351879) (lf 3359007) (lf 846758097832935444) (lf 11208351879)) (node (lf 7046897703) (lf 1080969471201902627) (lf 8707854102468317904964) (lf 7046897703)) (node (lf 51132458688525) (lf 1135023666813173818) (lf 51132458688525) (lf 51132458688525)) (node (lf 13429734148749317144652) (lf 111063492804656) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 26939175837705) (lf 3490125) (lf 882803388063301668) (lf 26939175837705)) (node (lf 11289920815357227327522) (lf 6420169578360718196752) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 134704470204565) (lf 963886882314960974) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727597867109) (lf 1044943972181205062) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 12416458901) (lf 3424633) (lf 7231970444888118886438) (lf 12416458901)) (node (lf 32439015923739) (lf 6862972507520915324956) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709890978005) (lf 891787499385962504) (lf 123709890978005) (lf 123709890978005)) (node (lf 8255332443) (lf 891787497707962376) (lf 8255332443) (lf 8255332443))) (node (node (lf 86441664369572614215221262) (lf 1116999920441557020) (lf 7231952437086679138354) (lf 86441664369572614215221262)) (node (lf 1614019) (lf 8265006131814288850990) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 105014500835364) (lf 7852564549) (lf 7852564549)) (node (lf 2023615) (lf 7231790286609372577804) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17249018081) (lf 882782497342357516) (lf 77978150488493595035746308)) (node (lf 4362346513) (lf 1116999921649516590) (lf 9002857885863061717048) (lf 4362346513)) (node (lf 98531217821735768159698950) (lf 1135023666007867438) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911015) (lf 111057050353700) (lf 16040911015) (lf 16040911015))) (node (node (lf 9597722763) (lf 3506479) (lf 1062930883168043028) (lf 9597722763)) (node (lf 12550791339) (lf 136347495530531) (lf 12550791339) (lf 12550791339)) (node (lf 16040714383) (lf 1008922877649223744) (lf 16040714383) (lf 16040714383)) (node (lf 16175194319) (lf 1004413779524010034) (lf 16175194319) (lf 16175194319))) (node (node (lf 10134659219) (lf 3473755) (lf 1062952873400696868) (lf 10134659219)) (node (lf 103366442500244) (lf 9150404794865009737744) (lf 103366442500244) (lf 103366442500244)) (node (lf 1108007568553853078) (lf 1135024768069632086) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980549845) (lf 1098993765584617535) (lf 16980549845) (lf 16980549845))) (node (node (lf 12550627467) (lf 783715955024183312) (lf 1044928579018031146) (lf 12550627467)) (node (lf 139101174472891) (lf 8043645193033766928412) (lf 139101174472891) (lf 139101174472891)) (node (lf 778319) (lf 122604942131212) (lf 778319) (lf 778319)) (node (lf 68727329235005) (lf 909801896485978120) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 872488965) (lf 3482023) (lf 7748479264659274694668) (lf 872488965)) (node (lf 417827) (lf 864793393975787578) (lf 8707746011679214305340) (lf 417827)) (node (lf 15637979273) (lf 9298023804341949300790) (lf 15637979273) (lf 15637979273)) (node (lf 16712016101) (lf 105014500917286) (lf 16712016101) (lf 16712016101))) (node (node (lf 81000833945388945089052676) (lf 3350935) (lf 8560235087493820203028) (lf 81000833945388945089052676)) (node (lf 15839232140) (lf 131955623329827) (lf 15839232140) (lf 15839232140)) (node (lf 63227757748243) (lf 9298239982621621616704) (lf 63227757748243) (lf 63227757748243)) (node (lf 13577380161132323209264) (lf 882808887433527356) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 10537312403) (lf 3195235) (lf 1062960569982205988) (lf 10537312403)) (node (lf 101717107957911) (lf 116557896843280) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357895706) (lf 9150593984532266614870) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577781975) (lf 630578717038575624) (lf 16577781975) (lf 16577781975))) (node (node (lf 85837127663781805736280084) (lf 981874338628845584) (lf 891813885987192880) (lf 85837127663781805736280084)) (node (lf 16980091037) (lf 8265069172313467502620) (lf 16980091037) (lf 16980091037)) (node (lf 942187) (lf 1098955282677751820) (lf 942187) (lf 942187)) (node (lf 139104664527037) (lf 7305739390291907379208) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 882786900221427845) (lf 3522833) (lf 8117477196528920117260) (lf 882786900221427845)) (node (lf 1035927981531652258) (lf 105564055633984) (lf 7748524331441874059332) (lf 1035927981531652258)) (node (lf 120410416439435) (lf 9150449853951027707962) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846250187) (lf 1004418177033715754) (lf 16846250187) (lf 16846250187))) (node (node (lf 9731956875) (lf 3227975) (lf 909820588183601188) (lf 9731956875)) (node (lf 3288719377) (lf 1135026965952036954) (lf 3288719377) (lf 3288719377)) (node (lf 8929188018558074372242) (lf 1080981565829988428) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577896691) (lf 1062957271447494724) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237127) (lf 3441009) (lf 882796790993518630) (lf 1237127)) (node (lf 1515703) (lf 1117009265485086736) (lf 1515703) (lf 1515703)) (node (lf 53332555816989) (lf 74773166325768) (lf 53332555816989) (lf 53332555816989)) (node (lf 136905641238713) (lf 6567707497755597504520) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6936696433977169445004) (lf 107212853313564) (lf 1044943972181000240) (lf 6936696433977169445004)) (node (lf 96718788228421268019740704) (lf 8855446047466539712540) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1925283) (lf 1004411578487455764) (lf 1925283) (lf 1925283)) (node (lf 115457138689183988937637950) (lf 8117477194329896861704) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13356032135) (lf 3522847) (lf 945837291111481364) (lf 13356032135)) (node (lf 7046832165) (lf 1116998271643877440) (lf 8707773038774536716358) (lf 7046832165)) (node (lf 59928551661581) (lf 927847081589702720) (lf 59928551661581) (lf 59928551661581)) (node (lf 16980484331) (lf 120959097602096) (lf 16980484331) (lf 16980484331))) (node (node (lf 10035244966473436872716) (lf 3490127) (lf 990889780730806308) (lf 10035244966473436872716)) (node (lf 12282388627) (lf 954848892573417488) (lf 12282388627) (lf 12282388627)) (node (lf 1098995421161226388) (lf 1117009269645836366) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1675407238955417700) (lf 1004418179181199434) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 87970997764232) (lf 3219847) (lf 8707709970787567370278) (lf 87970997764232)) (node (lf 94905178124557991190806554) (lf 8264925057125391384604) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 121510733455517) (lf 945830694914506760) (lf 121510733455517) (lf 121510733455517)) (node (lf 16980599019) (lf 1044909887320260616) (lf 16980599019) (lf 16980599019))) (node (node (lf 1564833) (lf 837765199141748782) (lf 7748515314347014651954) (lf 1564833)) (node (lf 1613893) (lf 927837185985052718) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 4228251684) (lf 16443580645) (lf 16443580645)) (node (lf 2105473) (lf 76969035464716) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1335429) (lf 17248821441) (lf 990868890009862156) (lf 1335429)) (node (lf 10805813393) (lf 878307492667850806) (lf 8117459206319666413624) (lf 10805813393)) (node (lf 15503909063) (lf 8855446057362144362542) (lf 15503909063) (lf 15503909063)) (node (lf 9076870068535266164902) (lf 120959097602084) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476787339) (lf 3277107) (lf 7748434233061047418900) (lf 11476787339)) (node (lf 15772115115) (lf 138551552344140) (lf 15772115115) (lf 15772115115)) (node (lf 1695889) (lf 8043744292016778559552) (lf 1695889) (lf 1695889)) (node (lf 16040911055) (lf 1062947375842844722) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013723795) (lf 3244381) (lf 945863679390810148) (lf 12013723795)) (node (lf 134153036513428) (lf 9150422809263519252496) (lf 134153036513428) (lf 134153036513428)) (node (lf 23086235734) (lf 1135026967092887642) (lf 23086235734) (lf 23086235734)) (node (lf 8121147507) (lf 1044956066809110620) (lf 8121147507) (lf 8121147507))) (node (node (lf 1286173) (lf 837759150552727568) (lf 8117414162626811232298) (lf 1286173)) (node (lf 12685107357) (lf 9298023790048298139676) (lf 12685107357) (lf 12685107357)) (node (lf 1827023) (lf 1004410478438940684) (lf 1827023) (lf 1827023)) (node (lf 114852675792889672658288700) (lf 1062924286098276360) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1409392645) (lf 3293449) (lf 9002857861673805905932) (lf 1409392645)) (node (lf 1315106069256880132) (lf 107214866579514) (lf 9002902924058358759484) (lf 1315106069256880132)) (node (lf 50033081294923) (lf 1116992771199696950) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315742795) (lf 1004413778718703654) (lf 7315742795) (lf 7315742795))) (node (node (lf 9731940491) (lf 3473729) (lf 801731996492808228) (lf 9731940491)) (node (lf 61026049810471) (lf 136353670520952) (lf 61026049810471) (lf 61026049810471)) (node (lf 12470512453668770955282) (lf 981897974504865868) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16175194345) (lf 1044957721713770556) (lf 16175194345) (lf 16175194345))) (node (node (lf 14295408787) (lf 3178857) (lf 1044956066809085988) (lf 14295408787)) (node (lf 135801968418967) (lf 1116971880478769168) (lf 135801968418967) (lf 135801968418967)) (node (lf 138003542139083) (lf 8855446081551400173658) (lf 138003542139083) (lf 138003542139083)) (node (lf 2039929) (lf 6936606350433440595976) (lf 2039929) (lf 2039929))) (node (node (lf 86322065875085) (lf 1080953530431176720) (lf 1062950674377408560) (lf 86322065875085)) (node (lf 516143) (lf 963886878959517724) (lf 516143) (lf 516143)) (node (lf 106994141370981130044981282) (lf 122605478903828) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445872513900345131196) (lf 8560117987306438590472) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 4764803079) (lf 3277077) (lf 8707809035685718540300) (lf 4764803079)) (node (lf 3288653861) (lf 927848738507571264) (lf 8117477227315245695044) (lf 3288653861)) (node (lf 981897982089117834) (lf 963872580610654266) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1941613) (lf 122607894986800) (lf 1941613) (lf 1941613))) (node (node (lf 11745222795) (lf 3195211) (lf 107756703318052) (lf 11745222795)) (node (lf 62125695688721) (lf 1135030262339436640) (lf 62125695688721) (lf 62125695688721)) (node (lf 134705007206611) (lf 1117012562409111628) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577880275) (lf 1099000917779185732) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429642899) (lf 3539313) (lf 1044926379994775590) (lf 14429642899)) (node (lf 1581241) (lf 8855401004873196158992) (lf 1581241) (lf 1581241)) (node (lf 68725987057741) (lf 1004396184519131144) (lf 68725987057741) (lf 68725987057741)) (node (lf 1153058410315284664) (lf 8559955857719852957704) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8117414155484147122316) (lf 963877533110681628) (lf 1098989367538040880) (lf 8117414155484147122316)) (node (lf 9445602264933595545760) (lf 9298275991627431346204) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1876069) (lf 1004418175557320724) (lf 1876069) (lf 1876069)) (node (lf 2105567) (lf 8560235080896750436360) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1140924421) (lf 3260709) (lf 1098959680723779604) (lf 1140924421)) (node (lf 3825606665) (lf 113262784528460) (lf 8707908148962381332554) (lf 3825606665)) (node (lf 12249124504285601103884) (lf 1008911876090331200) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16980484325) (lf 127550328922160) (lf 16980484325) (lf 16980484325))) (node (node (lf 9731956877) (lf 3227987) (lf 846777889042399268) (lf 9731956877)) (node (lf 16308920467) (lf 9297861653864642740240) (lf 16308920467) (lf 16308920467)) (node (lf 5839151175) (lf 8855401038958056620110) (lf 5839151175) (lf 5839151175)) (node (lf 16712114419) (lf 1044957722653294666) (lf 16712114419) (lf 16712114419))) (node (node (lf 101165808386184) (lf 3506557) (lf 9002893904764476096550) (lf 101165808386184)) (node (lf 9224227824150620029082) (lf 819740899189112860) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103322218653) (lf 1044909887320481800) (lf 139103322218653) (lf 139103322218653)) (node (lf 16846315707) (lf 6789149491433807593480) (lf 16846315707) (lf 16846315707))) (node (node (lf 1564827) (lf 878307492130979886) (lf 8117459203021131530290) (lf 1564827)) (node (lf 1459221259480481796) (lf 1008901980485681198) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16443547845) (lf 97862910623780) (lf 16443547845) (lf 16443547845)) (node (lf 8658067521) (lf 891789696731217932) (lf 8658067521) (lf 8658067521)))))) (node (node (node (node (node (lf 155653) (lf 8657969217) (lf 1062926485121433612) (lf 155653)) (node (lf 1564815) (lf 963877534318641198) (lf 8560235103986494619698) (lf 1564815)) (node (lf 1630279) (lf 8265069182209072152622) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 107764957872164) (lf 7449927751) (lf 7449927751))) (node (node (lf 1122437) (lf 3162411) (lf 828743699055116308) (lf 1122437)) (node (lf 10920940896786177097736) (lf 117660831105100) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 12322848423038629232654) (lf 7896134310629814681664) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7584211023) (lf 134148203995184) (lf 7584211023) (lf 7584211023))) (node (node (lf 1543675923) (lf 3211609) (lf 1062950674377408548) (lf 1543675923)) (node (lf 12685041813) (lf 7895990169053459496976) (lf 12685041813) (lf 12685041813)) (node (lf 7986667543) (lf 9150566958536455831630) (lf 7986667543) (lf 7986667543)) (node (lf 139104933028053) (lf 1099000918181838922) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 6107389979) (lf 3506559) (lf 9002920926362240368678) (lf 6107389979)) (node (lf 68723839311931) (lf 8264979100320919928860) (lf 68723839311931) (lf 68723839311931)) (node (lf 1135030266232520860) (lf 1098953083654496264) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2072701) (lf 8560036922513145774088) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597575) (lf 3219847) (lf 7231952416195958210572) (lf 1597575)) (node (lf 1843361) (lf 981884785264377910) (lf 8707854095871248138296) (lf 1843361)) (node (lf 15637995717) (lf 7084387493895012302902) (lf 15637995717) (lf 15637995717)) (node (lf 8121098345) (lf 127558314950692) (lf 8121098345) (lf 8121098345))) (node (node (lf 7453250302387237781643) (lf 3522871) (lf 8560136008302017871892) (lf 7453250302387237781643)) (node (lf 15906201741) (lf 1080977171206242382) (lf 15906201741) (lf 15906201741)) (node (lf 1843345) (lf 8855419045659984740416) (lf 1843345) (lf 1843345)) (node (lf 62129856946281) (lf 1004410481391730744) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7748434236364146507923) (lf 3408225) (lf 909835981346619428) (lf 7748434236364146507923)) (node (lf 30239992635415) (lf 7896071233846752313360) (lf 30239992635415) (lf 30239992635415)) (node (lf 67626206978123) (lf 1135039061720793200) (lf 67626206978123) (lf 67626206978123)) (node (lf 7986667575) (lf 1099000919389798492) (lf 7986667575) (lf 7986667575))) (node (node (lf 33537319477261) (lf 107212048007184) (lf 882803388063301680) (lf 33537319477261)) (node (lf 16980123837) (lf 1008892084881031196) (lf 16980123837) (lf 16980123837)) (node (lf 1153045214564941984) (lf 1004418175020449804) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 139105067180253) (lf 7305712368694143107080) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 4630814725) (lf 3293453) (lf 8560172032700990390284) (lf 4630814725)) (node (lf 56628540203047) (lf 1008908582051905594) (lf 8117513251714218213436) (lf 56628540203047)) (node (lf 50033081278475) (lf 864793388137316410) (lf 50033081278475) (lf 50033081278475)) (node (lf 7181262891) (lf 1044957720237375526) (lf 7181262891) (lf 7181262891))) (node (node (lf 10537246853) (lf 3195205) (lf 909818389160312868) (lf 10537246853)) (node (lf 131403384971407) (lf 1117010368419266646) (lf 131403384971407) (lf 131403384971407)) (node (lf 133605361361107) (lf 119860995244108) (lf 133605361361107) (lf 133605361361107)) (node (lf 1153054011731837160) (lf 945863679390810175) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14295408773) (lf 3244397) (lf 765703199339659302) (lf 14295408773)) (node (lf 9076653868811560468630) (lf 8265069165716397735952) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191345281055680184474) (lf 122605479125012) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8121131065) (lf 8117197971152999383048) (lf 8121131065) (lf 8121131065))) (node (node (lf 103914654638221) (lf 783715955829489692) (lf 1044938474622779440) (lf 103914654638221)) (node (lf 1581121) (lf 1135023664799907868) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 801722103908155412) (lf 1876131) (lf 1876131)) (node (lf 1056891) (lf 7453367386077380771848) (lf 1056891) (lf 1056891)))) (node (node (node (lf 10134560903) (lf 3473693) (lf 747678904554389524) (lf 10134560903)) (node (lf 3288653833) (lf 981891934036115520) (lf 8707809066472044118084) (lf 3288653833)) (node (lf 59928551710789) (lf 1008922877246570554) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930637) (lf 108864469516336) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7600842263877932630150) (lf 3375437) (lf 127550328537124) (lf 7600842263877932630150)) (node (lf 1466419) (lf 1135039058432458864) (lf 1466419) (lf 1466419)) (node (lf 134705007206597) (lf 1117024657037197388) (lf 134705007206597) (lf 134705007206597)) (node (lf 9224480056519836713138) (lf 990900776048754758) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12416376981) (lf 3309941) (lf 8707664934791293583398) (lf 12416376981)) (node (lf 33539064487979) (lf 9150666003643397701648) (lf 33539064487979) (lf 33539064487979)) (node (lf 12839366271999406604316) (lf 1004400582565707784) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 8389615731) (lf 828737101985251336) (lf 8389615731) (lf 8389615731))) (node (node (lf 221199) (lf 1008913529384468508) (lf 1062977062656868400) (lf 221199)) (node (lf 581699) (lf 864786791067549742) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 1062930883168428052) (lf 7852630117) (lf 7852630117)) (node (lf 2056383) (lf 9003056017858387312648) (lf 2056383) (lf 2056383))))) (node (node (node (node (lf 155655) (lf 17249050849) (lf 8560036924712169029644) (lf 155655)) (node (lf 2214830097) (lf 1080959579020197934) (lf 9003056040948131495986) (lf 2214830097)) (node (lf 12027664488512300269574) (lf 1008922876441264174) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15638257863) (lf 108858027065380) (lf 15638257863) (lf 15638257863))) (node (node (lf 5033271307) (lf 3326251) (lf 909808493555744788) (lf 5033271307)) (node (lf 10994736881380318601250) (lf 123158389325900) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 16040714443) (lf 9298086860234290741312) (lf 16040714443) (lf 16040714443)) (node (lf 7449731119) (lf 882803389875388466) (lf 7449731119) (lf 7449731119))) (node (node (lf 5570256915) (lf 3359067) (lf 945859281344233508) (lf 5570256915)) (node (lf 16443220153) (lf 9150368766067990708240) (lf 16443220153) (lf 16443220153)) (node (lf 1108007568553951430) (lf 1008923978503028822) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712114389) (lf 1044957723190165586) (lf 16712114389) (lf 16712114389))) (node (node (lf 14698127515) (lf 105564055560256) (lf 846770192460939306) (lf 14698127515)) (node (lf 1423205656064114716) (lf 864776895462899740) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 794719) (lf 76972189581324) (lf 794719) (lf 794719)) (node (lf 70926889558125) (lf 846751500763267080) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1335443) (lf 3293443) (lf 7231970430594467725324) (lf 1335443)) (node (lf 303139) (lf 1116999922186387510) (lf 7453367414664683094076) (lf 303139)) (node (lf 15637995657) (lf 954868686333149238) (lf 15637995657) (lf 15637995657)) (node (lf 16712016103) (lf 134153237332004) (lf 16712016103) (lf 16712016103))) (node (node (lf 15944059559941) (lf 3178813) (lf 8560172037099036901396) (lf 15944059559941)) (node (lf 15839084684) (lf 117661972848726) (lf 15839084684) (lf 15839084684)) (node (lf 1728595) (lf 9150593972437638709312) (lf 1728595) (lf 1728595)) (node (lf 111225898279995991999184944) (lf 1062972119954849848) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 151734014066692) (lf 3514795) (lf 945866977925742628) (lf 151734014066692)) (node (lf 93696104730989123407855638) (lf 9150449830861283524624) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357961290) (lf 9150566962934502342742) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16712130743) (lf 1099005867393450088) (lf 16712130743) (lf 16712130743))) (node (node (lf 51131384569869) (lf 116561319952400) (lf 1098976173398310960) (lf 51131384569869)) (node (lf 1548445) (lf 954876381169827868) (lf 1548445) (lf 1548445)) (node (lf 827459) (lf 1062954524816015372) (lf 827459) (lf 827459)) (node (lf 141304224653533) (lf 8560090965708674318344) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 10000375941) (lf 3440913) (lf 8117459182130410602508) (lf 10000375941)) (node (lf 127005338427527) (lf 1135009371618508858) (lf 8707908141265799938108) (lf 127005338427527)) (node (lf 99740291233316286277107722) (lf 8043645209526441345082) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15906726059) (lf 882798991828877354) (lf 15906726059) (lf 15906726059))) (node (node (lf 3154255887) (lf 3342661) (lf 1098969576328445988) (lf 3154255887)) (node (lf 1071961176664227982) (lf 1080983768276009050) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 120410953375891) (lf 138552693194828) (lf 120410953375891) (lf 120410953375891)) (node (lf 7852679251) (lf 1004423676336767044) (lf 7852679251) (lf 7852679251))) (node (node (lf 1237015) (lf 3285391) (lf 801731996492890150) (lf 1237015)) (node (lf 8120639543) (lf 981901276663726096) (lf 8120639543) (lf 8120639543)) (node (lf 1810525) (lf 666607518017028104) (lf 1810525) (lf 1810525)) (node (lf 136905775554793) (lf 666607514057605128) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 121506572181645) (lf 864780749122306076) (lf 1044942872669356080) (lf 121506572181645)) (node (lf 96718788228421268288241712) (lf 8265123215508996046876) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1892515) (lf 882786897200971796) (lf 1892515) (lf 1892515)) (node (lf 1007711) (lf 7453376393276635529224) (lf 1007711) (lf 1007711)))) (node (node (node (lf 13355835527) (lf 3408159) (lf 882786895388770324) (lf 13355835527)) (node (lf 7046750217) (lf 1080969474624847936) (lf 8707908145663846449220) (lf 7046750217)) (node (lf 59928551710733) (lf 9298167921729048674362) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429788191944845590604) (lf 122609103093808) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 82208726765350394861289480) (lf 3359055) (lf 891810587452260388) (lf 82208726765350394861289480)) (node (lf 11289920813158002606098) (lf 6862891436130552741904) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1098999269653364932) (lf 981901280824475726) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13724936103172250681444) (lf 1044957722384859206) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12416360585) (lf 3449251) (lf 7453331373773036159014) (lf 12416360585)) (node (lf 67623924949035) (lf 7084333436405832597532) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103322218715) (lf 1004411577682149384) (lf 139103322218715) (lf 139103322218715)) (node (lf 8255266907) (lf 909801896485879816) (lf 8255266907) (lf 8255266907))) (node (node (lf 1319067) (lf 1134996726765027356) (lf 7748461271151486107698) (lf 1319067)) (node (lf 1630403) (lf 8855301942174068244526) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 122606686879780) (lf 7852564517) (lf 7852564517)) (node (lf 1958111) (lf 7453151215494289850380) (lf 1958111) (lf 1958111))))) (node (node (node (node (lf 1106053) (lf 17249018049) (lf 891789696731316236) (lf 1106053)) (node (lf 6509830161) (lf 1135002774548742190) (lf 7453367412465659838520) (lf 6509830161)) (node (lf 14430101703) (lf 8043744282121173909550) (lf 14430101703) (lf 14430101703)) (node (lf 16577781959) (lf 122609103093796) (lf 16577781959) (lf 16577781959))) (node (node (lf 10403029131) (lf 3522863) (lf 1098959680723877908) (lf 10403029131)) (node (lf 11745452171) (lf 136347495530563) (lf 11745452171) (lf 11745452171)) (node (lf 8781650092016033906830) (lf 1080980471687282752) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194287) (lf 1004418177570586674) (lf 16175194287) (lf 16175194287))) (node (node (lf 10403094675) (lf 3490139) (lf 1098981670956531748) (lf 10403094675)) (node (lf 134153036562610) (lf 7084387473004291375120) (lf 134153036562610) (lf 134153036562610)) (node (lf 9076798001593970114710) (lf 1008926177526284378) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443547861) (lf 1098993770618060882) (lf 16443547861) (lf 16443547861))) (node (node (lf 14698111115) (lf 878297594512916496) (lf 1062942977795948586) (lf 14698111115)) (node (lf 1548475) (lf 8265006121918684200988) (lf 1548475) (lf 1548475)) (node (lf 1843423) (lf 1004400582834143244) (lf 1843423) (lf 1843423)) (node (lf 68726792364093) (lf 945830694041813000) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1409359877) (lf 3383707) (lf 8117414146134136815628) (lf 1409359877)) (node (lf 1368227) (lf 864793387533336634) (lf 9002893916859104002108) (lf 1368227)) (node (lf 1908873) (lf 116560446980150) (lf 1908873) (lf 1908873)) (node (lf 16712081641) (lf 1004403883113906214) (lf 16712081641) (lf 16712081641))) (node (node (lf 9887797105876965343236) (lf 3375425) (lf 8560280123490093989908) (lf 9887797105876965343236)) (node (lf 1433647) (lf 131955623747696) (lf 1433647) (lf 1433647)) (node (lf 12470512453668972421186) (lf 9298276011418640646208) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 13577380161132188991536) (lf 1004410481660166204) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 1220755) (lf 3260771) (lf 1098989367538040868) (lf 1220755)) (node (lf 101717107859607) (lf 963849490866470928) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733439179) (lf 9298167937122211463254) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577781943) (lf 6124949611188743929864) (lf 16577781943) (lf 16577781943))) (node (node (lf 85837127663781805736280076) (lf 981891930814890000) (lf 909828284765110320) (lf 85837127663781805736280076)) (node (lf 532543) (lf 8855364982673246896156) (lf 532543) (lf 532543)) (node (lf 876611) (lf 1099000914021089292) (lf 876611) (lf 876611)) (node (lf 139104664395965) (lf 7453313342881852227592) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1105927) (lf 3391763) (lf 8707773006888699510796) (lf 1105927)) (node (lf 1035923583015338118) (lf 105558217089088) (lf 8707755023276515573828) (lf 1035923583015338118)) (node (lf 129206509461643) (lf 9298023806540972556346) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846250155) (lf 1004423674591936554) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731956871) (lf 3260743) (lf 97859890708516) (lf 9731956871)) (node (lf 7583703087) (lf 1080987066810892384) (lf 7583703087) (lf 7583703087)) (node (lf 8929206032956583854226) (lf 1117010363385823308) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846332147) (lf 1062972120760156228) (lf 16846332147) (lf 16846332147))) (node (node (lf 1499287) (lf 3457393) (lf 909818389160394790) (lf 1499287)) (node (lf 16711622839) (lf 1135023663994601488) (lf 16711622839) (lf 16711622839)) (node (lf 68725718605901) (lf 122604673597448) (lf 68725718605901) (lf 68725718605901)) (node (lf 141303956185273) (lf 6936642379230459625480) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 8117288054694580748428) (lf 927831143905607708) (lf 990902974870536240) (lf 8117288054694580748428)) (node (lf 141300197728441) (lf 9150593952646429409308) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990851) (lf 909808494965243924) (lf 1990851) (lf 1990851)) (node (lf 2105595) (lf 8560199052099731406856) (lf 2105595) (lf 2105595)))) (node (node (node (lf 7305658333200028598407) (lf 3178789) (lf 990873288056274964) (lf 7305658333200028598407)) (node (lf 3825508361) (lf 1116999922857476160) (lf 8707809069770579001418) (lf 3825508361)) (node (lf 59929625468941) (lf 116561118068800) (lf 59929625468941) (lf 59929625468941)) (node (lf 139104396091621) (lf 120952655151152) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10035244966473436872712) (lf 3539279) (lf 1044932977064558628) (lf 10035244966473436872712)) (node (lf 16308953267) (lf 8264843985735028801552) (lf 16308953267) (lf 16308953267)) (node (lf 9003002017000365523092) (lf 1135023668155351118) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1675407239156768868) (lf 990902975072010314) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 101165808402580) (lf 3375485) (lf 8117450189224807006246) (lf 101165808402580)) (node (lf 138001260109995) (lf 8855220867485170778140) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103053766813) (lf 1004418174752014344) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980599003) (lf 1062924286098178056) (lf 16980599003) (lf 16980599003))) (node (node (lf 1826977) (lf 864786790262095907) (lf 8560172053591711318066) (lf 1826977)) (node (lf 1459221259950268482) (lf 116559910109230) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 15638241477) (lf 12818186276) (lf 15638241477) (lf 15638241477)) (node (lf 8658067577) (lf 801717702841630732) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 1597573) (lf 9482761497348356702400) (lf 1044912086343614476) (lf 1597573)) (node (lf 12953329821) (lf 100066497495094) (lf 8117477220718175928376) (lf 12953329821)) (node (lf 14430036103) (lf 9298167915131978907694) (lf 14430036103) (lf 14430036103)) (node (lf 1908841) (lf 120952655151140) (lf 1908841) (lf 1908841))) (node (node (lf 13624270987) (lf 3309875) (lf 8560090972305744085012) (lf 13624270987)) (node (lf 15771984011) (lf 116562058567758) (lf 15771984011) (lf 15771984011)) (node (lf 16175079631) (lf 8265105220901695832128) (lf 16175079631) (lf 16175079631)) (node (lf 16040911023) (lf 1062972119552196658) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161207443) (lf 3277149) (lf 990899676335603748) (lf 14161207443)) (node (lf 134153036562580) (lf 9297996761853464100880) (lf 134153036562580) (lf 134153036562580)) (node (lf 23086432342) (lf 1080987070099226720) (lf 23086432342) (lf 23086432342)) (node (lf 8121147495) (lf 1044957723861254236) (lf 8121147495) (lf 8121147495))) (node (node (lf 51129237069845) (lf 864780748316999696) (lf 8560172049193664806954) (lf 51129237069845)) (node (lf 16980091067) (lf 927827290380402716) (lf 16980091067) (lf 16980091067)) (node (lf 1843297) (lf 891789698409218060) (lf 1843297) (lf 1843297)) (node (lf 114852675792889672121417788) (lf 1098953083654111240) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 2483134469) (lf 3326217) (lf 7305793435686459179020) (lf 2483134469)) (node (lf 1368103) (lf 116561320296506) (lf 7748542341442337062972) (lf 1368103)) (node (lf 58829174317131) (lf 1008922876978135094) (lf 58829174317131) (lf 58829174317131)) (node (lf 7315742763) (lf 1004418176765280294) (lf 7315742763) (lf 7315742763))) (node (node (lf 10537246859) (lf 3506497) (lf 828753594659684388) (lf 10537246859)) (node (lf 91277957943850287122169870) (lf 138552693776508) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 102158438020456222074355730) (lf 1008919572671742028) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 141303419347177) (lf 891820484734795844) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10537312389) (lf 3211625) (lf 1062970465587003428) (lf 10537312389)) (node (lf 7010591510958326464662) (lf 1134986279256686608) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733373595) (lf 9298167939321234718810) (lf 121510733373595) (lf 121510733373595)) (node (lf 8121147509) (lf 7231754255613330292744) (lf 8121147509) (lf 8121147509))) (node (node (lf 103914386186381) (lf 1080971122617221136) (lf 1098979471933243440) (lf 103914386186381)) (node (lf 1581247) (lf 981901277469032476) (lf 1581247) (lf 1581247)) (node (lf 1892581) (lf 1004393986301149204) (lf 1892581) (lf 1892581)) (node (lf 9445872513900345000124) (lf 8707691939896383438856) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4764852231) (lf 3293461) (lf 8560280119092047478796) (lf 4764852231)) (node (lf 3825524773) (lf 116561320345664) (lf 8560199085085080240196) (lf 3825524773)) (node (lf 1053955576127045770) (lf 1008908577555447866) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 68727060930667) (lf 122608163455024) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13892706443) (lf 3244363) (lf 108856349163556) (lf 13892706443)) (node (lf 4362477585) (lf 1135030264486920288) (lf 4362477585) (lf 4362477585)) (node (lf 121510330785941) (lf 1135026961187029068) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577880243) (lf 909835982755938374) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282159239) (lf 3178869) (lf 1062940778772693030) (lf 12282159239)) (node (lf 16711688377) (lf 8265123208911926280208) (lf 16711688377) (lf 16711688377)) (node (lf 53332555702301) (lf 105012487651336) (lf 53332555702301) (lf 53332555702301)) (node (lf 1121531563521933496) (lf 9002677715489687502856) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8117414157133615890572) (lf 981874339434151964) (lf 1044950569250865200) (lf 8117414157133615890572)) (node (lf 1153027620231151776) (lf 954863188238057518) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7315726437) (lf 990873288258060308) (lf 7315726437) (lf 7315726437)) (node (lf 2105535) (lf 9002956938666584981512) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1188959098322862084) (lf 3309861) (lf 747678905225494548) (lf 1188959098322862084)) (node (lf 7046897713) (lf 14227701795) (lf 9003074068540780544074) (lf 7046897713)) (node (lf 1695823) (lf 1080969471202000960) (lf 1695823) (lf 1695823)) (node (lf 1135039063399416036) (lf 127558314950704) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9731940489) (lf 3277139) (lf 882806686598234148) (lf 9731940489)) (node (lf 8929061901273685835922) (lf 7084333429808762830864) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7986667603) (lf 9150548944137946316878) (lf 7986667603) (lf 7986667603)) (node (lf 139104664576213) (lf 1062960575552520266) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1269787) (lf 3539325) (lf 7748542329347709157414) (lf 1269787)) (node (lf 9224227824150619963546) (lf 9150404801462079504412) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103053717661) (lf 1044909887320743944) (lf 139103053717661) (lf 139103053717661)) (node (lf 16846250203) (lf 6936723444023752441864) (lf 16846250203) (lf 16846250203))) (node (node (lf 1826971) (lf 95668450983982) (lf 8560181060790966075442) (lf 1826971)) (node (lf 11953940561512599404548) (lf 1080959575597350958) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1099008067021611204) (lf 122607492284452) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 8658034801) (lf 909804095509135372) (lf 8658034801) (lf 8658034801)))))) (node (node (node (node (node (lf 286725) (lf 8657838145) (lf 1098955282677268492) (lf 286725)) (node (lf 1826959) (lf 981880387217866798) (lf 9002956961756329164850) (lf 1826959)) (node (lf 56630687948871) (lf 9298086850338686091310) (lf 56630687948871) (lf 56630687948871)) (node (lf 6912794663) (lf 107758515421220) (lf 6912794663) (lf 6912794663))) (node (node (lf 1187977) (lf 3244331) (lf 846758097833033748) (lf 1187977)) (node (lf 10920940896786848202760) (lf 119857706909772) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 12322920488879339945998) (lf 8043708263219759530048) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7584210991) (lf 134155384815664) (lf 7584210991) (lf 7584210991))) (node (node (lf 3422724115) (lf 3227993) (lf 1098979471933243428) (lf 3422724115)) (node (lf 16443220147) (lf 8043564121643404345360) (lf 16443220147) (lf 16443220147)) (node (lf 135804116164807) (lf 9298140911126400680014) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980582645) (lf 990907373118521426) (lf 16980582645) (lf 16980582645))) (node (node (lf 10537361555) (lf 3539327) (lf 8707854085975643488294) (lf 10537361555)) (node (lf 68723570860061) (lf 8855274910680699322396) (lf 68723570860061) (lf 68723570860061)) (node (lf 1135028616763703452) (lf 1099000913752653832) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 68727732084845) (lf 8560054936911655288840) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1204363) (lf 3227907) (lf 7453313345080875483148) (lf 1204363)) (node (lf 12953329809) (lf 1008906383028650038) (lf 8707908139066776682552) (lf 12953329809)) (node (lf 13356277897) (lf 837769591349788726) (lf 13356277897) (lf 13356277897)) (node (lf 13282196226605860044900) (lf 129755190755364) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1155085) (lf 3359035) (lf 7305793440084505690132) (lf 1155085)) (node (lf 15906349197) (lf 1117005970372755534) (lf 15906349197) (lf 15906349197)) (node (lf 1974417) (lf 9150566950839874437184) (lf 1974417) (lf 1974417)) (node (lf 70926084186217) (lf 1004411580903374904) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1220629) (lf 3440993) (lf 945864778902454308) (lf 1220629)) (node (lf 65424633258023) (lf 8043645186436697161744) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398212635) (lf 1135043459767304312) (lf 51133398212635) (lf 51133398212635)) (node (lf 16712130803) (lf 1062977062656868447) (lf 16712130803) (lf 16712130803))) (node (node (lf 33537050976269) (lf 927831143100301328) (lf 945853783786012720) (lf 33537050976269)) (node (lf 12953559197) (lf 1080949679992700956) (lf 12953559197) (lf 12953559197)) (node (lf 843877) (lf 990868890211549196) (lf 843877) (lf 843877)) (node (lf 139105067180221) (lf 7453286321284087955464) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 9463472261) (lf 3326221) (lf 8707745985290935238668) (lf 9463472261)) (node (lf 56628540137479) (lf 1008913531397734458) (lf 8560235109484052758588) (lf 56628540137479)) (node (lf 99740291233317385855918146) (lf 7600923351756606799930) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040960235) (lf 1099000915765919782) (lf 16040960235) (lf 16040960235))) (node (node (lf 702640716170477700) (lf 3227973) (lf 990883183660941348) (lf 702640716170477700)) (node (lf 855780147877691534) (lf 1135024766928781398) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 120410819158163) (lf 123159530176588) (lf 120410819158163) (lf 120410819158163)) (node (lf 1990771) (lf 945863680263340100) (lf 1990771) (lf 1990771))) (node (node (lf 1745045) (lf 3260781) (lf 6936741474914936373286) (lf 1745045)) (node (lf 1515577) (lf 8855364976076177129488) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675162) (lf 127558314950719) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658034793) (lf 8559919828922833928200) (lf 8658034793) (lf 8658034793))) (node (node (lf 121506840682637) (lf 819744752848519196) (lf 1098981670956531760) (lf 121506840682637)) (node (lf 35738222010417) (lf 8043744272225569259548) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925351) (lf 1004400583371014164) (lf 1925351) (lf 1925351)) (node (lf 1056879) (lf 8117450172732132589576) (lf 1056879) (lf 1056879)))) (node (node (node (lf 11208302727) (lf 3490077) (lf 81367081975828) (lf 11208302727)) (node (lf 7046832167) (lf 1008911880586788928) (lf 9002956971651933814852) (lf 7046832167)) (node (lf 42336231399437) (lf 1080980471284629562) (lf 42336231399437) (lf 42336231399437)) (node (lf 110016824881924623630630988) (lf 108858027065392) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1187857) (lf 3391821) (lf 129749620228132) (lf 1187857)) (node (lf 32439284424723) (lf 1135039060579942512) (lf 32439284424723) (lf 32439284424723)) (node (lf 121510330671253) (lf 1135039055815114828) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007157) (lf 1004423676470984774) (lf 2007157) (lf 2007157))) (node (node (lf 12416376969) (lf 3342709) (lf 8117396146029278461990) (lf 12416376969)) (node (lf 67624059232307) (lf 9298239956233342550032) (lf 67624059232307) (lf 67624059232307)) (node (lf 12839492374438441861148) (lf 882780300131205128) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8389615707) (lf 846751500763168776) (lf 8389615707) (lf 8389615707))) (node (node (lf 188431) (lf 1080953531236483100) (lf 1099005860212703280) (lf 188431)) (node (lf 614467) (lf 954868685796278318) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 1062972117538930708) (lf 7315693637) (lf 7315693637)) (node (lf 2023663) (lf 666609713080860684) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 155659) (lf 17249050817) (lf 828739301008605196) (lf 155659)) (node (lf 4362346525) (lf 1080971124630487086) (lf 8117414170323392626744) (lf 4362346525)) (node (lf 12027736546106338197510) (lf 1080980470479323182) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638257831) (lf 122608834625572) (lf 15638257831) (lf 15638257831))) (node (node (lf 2885902347) (lf 3359023) (lf 990873288056373268) (lf 2885902347)) (node (lf 10994736874783047434250) (lf 131952334995532) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 13893197967) (lf 963886881375436864) (lf 13893197967) (lf 13893197967)) (node (lf 16175194347) (lf 1004410480989077554) (lf 16175194347) (lf 16175194347))) (node (node (lf 5570453523) (lf 3391835) (lf 990895278289027108) (lf 5570453523)) (node (lf 16443187349) (lf 9297942718657935556624) (lf 16443187349) (lf 16443187349)) (node (lf 999917328870719638) (lf 1080981572541087830) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104664461525) (lf 1062964968028889170) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12550627475) (lf 734172510832263184) (lf 909820588183650346) (lf 12550627475)) (node (lf 12953559227) (lf 7600923335263932383260) (lf 12953559227) (lf 12953559227)) (node (lf 778331) (lf 122604942032908) (lf 778331) (lf 778331)) (node (lf 68727329366109) (lf 882780298319101960) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1597587) (lf 3318163) (lf 7305757406889440149516) (lf 1597587)) (node (lf 319523) (lf 1135007172595253302) (lf 7748515319844572790844) (lf 319523)) (node (lf 1908933) (lf 7896071254737473241142) (lf 1908933) (lf 1908933)) (node (lf 136905372803301) (lf 134148203995172) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 42332338626565) (lf 3277117) (lf 8707745989688981749780) (lf 42332338626565)) (node (lf 129754989936780) (lf 119860996104282) (lf 129754989936780) (lf 129754989936780)) (node (lf 63228026216531) (lf 9298167925027583557696) (lf 63228026216531) (lf 63228026216531)) (node (lf 13577312605488510992432) (lf 1098983324787834936) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1243008891726479364) (lf 3539297) (lf 990902974870536228) (lf 1243008891726479364)) (node (lf 93696104730989123407757334) (lf 9298023783451228373008) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104575551798932480008470554) (lf 9298140915524447191126) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16577880279) (lf 1099008059235991647) (lf 16577880279) (lf 16577880279))) (node (node (lf 85835946946058649289785356) (lf 963859940119330832) (lf 846777889042399280) (lf 85835946946058649289785356)) (node (lf 2072765) (lf 7896134290838605381660) (lf 2072765) (lf 2072765)) (node (lf 876647) (lf 1062926485121916940) (lf 876647) (lf 876647)) (node (lf 141304224653501) (lf 9002812823478508863496) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 13221601413) (lf 3457297) (lf 8707754992490189996044) (lf 13221601413)) (node (lf 127005875298439) (lf 1135014320964337722) (lf 9003056046445689634876) (lf 127005875298439)) (node (lf 99740291233317385788735498) (lf 8265006138411358617658) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943819) (lf 1004410480452206634) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301739535) (lf 3162439) (lf 93461709930532) (lf 5301739535)) (node (lf 8781505959233624260750) (lf 1117012567442522202) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929206034056162730178) (lf 981902372551442508) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7852679219) (lf 1044942872669577284) (lf 7852679219) (lf 7852679219))) (node (node (lf 5838921751) (lf 3375473) (lf 828753594659766310) (lf 5838921751)) (node (lf 8120705081) (lf 1008922874427998224) (lf 8120705081) (lf 8120705081)) (node (lf 53332555817037) (lf 1004384089891045384) (lf 53332555817037) (lf 53332555817037)) (node (lf 136905775456441) (lf 6124985639985762959368) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 121508719730837) (lf 878307490923020316) (lf 1062957271447273520) (lf 121508719730837)) (node (lf 96718788228421268288241696) (lf 9150566931048665137180) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990891) (lf 1004410478975811604) (lf 1990891) (lf 1990891)) (node (lf 974959) (lf 8560181037701221892104) (lf 974959) (lf 974959)))) (node (node (node (lf 11208417415) (lf 3473695) (lf 891794094777729044) (lf 11208417415)) (node (lf 3825606693) (lf 1080969471201927232) (lf 9003056050843736145988) (lf 3825606693)) (node (lf 59929625468997) (lf 9298239979323086733370) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104396091627) (lf 115461539381296) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10035172900632860393480) (lf 3408207) (lf 909824986230177828) (lf 10035172900632860393480)) (node (lf 11289920815357025861650) (lf 7084252365015470014480) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 990909030104334484) (lf 1008922878588747854) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1675407239156768882) (lf 1062958370959122502) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 12416458889) (lf 3539321) (lf 8117414160427787976742) (lf 12416458889)) (node (lf 94905178124558541550665754) (lf 783712102170083356) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890977949) (lf 909801897895477256) (lf 123709890977949) (lf 123709890977949)) (node (lf 8255135803) (lf 945830694041714696) (lf 8255135803) (lf 8255135803))) (node (node (lf 1319063) (lf 1135014318951071772) (lf 8117414167024857743410) (lf 1319063)) (node (lf 1663171) (lf 9150449847353957941294) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 105014769303588) (lf 6778560549) (lf 6778560549)) (node (lf 1958079) (lf 8707529812508821061644) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 1138821) (lf 17248952545) (lf 909804095509233676) (lf 1138821)) (node (lf 6510092321) (lf 837769597188259894) (lf 8560172056890246201400) (lf 6510092321)) (node (lf 15503843527) (lf 9298122879135705120814) (lf 15503843527) (lf 15503843527)) (node (lf 16577781927) (lf 115461539381284) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476770955) (lf 3162419) (lf 6789203541226405904404) (lf 11476770955)) (node (lf 15772016811) (lf 136352529055820) (lf 15772016811) (lf 15772016811)) (node (lf 1843407) (lf 1117009268706312256) (lf 1843407) (lf 1843407)) (node (lf 16040943823) (lf 1004423675128807474) (lf 16040943823) (lf 16040943823))) (node (node (lf 12013707411) (lf 3539291) (lf 891820483057057828) (lf 12013707411)) (node (lf 1098981675520901268) (lf 837748700628860944) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 8120967255) (lf 1080983771564343386) (lf 8120967255) (lf 8120967255)) (node (lf 9298276040563618513108) (lf 1098993765584724050) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14698373275) (lf 819744752043212816) (lf 1098971775351783466) (lf 14698373275)) (node (lf 12685107357) (lf 8855301932278463594524) (lf 12685107357) (lf 12685107357)) (node (lf 1827035) (lf 1004403881369075724) (lf 1827035) (lf 1827035)) (node (lf 114852675792889672658419804) (lf 990866690986606600) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 2483101701) (lf 3178761) (lf 8560136003903971360780) (lf 2483101701)) (node (lf 1400995) (lf 878307492936286266) (lf 7453376421863937851452) (lf 1400995)) (node (lf 127556637982856) (lf 963870381587398710) (lf 127556637982856) (lf 127556637982856)) (node (lf 1117024664621465828) (lf 1004410480183771174) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 9887797112474035109892) (lf 3408193) (lf 9003056024455457079316) (lf 9887797112474035109892)) (node (lf 26941189349415) (lf 131955623329859) (lf 26941189349415) (lf 26941189349415)) (node (lf 12470404365078690807826) (lf 116562057609292) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 132507192107241) (lf 891816085010505788) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14295408787) (lf 3309923) (lf 1044950569250865188) (lf 14295408787)) (node (lf 135802102669479) (lf 1008885487811264528) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139091) (lf 9150666042126304673878) (lf 138003542139091) (lf 138003542139091)) (node (lf 16577650871) (lf 630578717843881992) (lf 16577650871) (lf 16577650871))) (node (node (lf 85837127663780156267462668) (lf 1008895936393117712) (lf 945857082320945200) (lf 85837127663780156267462668)) (node (lf 516155) (lf 9150512887853136592924) (lf 516155) (lf 516155)) (node (lf 876579) (lf 105013292859412) (lf 876579) (lf 876579)) (node (lf 139104127525053) (lf 7748461248061741924360) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1543577607) (lf 3178773) (lf 9002920912068589207564) (lf 1543577607)) (node (lf 1035927981061849222) (lf 107215269232704) (lf 9002902928456405270596) (lf 1035927981061849222)) (node (lf 129207314768011) (lf 927843783054819386) (lf 129207314768011) (lf 129207314768011)) (node (lf 15772246187) (lf 1044957720505810986) (lf 15772246187) (lf 15772246187))) (node (node (lf 11745239183) (lf 3342663) (lf 101158828245028) (lf 11745239183)) (node (lf 35737416622097) (lf 1080987068958376032) (lf 35737416622097) (lf 35737416622097)) (node (lf 8929206034056095482002) (lf 1135024762163740748) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443662547) (lf 1098986074036666436) (lf 16443662547) (lf 16443662547))) (node (node (lf 1761431) (lf 3482023) (lf 945847186716229670) (lf 1761431)) (node (lf 12953526455) (lf 8043744265628499492880) (lf 12953526455) (lf 12953526455)) (node (lf 51133398229021) (lf 860278797419986952) (lf 51133398229021) (lf 51133398229021)) (node (lf 1153058410315284712) (lf 7231790284410349322248) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 8117414157133615939732) (lf 927848736091652124) (lf 1044946171204288560) (lf 8117414157133615939732)) (node (lf 869299194305118368) (lf 9298167905236374257692) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1990819) (lf 1004413777510744084) (lf 1990819) (lf 1990819)) (node (lf 2105591) (lf 8707773004689676255240) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1122313) (lf 3195173) (lf 1044916484390027284) (lf 1122313)) (node (lf 7046897701) (lf 1135012670153392192) (lf 8560280153176907939914) (lf 7046897701)) (node (lf 12249124504285601153092) (lf 963875879145537600) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16175177957) (lf 122610311200816) (lf 16175177957) (lf 16175177957))) (node (node (lf 10035244966473436856328) (lf 3162451) (lf 1062947375842476068) (lf 10035244966473436856328)) (node (lf 12550824083) (lf 8855139796094808195088) (lf 12550824083) (lf 12550824083)) (node (lf 1098999269653250196) (lf 8043744299713359953998) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139104933028083) (lf 1004423676739420234) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 101165137297544) (lf 3391869) (lf 8560172046994641551398) (lf 101165137297544)) (node (lf 7010609527555859234970) (lf 9297942725255005323292) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103322218709) (lf 990866691188293640) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980598971) (lf 1098953083654012936) (lf 16980598971) (lf 16980598971))) (node (node (lf 1269911) (lf 864786796906020910) (lf 8707746006181656166450) (lf 1269911)) (node (lf 1459208065340948484) (lf 963865983540887598) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 16443613413) (lf 14965669924) (lf 16443613413) (lf 16443613413)) (node (lf 8658067569) (lf 828739301008506892) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 1138823) (lf 3162371) (lf 1062926485121531916) (lf 1138823)) (node (lf 15100813469) (lf 107214598144054) (lf 8707773031077955321912) (lf 15100813469)) (node (lf 127008023109831) (lf 9150666020136072118318) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642343) (lf 122610311200804) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11476885643) (lf 3326259) (lf 8560117993903508357140) (lf 11476885643)) (node (lf 8633913991695749628042) (lf 963883583041880142) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15101190289) (lf 8855401031261475225664) (lf 15101190289) (lf 15101190289)) (node (lf 16040714415) (lf 1099000916571226162) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013756563) (lf 3342685) (lf 1044942872669356068) (lf 12013756563)) (node (lf 1499191) (lf 864770298393133072) (lf 1499191) (lf 1499191)) (node (lf 23086432352) (lf 1117015867118256224) (lf 23086432352) (lf 23086432352)) (node (lf 8121147479) (lf 1062970465587028060) (lf 8121147479) (lf 8121147479))) (node (node (lf 33537051025421) (lf 864770297789153296) (lf 8560181056392919564330) (lf 33537051025421)) (node (lf 139100906021021) (lf 116558702149660) (lf 139100906021021) (lf 139100906021021)) (node (lf 12987084341976450695200) (lf 1004411577950584844) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 114852675792886373586534460) (lf 6789203534629336137736) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 4630618117) (lf 3178765) (lf 7453367388276404027404) (lf 4630618117)) (node (lf 3691372583) (lf 963877535123947578) (lf 8560199080687033729084) (lf 3691372583)) (node (lf 43435877294091) (lf 1080980471016194102) (lf 43435877294091) (lf 43435877294091)) (node (lf 7449960523) (lf 1004423674323501094) (lf 7449960523) (lf 7449960523))) (node (node (lf 86321394720901) (lf 3522881) (lf 846767993437601828) (lf 86321394720901)) (node (lf 91277957943850287122137102) (lf 981902379597906006) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 120410953392339) (lf 1117005965339246668) (lf 120410953392339) (lf 120410953392339)) (node (lf 16175177961) (lf 1004411581708681284) (lf 16175177961) (lf 16175177961))) (node (node (lf 1286293) (lf 3260777) (lf 1062977062656868388) (lf 1286293)) (node (lf 9076653869361651925158) (lf 954876380364521488) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003542139035) (lf 9298276025712291807322) (lf 138003542139035) (lf 138003542139035)) (node (lf 8121147497) (lf 7305541231908302716936) (lf 8121147497) (lf 8121147497))) (node (node (lf 121506572230797) (lf 1116999919636250640) (lf 882808885621522480) (lf 121506572230797)) (node (lf 1564859) (lf 1008922875233304604) (lf 1564859) (lf 1564859)) (node (lf 1925349) (lf 105013292957716) (lf 1925349) (lf 1925349)) (node (lf 9445872513899808129212) (lf 7231970428395444469768) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4764917767) (lf 3326229) (lf 8707854071681992327180) (lf 4764917767)) (node (lf 2617548809) (lf 963875884313002048) (lf 8707773037675025088580) (lf 2617548809)) (node (lf 1053962173196812426) (lf 1080966172667117626) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129722712141) (lf 107764957872176) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 11745222791) (lf 3260747) (lf 111055640854564) (lf 11745222791)) (node (lf 7583834161) (lf 1117024657037197347) (lf 7583834161) (lf 7583834161)) (node (lf 134704470319301) (lf 1080987063388209228) (lf 134704470319301) (lf 134704470319301)) (node (lf 16846315731) (lf 1004413780866187334) (lf 16846315731) (lf 16846315731))) (node (node (lf 14429642887) (lf 3195253) (lf 1098969576328527910) (lf 14429642887)) (node (lf 2039993) (lf 8855446040869469945872) (lf 2039993) (lf 2039993)) (node (lf 68725987057693) (lf 74773166424072) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153058410315186360) (lf 747672307484622856) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 270363) (lf 981891931620196380) (lf 1044956066809086000) (lf 270363)) (node (lf 1153027620231119008) (lf 7084387489496965791790) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7852597349) (lf 1004423673115541524) (lf 7852597349) (lf 7852597349)) (node (lf 2056439) (lf 8560280116893024223240) (lf 2056439) (lf 2056439)))) (node (node (node (lf 9731907719) (lf 3326245) (lf 8560036929110215540756) (lf 9731907719)) (node (lf 7046832137) (lf 14228676684) (lf 8707908158857985982556) (lf 7046832137)) (node (lf 61028197556295) (lf 1116998268757835840) (lf 61028197556295) (lf 61028197556295)) (node (lf 1957999) (lf 129755190755376) (lf 1957999) (lf 1957999))) (node (node (lf 10805715085) (lf 3293523) (lf 909828284765110308) (lf 10805715085)) (node (lf 12685090995) (lf 783705505100316688) (lf 12685090995) (lf 12685090995)) (node (lf 5839151127) (lf 9298122896727891165262) (lf 5839151127) (lf 5839151127)) (node (lf 16980549875) (lf 1062960569982378058) (lf 16980549875) (lf 16980549875))) (node (node (lf 3959660571) (lf 3359103) (lf 8117477210822571278374) (lf 3959660571)) (node (lf 9224227823600260169882) (lf 7084387479601361141788) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135030266232520916) (lf 1044957718224109576) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16846250171) (lf 7231871349203642138632) (lf 16846250171) (lf 16846250171))) (node (node (lf 1237135) (lf 107214061273134) (lf 9002902918560800620594) (lf 1237135)) (node (lf 15369674949) (lf 1116988373153185838) (lf 15369674949) (lf 15369674949)) (node (lf 1892455) (lf 105015708942372) (lf 1892455) (lf 1892455)) (node (lf 8658034785) (lf 945832893064970252) (lf 8658034785) (lf 8658034785)))))))
set_option maxRecDepth 524288 in
private def p36151 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x83c1c193dd82fe06ca9edc0d304114f66108892f036621a64608868a7af08840b853d58eee0de29e9c6910d1e17629e8c3c102aa0cf27acc92712d725b44b54f3b8186076a798cf3b1eb206ac0d68f309eb33d640d38f44a79f183c31b4f3b9eaa3cec0d48fc0a79b11942399056a7971f5c3ef87b8a7930f8c021812d26ee0fea269c6e309a54f1e1f883eb09e54f160c480bd03a54f0e40586790f754f062cc87330836144a9dfc599106a4ea43998512a77b08940ba44d38246134a9ddc80b25fa4e942ec53b987de195c2ec53b78b2a089440685a486f70efc1bd53b583da07dc0b853b3844a16929d8c63d011616ec1478939111b22cc44653af843207dc0eb53ad823213529d5d3a52753019c12b53a78b2e166426753a58c2e184c3f842ed84660bb29d1c21902e14e8616d8beea73f2f0c6348383192d4e761f8811909a54e6e3bb837aa73331fc5d4838318c14bf640592fc87b7203c1ed539787e2134a41dc92110754e5611a860f04a54e4e1de8223074a0f6a955c0cd07721a1c40193110d66223e955888ea723033415f437d877e0df29c7c3bf0eee0df2166c3c30599417e16490558d3a1a642ec504389f61472248c437092210821efc81b07bd40fe81f90552086119482f5055a07e41542319046a71b17841fd505588d240fe82a905308de40fa9c5c7df0faa1d7a9c4c7f70f354e1e0ab8510905f0f9c322882f270149ae235846724d54e1601f937ea70707b40fb8172a70308c40488290a6ff179c1fe48cb9242232a9bec1ed03ee05e29bdc10900824b249bcd2c102592176490885ca6ef233442fc8b310bd4dd623784711e914dce2e385c90f0520d630c8834a6e317c43079320a6df0ef440d822907b54db640d936b84520f729b4c68707760b6c06682bca6cf1fdc3b386650aaa1e74358936592ee25e44a843ab87564d8e40783dca6c31fec1e7535f8b1a200c2cf535d844e0f723e1c0c3017a1f0c0358030a6b7179401b92e0a6b317943c8866ca6af4aa443a53558d9e041c09682ed26a7225c42b5351a64220243f8534f87da166c2cc8420a69b1d3c3aa87f0a6970244147489792e2225a9a4c2d505be2bf29a3d3470bda17a49385347a2421794891534584e209948605343a1b6097c8a9417b8bb21bdc33e417782ee07bc0bd5341828e13da99fc12309ad0cb61dc832c907320e44625303876a4c0a1fcc03907f14cf61f6806d01c6108299dc33110694ce604c845aa66f06340c4845aa66b0ed4401930526224cce45a93319302223a997d06704be41f2996c58d0b3e06c4995c92510c725e4431532982ae05e2993c8030b1a1a1424493258d664c8e95588eca6431dcc3b885d884ab08d412a531f8132117241ac23510694c761de83dea63717cc3a98636a633079407953178eea15d43df5315830214ca989c68705aa1aca988c687047e0afa987c09908bd4c363bc84c50a8d4c2e1d987c0a613163410b93030b3e4c1e45e892b925a24aa982c3b906924c0e10b83d2a6030ee411f8687057e079c19752ff8ede06141b752fd8d1e1fc297dc5950af216920eec62d0ead076e0ed81ed03b94ba62dd92e90cd94be6303806108214bde1108178a5eb21dc41cc97310714bce07e80c68ec312b4276475d8ec21f5c3ae52f1928a21e2977c78f08ea19b2976c82111854bae2dd92e9928225c449852e78f1e1bca972c22d007a08ea971c63b0cd54b86116823aa5bf18f433552dd843205d296dc3f90cda4b66463894592d2251296ac7910de5221696a8884a5af1cdc0b0834091b3236496ac97111854b4e0d480b6a5a305a40b18208a59f17ac02183fca59b17542e08402a5971af435b87f0a59317b411d52c78e6e058428852c581ea25dc4bc884aa58704bc960c87b10b7253442d52bf83d6243c4bc886ca57b02dc46c8971107d1d363a687510fe14aee34a82cca5731dd42a352b587de4ad219ac60f066a01bc12b52b78c7611a433652b58cae028c22e4113822a044c10452b3912e25c44ae52b187860b2a944c59b0d3e12523e1c1bb038602f4104811325111f063e087d50f854a2611a80c7006206ec0e19288a54b002400192a4a55f05541a98170a55b1f4c359897f255726044a748cf92e22362410c821119d4a9e0038005254d23a64ab88e891c30fac47050d38c7a18ec86952a992e2221246dc8d111b54a8631e92a0927b11a48e548fd82ae0822415c82b11f92096412893ca54f0d9436782ee913720ac44d48d1904a2342952c63b08954a8e46e896911f54a864a0866c905f112c417888aa53f1fdc35948e18bf613ac20142c787860b1a417c82f11c14a7644c888792d2221a94dc0f7253324a4427c957109d4a5e0ad815f00614a560ae815900614a4e0a9815100610f761de83dca5231dd40c6854696a7033416b80f4906b01cc12b43d1876a0f42419c6871006163c06682150b3e248c49488351066243442789550a6603cc23686b096972d4c5a7851716954a3e10c815502f14856947921f08e64852947c46d08ce4862916c47324594a360f881f903b14a2e3ee87d505320df24dec9bd14e2268416d89fa937b4a2c50782d713794a2e16c82e313294a260378208a50f0b641718b0ca50b013c20143f787c60fda941d283250a00cc01b8fe6a50b4a0c7a6803d1e614a0e01a803b00823cca940c217079d) (ReplayFast.packedGroup 6 0x51a63b38532a8cf22cc4bd5465843205040ea546392b21acaa30c1970f02152235ac7e70a251abe35a87c70d5d517e108859ea8bb083ca2dc80507a1516642888bca8af15eca1f5455900e0f42a29c1a92121514640383d1260f4c1c2cf544f82aa05d2a26c0cf090d512e42780f4a89325543595447836a4cac2cf54458eea1522a21c8bf12b5510640f88c2a87f087c2d2543d8d0a1acaa1dc59f287324ac4ac543791da2122a1ac695256150ce34f92b0a8631a3415f542f91da1222a16c60f275150ae07a93e30d6521964278864a85320ac464542783fe05e2a12c79d129a2492a11d415253203d2a10c26d21c90f7e1de83dea83f232c437541d843a4c72032c06300ca0822a0dc82d10dd50662f88636a81f088c98e529ba5365052a01c1eb12694fd607986b127c7214c4ad53bf8bd650029ddc5f1279d4ec620a8512a7571d9c4b45391819e03d29c6d0db0bd643a29c2c0db058d4dfe34a82c8a6f71e6c2f2879ca6e308d49dd47c3809a1f0a9b0c231276105ee2fb817aa5b70f8c96d48338a9e20ca165c23505954d5611a940ea69708d49df505f8786417a9a4c23527554d161199354a65b0844996530185aa4c029a1c23527e94aae17092aaa66b4d149a15315806a04b2988c2df26694b9e2f292e6a61317b496a52ef8bca4bba982c2d526214bf61da9308a5930efca0152818b2a4f8a935c46d24d52d4e2399384930f00e49c649858ee64bf2417c091105d260e1dd939093030b849a4497f846a4dc24bcc3b526c125de116937a92e70f8c9bf43f987c60fe24b8c645269525a62c7931492c7010496449578bda4b82496c8072609077639481dc87a70ed41e942bd87760af2146c23105190a461188290851f08c4147444f87ce113a490c21316a5167e2c6859e88170f94205441187ca1042197c3b9065d0afe1dd82be88970f9c225432b87720caa145c23105150bbe11982ee85d708cc1754915876a4a021e7c3b5079d0f361da83cc87970ed41e548c180860fda1fac3e307e90ff61f183fc89730fa425c440d87ca1032207c3e5081d104e1f28412896b0fa425a44bd87d212f225bc3e9096d14be2c7852e8a67163c29944878b26121a296c58f0a5921564608854917f230445f48a59182229244ac8c11129214e460885283d724b40f54867925a219a475c92d11d523ce49688f2916724b448a4851925a2142009c8b3002521fe459887e908f22cc423483d916620f244fc8b3113d20b6490882c9217248448548459242211247fc92111fd25564ab895491e3255c478489192ae2242088c979022125364bc8976921f25e448748e792f2239a454c979115124ce4c0893290632604418490d93022432476c98111d9229e4c088a6927325344b1491d929a2472484c94d121122be4a688ae923725a448d48dd92d22372420c969108124164b9890490e725c4439481f92e2207a47bc97111ed1f4e4c187d2926f261c3e94935930a1f4a499c97f0fa516ee49a85ba926324cc2dd4873926216ea438c9390b7521be49b85ba83d721c40f5486b90de07aa42ac87303d520c643581ea8223215408840139062004a416c82d002520a64148012904f209c00948239046004a40fc81f002508ee11685e50475505e02884e708050dce1db837286df0edc1b74371876e0dc2298c58f0a6112162c984848907164c24144898b261222224c3e7089111361f3844c888f0f9c22344bb87d212ea9f9c3eb27e54fb62cb93eca7ab0efc9ea52b98b2e4ae21edc3bd07b50f7e11483dea76716549d953a9846a4ea2942c3eb25094e1e2cc9386a77308dc9dc539b877e4e6a9d6c3f127594e4e1ad9392a677186499d5415842a4d7a981c80726054e063229380a66f0fbc99b533987de4ce299fc6e3267d4c3e1f7930ea59f0f8c96754138bd24b9297dc21f25f54bfe1db92fea63f0fbc98f52f987ca4be2966c04f25994c362cb930ca5770f0c95d52918aea4a42164c3c305910b3e1e182ce892b166c24a45438b2e150a201c3eb080511861f7846088b70fbc22d445987de116219fc3c1067d0d0e1e08342868b0f041a244cf87e2133a1bfc3bf06fd0de61df837886ef0efc1bb4257846a095a129c23504a5096611a825889af0fc426b44d187e21342128c23504a114562cc85148a27166428945118b32144219ec3c106790d061e0834085fb08e417e429f846e0a7a210c3ed084111761f7845c88bf0fbc22f44d587e21352286c5990a19143e2cc850e87b30ef41ec43d7877a0f5a2d2c5950b49152e2cb854a8a8f165c2a345458b2e15122a4c5970a914fa61f693e8a7cb0d649f253a787e24e9a1d5c21d07554b1e2cc92c6a5af0f0496b4335846a0cd2470c05111c150464ae86f08597094412b86130595503e41a82570c1e10daa06c539041121b643681eaa817010c1fd5409825e25b69bb83fa910325b444053bf82ae4efc0b948a192da2282a03d2b305d94ff69fe86f0a80b1a54362540385260ddaa00c6f127ff0fec9fec8cb12c94fee08393c8a7f3088c1ee53f790ba25929fac06b27ce09529f9c5f908054fc61128178a7df19bc33a85d8a7db065495c53eb80ce01cc21b53e980e6186421053e781be036c01843fb87c60fea9f2c3c10e5a05541a053e38aee16929f0d08f2386069c80d528b83264a2a269c3f109a54f060ab93c0a7bf)) (q (ReplayFast.packedGroup 6 0x31123b2c61d0d52550421b461f8e1a13a430f8765162928c606894ee8ecb1d9462945bb905616ea3b2c221010e05cc0ab8517189518860ab81728c3f020c5bf870d18a6136c37380b1184a31443898b7f042215343ff859f12522554492894d11ce167451a8a3118aa1614332879708f211ec3b187cb0c861d9421c86ab0a96188430f817d10e64cb4461940a984b020c5bf82110a9a1c3462987ff0b3e24a44278925129a239c493896b114202c42ce84e909b61b9cad5871318aa1614ad7865b0f2e11e43b184390a9607b40fb938302ea01dc1a3835301ee03bc3a58c2503ce099c19755af81062dfc10884e909b615343738a33146e1ffc2cf8927125225ac42795af068e05dc03b80ef0192033c0668c4717be1a4c95d92b1052e1c0438a85d904960d3461255afab561ffc3a585170c3a312c9c395ad8fae1f9c36255ab8e321c7c9c38c4aab531ffc9964083843215e4627857d18aa15cc62684e907021b9cad680770ece1fe42a68a33146e56a4acd892512522534427879701062c54a8580a7037e56ac07780c9019e03346238bdf0b360f0c1044083a78a030cabd8082ab5b13a40b9815718961c3428b8c52ab574f140629292ab5328cc51b820b042a4f1458a80c32af6074c041938287af088c1eb55a7832e1e042a355a590261d6aad1c0d301aa00c2ad0c813287d020e041807f00615166a2c83d2ab3f05fc3b4836eab3b0e749c7559b8ff215442cf5599874e0f72acbc2152a315656392814f065d564e2b09486844f0d6c113559190fe21c2ac0d1e51fc609c489f4227844e5602ac7c27521c956362f783faa90f0e1ca43558bab1609f4137913eab17439c13b91e4ab135624ac5910304e246e2ac5c27f04f2435aac4cf8b1f7609cc7b25587aaf200c2ac2d29500620bcc1a0558385ee0deaab3c2112acd56061d083d6a87b1894a1e557f82c21452abec767284955ee0c381d2a4b740fc935925b08e649e2abcc121023a0822abbc4c70b092f462ad855d0a9e2f42abac4bf0a1955cea4b8155060a05d2ab8c55b0aba2f12ab7c3a526c555b60c5839703a555ae0c5837caa8b05040b95505829e5512454c8a9116d0e7e1cf9504a8ab085ca2a54838ede520aab4c21326d2201499888b507a5559e0bf876f0aa60dc4a9d81b4a98f08343fb80b1298d541e4999506a6330834428886726315596058820d2996558e94c80f29147053c39281eb11460cb2124c0df04920b32ab0c137028a00c2435c86b01e5557e25f8510aa931a7caa4555d90361692aadc211299555663b3879caaaf0b6c3585555aa7606ca5ead55517aa158467055558abe156c5d4555391e224a297fc8a725fd55460b08512aa9f229449b54258ff25092aa6d3e70599552e1f883ef0a89552607182ccaa8f062c0eb55458e4a0cb242ac85511e9550e0c88208aa8301dc07a553fa86e03d2432c0f510ca06caa9ed485036954ee43388aaa90f05fc3b49487036954e614a92b0aa6f055c9d854bf872252faa19c0e3286554d605a9533908e2332a98c82d111554be02793f2a9db0efca76552d80920194018552b916606043b381eb09fe14c2a94c8630369514610b9450aa4f065c1bd55258b3e4a64a665523921e2492a90d4592605547e1ab936eaa3b0f440da951b90ce22f2a8cc0cf01e5545ea5783faa98f1994a6a54bfa98e0a4c1ee81ed03e252faa8ac92b0b3d544e40c935ca8af2034a2b5511851252f60bf94bcaa1f061c0c48030aa1b055c289550b8cb60acaa5ec38729794d8e113936290d7213c4355509921e23baa83c94f0d6154160c5938eaa07101424455018fae1f7c3df54ff816e19b4a7ec847129553ee40687770f7d53e63fd8385292153de80d901308c6405aa7ac467239d53ce39787f0a9e310eca77c68d090d53b63bd837b29d71b743f854e9843a539e40c83dca9cb1a3415e54e3a9c611c423591c8a9c7472c23391d4a9c3195414f477f8efe0df2a6fc21902f1537625f854729b71f7c28854d98eea15b43df54d7903e21d497054d5819a1a1c9fa54d3852652340fc938ea9a305fc1c181b4a99f0e243fd83d08d170834a6583870d15533606682d701e5532e2af94c98ff2167aa63c2930faa1f641be81f9291953164948955109e248c99882e1019a1a1ca61d313130609b407a54c185124da2a5fd48d0fc20df2a5ec76906e123f62cc88fca9771feca5cc3d1296f1e74a5ac94d116d52ce09e8133006152c60f29490a95f21fc46654ada6622122a55c56d0b4952a63b7843b0a65529e94a8342a94b131c95c54a381a21222a50c7810a95527e33b85d8a93b030405d80308e47152c2a484bf0b111a2e3b4817f076e157c3fc82110b1a248c49288a710c625341b8836f036606d43ce879b26f6022c31e86cf020e02c433589412552225c439828f05da1c8c3458932a9370884080549985c65142a4bc15506815136342944ca92b0b5c0669490a9270134063549187a25164079545d8d0e0b64a2e548f81ae523614992b0a8bb5174a45d4430d61522633287f70ac206043b3843b0f3a519c29954878f3a5216434897ca90706142995481a52605caa3fc29f055951f60f881ff02e551ee0aa8342a8f3019c12a5425a84a167a98cd319036951de3078254a8eb51641e85473831a1522a38c4bf0a8551be0f2946d8d0a121aa35c1810ab2) (q (ReplayFast.packedGroup 6 0x41c7008d57077e0f0c0418def06ca09143688e171bea0adc5f08b6b09b606ac70d4be38cb60aaa122ce01020e020c6f7836500860f8c6ab822f077e0f041e182ef113a226444f885d110e2f8c09793811c2e06ac7088e1b0a6a136caf6930f18522f847138639048a179c4384083ac1658d4b1c8e111c4e18e423285e701052f8e70088cd120212e425d852117c6382c71385e707f5382e29087b12bda386c2918e1097c7355c1df83c3077a382c71396351bde37d41b282b717c62dac1c48bde9c1725cc2328e112672122c27d8e0aac430a2c70296491bfe37e4185830d1b6e38b4ae7c0430bd6571c46683faab8f041ca7cc85f02593a2608395c69cdf16fc2e78716984f0efc1e083bd12c32dec6158383184d16b61318df4878f084ca7c428b9cde16b47028d8b051638b41848303060e36dc6ff8e011d1225846f795cf1bea355c1df83c3077a0adc1e38bdf17ce2db41c3871317e1573e6db8ea18086066ca04408380860efc1de83fd119a231c42f8945025e19b40d583890105258602183bf077a582cb1a96391c22389c6fa863908ca0f1c1fe88cd118e217c4a2812f0cda06ac041c3871c36020c624428b9cde16b46c58e05051658846db83bf0782545c17e428bab9e385c36685cf2c7237bc4b08e272c620a2c379895d11ee12ec290930f1c2202443228ea08517173cb1c8def05f617546ab83bf078637d415382b71c021e4c70d828b01223844af6963b070a0e245f0857316d558ee1df83c3077a2f7c5f383870ae62db2145cd57056e0f8c11c822f077e0f0c1de828b17be0e1c5b681cd017a03146db8031008604bc02a881f10ad0a2e6ab82b7078e0e141c48dff05160c044458db710ba010c0975631ac6236dc18083051bfe38042e796391bde58ec6fa4ea1a55258e46f78ea11aad25862e796391bde573c70b86cd1aae18f44b0800f2c6236dc1828e010f221bcc4ae92a91d433a8414749618b9e58e46f7863d2b9e385c36696451b6e0c1470087910de6591c4b088ff128a12ecb219358ac8b173cae78e170d9a59144b2964b0de559163669644ac971e4470082ff1bfe59266fa82631aad54c6a988970ac8f0f8c6ab822f10de181c3018e0b08523882b22c8ff119612ec96796438a4211949878e109d430adc6fa45ad9cde16b42f58e048b5b39bcae783bf0782381471686d905fa0c240818e171b6e010c2f085e70b5616b46ab822f1c42362c71396351bde04b442b88f709761484af68e110122207c02c80611aa210b47054e6f9aae39bc2f785ed1d41590600c8027018d58fe1fe963da5b219aaa8bc10327913c5698495b904753b5e1fd942909713a260818f149cdf397c7448d5704b636fc6ab825b008a573c9708e6f02124de2750ced706063a8272fcd5704b6397a96ac6cd25a93a266ab83011d123a8612e8ea09d130c041728e89008a545c4ab563b9aae0f0c1de83c7056e051c5f34e899aae09747445639877e0f0cb0856378cca4fd2b1ac3bf07861934b08562d8a46113295bc0b70ab24adaaf8c08d089538ce1b28e32a9fb02dca7e92b69d5f1b5c9cb4e899d5e0c247444d579aae58b4af856338b9e0a7a78ac109077e0f04ae782fd0db23c52b18c107021237e4ae78e16907320e41fd562f839a031ab16c3c107864e52b15c2b30552193414f5629840207cc0bc4885910a0ff2b13c5c70cf958961d7867cabef0c74b108314abe3355cafb95f0ac4717dc38b85cf0cf958861df83c12c3f045c17e561d85b655044478982ac370b8c16d8be6abe357c4ad5843698830d2462056198bee1ec438b561791921b3c49c86f0ac2b1b5c08c84e3272d507ea0f83faac270efc1e083c304a2008417e85c904a5584604b829eac1f0744155560d811602d2b05c3bf0786582632b80a3053d57de6ab83c1078657dc2de8252abef355c1e083c304a2355c03395f6ac0f191422556058032100ab01c523174557de10081f302e60144afb8402ac03041c72095ffa7ee4c52720c5df1c8157f6083812cabf7104425c95f990562352419c1850ede20caafbc20103e6051c0b955f58b2603440f5482391a2208a720c6cf1c8157ce3688872abe30f041e1861900e60962af7c6350ead57b6325930ea5e317a497092f1256d57ae00f80c6abd301142f795e787fa579646695e390fe4b82af0c5f5282d577e24592b4abbb178caedc0452bb3545c97055d78c02102aae9c535261d56d60488645089939063a186f09bd717ecae94d579aae3904ada8deaabab1b5c38b55d389ca4a12ae8c0410259573e1df83c12b9b048c37182fcab97192c33e529d8bea4a126abc4351aad38ce001800505224a741774d579aae38caae4c895126d355e6f582711aad571e9fb812cab8b04b49fb86f0ab871aa433555c18c02016c20855bf8da2043c25c55bd8fba1fac3ad55bba5c21bc4adcc93910f556de36786f0ab6b09cc71955b38dae4eb2ad8c35f2b5f051c0ba55ab87820f0caabc06704a155063439556aa730edc3b48932a9df201410982e3292153ae45f8936989b08dc11a82c898971b84a754c258ed21e725bfc03127ce54e2419c2db106528d6058820d0369187e11281570b4a1f5c28940838dce020c5bf870d18a6187c6278a350946314251ac57718aa15ac62687670fea31142a686650f2e25ec45989690876125c623461f8c3e) (ReplayFast.packedGroup 6 0x20fc23a84731e3a3b440e784e70b0120feb358f290bd2118472b808b0c7a583441f88472552252c147866b05aa39f2230c5970b36028c32b8460ac1b00f4b358f2902165834b4996891da15a5e27d84271dd95a4e1f49692ad2b1ed42c15693811618f45a988c325520a3c1698e7cad23049c085820303ea05ccb47c4fb08563bb2b46c48108fe500a460c8c911815a2e786968989f6108c77656818b2a165c2bf85811e521f8c3ed96811da25a1477d846d1b5607446f587baad0b165c2cd845b08b2005c2df8402ad035a3c2328efaab5f1224ad4c7c70b3d53961719684a88316642cb96709c8b11c41fe4d7f825a351e9fb86f29a17052c0eb4a8381a25392085ca83040607d408595ae99f71f8c3ed9417039e23842fc87ba9507042c10181f515063b44218817895072a0c77d85992d1e330a541c5970b32342c2cd8ceb0876330a540d6810b3d20c628d8285920a2312085ccfb094e080c2ca859903ea165c2cd9689021633e46948cd108763bec99c845908b65a3c6d585bf002e3b440588431080655145e4410bad12166c10187db0b3207d40858cb9050a05cc2188ed12d1e3bec23284671e5236ac1538e7d07ba0b7464242858b32166c65c859719ee153c78e968919d6049c2cb859b0b3233dc2a787db0fd205042748baf0eae060405895a919f9042eb4482150b3633ec6a387db0b32162c3f48597019e5a2c5418ccf15020a146bf8c37024e330c0a08ba10aa6060478e84e909ce13743ab8ed1086e3c3466a93e90ffe39142cf932d124602a4418810b015a0fdc02c9440986f080c0fa8172850b165c2cc8cfb2d16333cb4480cf042a07d40fe807702da10c42158de31da23bb446088c3119a2324410887f12124be428e87ff050a213449380ef0b3e029c2a6855303aa2e82142ca81068e22044b58287050a0b744b18c770e960d5c3908c36ad175a243ed859903ea165cb4584311da25a3c77d84650876119c7948dab054e39f41ee82dd19355a2e10181f502e65a2c78e854f2d195a2e2ca85972d163b44b478efb08ca119c7948dab039a19e42c2568f8b2e166c99c966b1b5611cc794568b8b2e166cb459417087616fc22c8efaad13166c2ca82030b3207d42cb8b59166a2d045ab854f08763c7477d933908b259ac6d585bf1e5211cc76884312d1133ee2ca859b0956039c67d80871afe165c2cc8ccf040607d42cd81732d163b4421b803927d2391402c807d107a2334b468f1d1a1613a41fd85eb1e595a362cc85970b2a34a42ae8d0b02822f1ab45c5990b2e16546948ccf1a1605042738bc70aba3c7267dc2030b2a16640fa85970b3633ec67c8cd108763bec99c84592cd6021c6d585bf1e5211d4239968b1e3933ee10181f5010e05cc67d88030b32165c2cd968d26723becb48843b2d1e154c661814117415a3e2cd859726723becb48843b014e049c2cc8f1d039a5a3c5d05691814e049c2cc859b1972153c78e81cd175e5a3e0c0932cad1b021c10381f5020133ee10185950b3207d42cb859b1a6233ec6698d2b0876153c77d8f1d09564ce422c966b010e36ac2df8f2908e65a2e7689689a82e05cab43c3b30f7d5a16402868504265126a2483d2ad07200ca0a9681a8721acab3fc80507995126a2488baacfb52d43cd4d939b2636aab3dc11909ad59e63d8857eacef16642cb9672aceb1b5c9d3567382321342b38c3f1267d364e6c782731b2559be0e78582acdb0c7c176566b8b2e166cb34c64b08b154762ca85970f6e15faa58c561016208343fb838905c652c4a8e56678f02065c1be56658b4e0feaa5cc7fb0ece52e2b1fc63b29ef179cb1f54e3a9c653da846cfe9211a119c844566384460d8498e566187324e6ab2fc8110ebd4d4e08386cf025a4d4c177565d8c1e4de2b16c08d08d658b2b2dc8ff113959660068410acaf57e425a56558c8a022c22688e3111a211c14782d30169593e256854d2c9d578eaf18900aca71d0c28c56518eea150ab27c5430a4611ac662564d834e4b0c970564b8dda59263328626ac8f08b44b156458b8e0952b21c65708bd58ee1d982b2ac7309fc8745635811a11b405a563184e24242b10c57f031a1622abfc18d0a9538b6046863b1c594de61988256a61f09e47f94e2d88da112a713d3792825385e23983fc9c231f7c3eb8e0b8e221eea700c7372afd37e614c819306ed362e08782ef1b164b826f7c04106ca041c14888892552226c43a82ef0b564b826dbc535275936b6022958c9b17225c43a4b8b88ca36b25b5c20f2a390bae08782ea928f17bc3c9c04525c10bae36884ba8107020c72f828b8bde576a122c8bf12dd020e1458e051b165924b108e011bfe37e40418db7061e38b42f586cf048a37bcb0596352c723844713863908ca1e449ac86f31272251a122cdff061e38b436785eb1c021f941df87dd06ca0914002810f1c2e1e4c379895d12ca225c46582eb07fa2dac0e6814b0f7a31aa5b5ce0106ca37fc18787e5077e1f740f98b6b09ba386c3de85a5171615746364b6b877e0f0c5b58be08f270efc1de87931c36073426e8b8307123122122c3650d9e0bbc44e8899112e23fc443895d0de61e443c98e271c364e0470895ed0a4214d425d8e16810738046fc8127063609140cd8043020e04bc42b885b112e23240418def06ca0bbc614c5ab07f52dae11f8d56848b)))) (q (q (ReplayFast.packedGroup 6 0x3c27584e311f62f3c045823111be3bcc76185e1007e11c41fe88c3119a23dc72485b31c760c247494e3b89c63bcc1f485990b36043c25c801309f63b7c9f48e3b00b210ac6b84e4991ee0fa4045823106123a4c08786d10972004c43984fb00aa17fc9a78ede91bf19147248ec90a46237a724c64508d6178401f83fd1186233cb168e1904e639c26d5c36527012f3e7278e511ca639542f0803f0a465a2446188f705d60c2472448fb89c613ac5e78dab11f63b247618ecd0a4618ec46fd62d11be20ac17583091d1d23ee0078e991c3e0f8c47d8b529d330f8c5a988c7128a233442388c3119e11cc01f800f0bba378c72bce1504e639b26f1c08d0c76113404692b69b57003c7808f211e223b5423385230bc200fc1fe88c311ee0bac1848e9c979f138c275800f179e382470f8e191c2a178401f8e4519f7148c46188f705d60c246fe4bcf801e0a8c27584e3014e16640fa81fd0b2e076467d8ec91d863b3475a8523035a2f1c3868bce99f700f42f195d891f7178ca5748418b2e166c99c483f904223dc25c84b70b6210ec20548298b661132413c0610c0e103a27ac82b1051042e41388dd1c59003e41f8efb09ea18ec4208ed108ca042c78e8dab1e1a148c47d8cfb1e5a1b3425d800f000a113446c897299f736ac786810b1e3a20fc77d852310823b4427a88fb05d63a6467d83091bc523ee232863b11f620ac46e88c9089a000c4b94cfb90823b446d58f0d107e3bec27a84650086042467d4dab89ea20fc77d88411da211942cc859707e24cfc74c95e71bc6010c0838cfba9f225ca085c20303ea33ec6f18dab1e1a042c0b94dab90823b440218dab119a217c2cc859707e24cfcafe8e9882175a3c0854cfb828e33ea6d5c4f510823b442f3883f1df611941fa4d3fa57a113267dc4f5107e3bec4208ed108ca196c08587e30fb616542cb857f0b02066c67d8dab039a07446f187bb008659d44b98cc51e1a23342588d1b90be04a267dc5970b2a16042bf84f510823b442f3883f1df618ec32d808d007e53fa420c5950b2e34fc420857f0b0233ec72b48419a7e3bb478688411e5a13d432d883f1df61f8c3ed85971e3a1ee4291878f1a3534fe7768f0d10823cb427a865b107e3bec08587e30fb616543f485970eae395c2738f1d0f72148c3c78d3f0a2e34f272bce571ddb13d44208f2d0bca0fac41f8efb0c760f9c08582030b3207d42cb933f10b23a646f182330d9e041c79484d91e3a05cc23492e7084e25744b28eed119e21cc42e8407254a04b2794c5970b3213449d385c12c0921064208f0d1d77137cb3a48418216080c0fa84fb1dda109c470817289eb042c10181f5108213d475d92d31da13aee27a8841107e3bec08582030b3207d42cb8ebb1bc605cc0218f2907e24cfc26d8e991e3a041c23195e49e535a3c7864ebb828e210227ac841028e3cb427a8f1d1d763b442f585990b2e378c79483f1267e4fec74c4f2989ea3c7475d84f310813aee4208f292d22136472bd51d1e1913d610181f509ea3b4442184f51da2042c42c968a89eb1534420883f1df60fcc23181471da23cb42cc85971bc613d402192cf07e24cfc46695c71d3121062cc859710823c34b3b84d1274e59d46f180190206170479684031da217ac9e44841908236ac79485950b2e395c79686cd1d763c74a97857f0b023b443c2819b039a17ac6f180431a8e04c275dce57107e3bec08585232ca9395e794883f1df6042c2cb8ebb1e3a148c27d8eed0846395a75dc5950b2e59e272bccc508c63b42420cf29107e3bec2cb88411cae3c742358ebb2cea3c342918cc49d77580c768803f107e3bec72b8f1d08d616642cb960d1e1a0fc499f84e31d32378c08381a91d7604a2b06ce572c06051c25684eeac07042c10181f52c064b4e26f84eb25a63c32b01ce570bee20fc77d8f1d08d6029c2cc81f503fa165c20188e10032378c0ea84d10352580c7864e578b2a165c3d88e571da213942bf4e579c4a378c01d8e570f62583426d8f0d021257960968ebb90b623241fb4e258f6216542cb84e90afd21067948f2d10823c7475d96911da220fc77d8e250bda00f4af29688ad2317e4a0b568988ce0ff2af2c03d0bda5792b2ac5950b2e34543ed87e90eae145c68c4ebb9e5a16642cb8de30076395c75d965507e24cfc26c8e991da2041ca7c92ceacab3aec78684f32a3b042c10181f525a75a5c0b94ebb814e39f62ca81f503fa165c2c0951d03a5395e41f8efb040607d42338ed1108710c40b94841907e3bec0468f2908d6210472b96551cfa378c0d480b71086216c9694e7dacaa20fc77d846b1e5a023473e8ed10bd639144668847016e06b41518ebaacab00ec01f8de31cfa3b42af3c1472ced39f641f8efb08d6042c42c8f0d0a461f6c2ca87e90b2e1d5c66c85970a2e336a5e7c5950b2e2f3428b8bce90b31384b3b48419e5a20fc77d884110b24b4c6f18e7d007a389273ec46b2bce3c3429196551cf94b4e01d81a902612106322846b011a210446e962d1e1a579c6f1803b25a5579eb3b84e11da2389401f85eb2bcd52bea578792907f20fc78696818b32165c2cd845b08b2009c2e784d6a9f353e4466483f8b2e166c41f93391b5520fe230966b014e389441f82b0a9ff1e14794819b2d0253fab06c5950b2e15fa41fd6911bc659ac79485950b2e) (ReplayFast.packedGroup 6 0x38522dac2eb00ba16d439f874788ce385239fd6911c1116d6175805d2d22382470a82eb001e16d42ef808d0e7d16d602e82eb001e1fb43ed85b50d8a5a447128f051db602342f084670e7f19e42ca85970b0a066c05bc3fd2a6602da2dac2eb00ba03a471585b51c4a3c122dac5b508ce14a22dad6911c4a3b6a294c00f0bc202342ca859b0956039ca9a83fc81d3017417580e90cb6029c7188529056503a6175805d01d2385400785dd0b2a165c31d846d0b6a211c4a5866d26b2570c3c2966f1cb916d6236808d0b2a165c05b819b0b0103a600782eb00ba139c07485dd0b5e16d431d8e6d1d861aa45a987430a572f3c46240e985d60174273800f0bba0c840748ef31cda3b0c1f486a908e658f45a940e98fd21b9c3ed82eb00ba1d5c27387ed0cb61b1400785dd064215341f3808d08da1d1cb44963f0e7e230c46688c70d521a9403b88cf108e25147388e2d089a58d405b93590a56033c074843703661014a1788608e8f177476488fb1cc61b343a195c30d52250456f88728e7f11b404685dd2d1258fc46188cd118e1aa44678847128a39c4716844d2c6a02dc9ac852b019e0834432466787ce21d443e88cb2d123b2476d88fb0d9a21ca2c5c5950b2e21f443c8845128a02dc336819b0f0a160a294c1cf0b2a165c274969486431374b3b40b58c061804059cded27d2383a02fc847016d01761758dd70642210c6e7803f001e178423383fd118e25144668847011a029c2ca85970b3601742c0857f1cfa066c3c28de7016618ec53e866680bb210c6e7803f001e178423383fd11862084202808d188635142ca85990b16165c2cd80b50e861cfc3a38de909b6376c27d8ccf082232e4668852b0a52017402f847f086e24d404381eb042a2cd205acdcf007e003c2f083fd118a20944668847188616542cd86270d4612ac07380b49087080c0fa8842889725044a18821104a104428b86268643003c2cd85991ba64fa46de826d0856353a175c0a703ea07f417583211bbe375c0ea844a988716642cd86030c0236f49f48dd2889711ac6f4800f0fb616543f487570e86336c5d4855319c10c86175844b0642310c66a846b0fb61fa43ab8ccb0b2a336c67081410aa62ea266dc59719b5335622582eb0642310c2358859001e1d0c2ca85971e32148c66c85990b2e145c6674c43801e3c1466a8743188533563ed87e90ead310e42c8ef30b2a16642cb84231dbe13ec6968d330a9e33525dbc78f1999215642a848691f716642cd86030c0238dc9f48ebe8ec309cc731432188960bac00787db0fd21d5c3b08ec31db61d0c6f18e3b1c6e23ec71b82030b321fa42cb8d19159e13b499f8e8f068a05b462183211d4923ee301822f0e86177c1f385231d9259dc47d8bb70d8e38fa71dcedb0e86177c1f385990b2e166c9f48ebf0c0238ec2918ec907e24cfcb3b88fb1d1e2edc36382331c7f21cca084e3b840616643f485971a322b3c276933f11f617240b683412751378e00785990b3635a41368e371a134fa421b47618fd20bac3ed87570896003c6f187431a121d826f1c00f1bc6180c30088de9bc7003c3f487db0eae1d843a48eb11bc610140b684369bc7003c46f8ef1085609b46c34d098bc216c4301860111be00fc9fe8e4491bf16642cd8e4727d23bc23b0c471007e17841f185990b2e1d847828e451186233c46f8de307e24cfcb3b8e9f046621cc66d8bb78b2a166c2218d090aa605045db4de38b2e13b478c85231a3123ee2cc85972cf5237e2cc85970b661b1cb16967b1e311d8601f85e10b2a165c72288c912721d842768d191a3e154437a47618bc216642cb811909ae1b1c378444b85d6003c2cc85971dee3c942ef88df11f63b342258f0907e24cfc74b86cf0e865002225cef705d6112c47d876094fb039c35184aa91f7003c79287db0fd2216478487570e8616642cd88fb09f63b9c9f484271c7e09b46bc48fb8b32165c2cd8d2d19fa10ec66a48df91be0004002803f00663b346bc8859084e3c2477386cd09f657ea225c44b007e00cc76684311af1112e79296771e121b3400785df1dee023453e88fb1b963b3423385990b2e166c6618cc5196e0ff425884430896230a6e5c05127e529f6790846d1e4a003c3ed87e90eae1d0c66548fb845a387a46fc5990b36180c3008e3f27d23b9a175c00f05d6237c4708dcb11f629f4766444b919e0f9c6f1844a94fb119c01f800f0bc259d4784808d07ce16642cb859b1986331465b8a7d07fa12bc25884431186378e40f887300aa102471d4dc7820212aa47dcdcb0fc6378c2f0964f08d659d405388fb1b8e3c426f1d6750fc6593c7644dcb814e3bdc76184711b963c046e3c59503ea07f42cb8cc5198e15442a98ccd1b8e2e7a6e5cef71d8611c43f187db0b2a165c32d8cc5198e15442a98ccd2d0e2e7a6e3c7b303b1237e6eb8ddf2cea376c3f1964e85d7003c46f8ddf05d6375a6e1c2731b850bae046846b1c9223dc6dd85e3007a378c43e8845119602dc1fe81ad1b9e372c26f83071bb60bac6e34e4990ea36ec6f1c5e325c90bae29182ea979f209431348fb88ea00fc1fe88c3119a231c4678847128a378a46fc00f09d6138c47d8bcf011608c446f8f091dee3b341f486450bc200fc23383fd1186233447b83091d2e043c36884b9002621cc27d80551c7717fc9a78ee691bf)) (q (ReplayFast.packedGroup 6 0x503ea848e5aa8171d9c0c0879b280f52140d94f8584e6096c7c254019ee209cc7ef50c984fe099413890c8a7fb15d4a3953f3804e008407253d982c20d129d3c27120ed4e4e1d194e8a70b0d6ca075357a7b2167a9a4c3b90e4a553caca533f83da151a782c18f1e0a0dea99ed11f260f09c47e4530583ee0d1297ec5490a8606449cb4915900e4c1c48a52e58ada152238ac8a1065d17f61ff87150bf9485608f8208a04b4854815902508ca409a96dc78712653f8e7f18fd508da3d1a4b9c46512e54b4e0cb818f09a94af60b08342a5334a6407752b7a4f64184233926ca54b083c94dc38912f14a4648788b683bf0604a9e95588373243472a41b7836e077c0dc4e0b8fc21f64705527da7d24cf4163527180020ff2131c27d04c64322899c06f04ad3d7e13d82631ebd418e2359132a073448480284672265334e672851719a501ce0398254a0633d7c1338f729df7036c77d502d8fb21f9c3af4f2d8856144a794c33504113c9624d86a09e434fac12b4f1d88ca0fe278cc46d090d3c4645095949e1b1d148a04f09806a3da2782c11b04113bee04b82c69d93123495a8ec89def07fc0804ef38fb21f9c3ab4ef1832e152a776c0d7058d3b9e49489550d553b8e818846520593b6e76d911908da3fe276dc47308ca3ff276bc46720713b460f681f902013b36938927d08ce418a764c6a1270a117275fc21b03a53ad6246931e9d631b3c9df42ef8d9e041c1774ead84360402755c1070b153a9e2e085bd06624de401082fc9d4b061c09247c3846a1f0a6c5c6d11b15389e01e8e2696ff31345bf48a38b22228a74fc2db29a93a7610994909d33179c96d4dbd842636f274bc03f2d113a5601e964c9d271544abe4e918d0e5872747c3532ae53a2e402945c9d0f084ca4a4e7dab564d226e7c6091b9d36ee10a8dba9ce31784a054e69877657d272ec2e32ad1396e06894f09cab0614a544e5384265332728c2152931393e1dd93049c6f17bc71b4e49870e567a723c20f299d39161129328930f0f8c4c34971846225c271fc34d0e424c0248ac807122938f627195b29c77203c9c94e398b2e4a4271bc04507f9293671b8e39149a0e0c4f64e39870a0e244e54e37946629dc1c389cc9c6b5624137827d1ee538ae2f583fa9c4b14d422f4df78e6e55426f6c6090c161fc26f4c21d2b31379e14996669bc7025c04992b09bbf167caa984889bb7009c00c80ff038e031a6ebc2192a89374e0fb81ef03a9373e32385f10bb101b603682089b8f56246e1c27b0502563a242c0cf090936f616b83cb2666260a6aecd5704be096c6ae46978d2e17626ddc2db019a558ca0a4d95900e4bf26c7c0cf0d0a12226b6c2292ab9356636c87168a7b028429e845e9aab20243ab4d4f8b2e550a6a2c8152cc53466386875c99f71a14b414cdb86be05d266ac21103652d4e10a959a95bf08440da45bb841e53422c5c6cf05d914a6294843111c230da294cb530c3a2b7c225858b000e1d842f080b30a5236546d28d8f0da2043c27d80451dad14a65a9861d15be112c2c580b30a521d842f083e5080a02d421b88410b7608b402283fb118605b413b8eab1d523a2c756863b2be516ee1f28dfd1c3238ac70a823309f61b44087863b0b75310e47b84b8979f13ecadf4b538c3a2b7c184844a95bf1d8456f944116a6042470c827706063aaa5a9c5e127912b7e3b085e12792040c56f8109020e3a5256fc5990b2e29f636b84d68ec31d84704496380020fea2ddc5bb097123ee08386cf280e3902462c22d12c64d5c4b8484785265672059c8470b32166c0594847918a211a46fc5fb250923162158e69085609cc7074865808e025c979484590ba180e084812c884f383c1398e68816b1804301886511be109c47d88c50169109e30086030c3a2114213844b016a05b4423c279108d109e3008603108a17fc093820303ea05cc1a98427275238e2462c7430b4e16c446248658c02180c2d385990b2e29f4432858b2cea137c36b8c4311f6545c26b4a7d94fa211430086030b6217fc1878303016a310c0208109025a215c44b8279108e109c71c8e912cda4ea253ec8fb2bba02d24a1c7050b0921163018601108a09dc05a48c5808a5002432c5990b3638f49f48ee2908f16642cd8d6d27d23562422c5990b363a9c9f48e348e8f21d44ab40b58b32166c05a45298896001c00785970b1614a470c8d8f2bda23847128e151c12387c2f0846319f60fd239fc27304f23582333c8212cb116d627d8d2c8b17138cb3b45298896003c1398277061e396a230c3f1267e0c6a225cdbb1b86003a175c4fb1a2103a610a929a80bb136cb3a40098cba189a003c0072cd6001c23080a70559001e007800704e60bac02e8007001200f400785e3045a39b4741941308da18ec04683210b16139c27486668013029c103859503ea166c07480091b8d03a607485950b2e19e42bf40e9801e13a4b48803d0ec209cc74383211ce2178c3a186cd2801001e175805d01d200fc39f8006801316542cd80870955001e00787ed0fb61b141908e2b1c32112c2ee803f0012000c00385991d86398c47d863b08da1aa4ae18941119e21cc22686cd095e3b6c2748d0e8897177401980010b2a166470a8df71aaa18ec23686a9084e570c707860109f6112c69840e981d238ac175805d2d2216d470487470a52) (q (ReplayFast.packedGroup 6 0x88477b8172a8b7510ca2d4eb18e863ac2a21d4432db5581e0489606ad5b4424233910aac9f3fcc83381a921c5561e801825f20195206030941a9e6b3cd41308f46a063400c1368ff09f0b43247c290309ef317ac8a04ef185aa0b7c4fb4161894e05820eec2751ef105860b094812d32077438386090e261bfc6368ef09e0b04249e44ef1875e0aac32882370fb21f843df80c1018602ec82a96e30bb20a7caec861101f603fc2528f052b0e16049cb8ef082c31f641d787e129021efcb4c81dd0e0e182406087130806030c0b05481ad320774383860901821c4c2018647054a520477696bca9031c1c30486ff046a184c63696ac83bb0ebcb4c87e10fb21eec32382a52c9e3bb4a4081dd1e4952063f087d9075e1eec1528eed2a8a191c3de80bb01821824b5e9691063608e41109480ad7b10dc24d96bcac9f1f843ec83af0f761ef406180bb01821fbc3f682350c265c0c1f5952f2d5a5b3c25285712c9e008406a806f033203fc10457038fb21f9ca6787e10fb20ebc3de80c32d3218240b05569863a0cc418d52f5806e01f497a92e0a92b17b48f441618c26129463693eb092203ec07f82572dfa0584ab494950b015c062f385e1227d5bfe2f185e90bde49b2b7ec61304a94e369c685ed0bde4742b4cc67b2d315bee36686cf1f515be636786f2adef00349e456f3a8423e64b798f60a8435bdca1090b8adef09e412f915aadeb3e6413b8f60ade709e41308f78ade30c3c0b956ef99560b545f54a0f941e29c416a89fa941f0b7c1688a0e9c171f843ec87bb1c161bfc9e9540d87065032b76c7071aa9561e94b9586add718ec8c756e98fb21f9caa7521584724852b73c043277d5a8637196a09eaf01047ab56e58bce4d1ab71c7e10fb21eec70586ff0d2d551624d9544adc3154c662540d82fe2daa0b0c7ef0fda4b1c0b0940cadbf1fbc3f6957909a155ce3f087e72ae55b7640283d286571c8419556db900a1ac2a1cd4390d5d31b61f683eb086d2e16636838507122e12636cc6d07062f5ab6cc29303165b5e1cd837ca8cf1554a3356d5875e0a4c17c93d4ada71d9c0c085590a61501ea03879cada30a4c1ca82aaad9b1a74b6686ff2d595b3e1d787e10fce00c4b5686ff05f60c6c08c86e4ad9b0ebc3f087d90f765a6437f905498e3557c2c24b8998e20e141c48b8898e32f6c1c18c70abcb5794b5844c5898a162298bc3b3262d48ce2609232ad972bb459754478fb216942b69446ad9315bc9d956c783ee07fc0529292a88f193c2468458a4d715c43dc525fa97a22ac495955aa4b70854a23503fa07e496c935847508e2497aa33c7fb070a3954a338c24a88f02c42ae9446ad8b08dc15456c3ac120ab2a88c8a72a212bb65768aef070e2c52b60c66518495afe0f785a4ad7b184435056bb8dfe0c6ab27c7e10fb21bfc3de87e72a4e0be4b2786e4ad731554a0854738ade51cab3cc8012cf1301606780cd18095ade02380c6ab3356646404aed870a0e24576561bac36325416b8c0ead6b158459b56b396462d4416c8b02ad63191c33e56af872a0df2ae3d5c7018d5ab632396ab8cf61762b54c94d0f2d485690a8030a5334a642cf56a78fc257d433c969927a55a969498178ad4710546fb56a182461352b4fc56d0f715a76b4782aaad370eb409f831cad330ebc7055697803a00ac063569593760b644ce5693856e23129d0cbe50cca2fc2943d693250e32c416b8c1ea50f4a1c9d0569396ca4a1c596568f812e031ab45c01b0052031ab44c41900e957ae00a95eaad0f0eb409c81d2acf70ebc15956798fea32bab3bc289055159d62fb867ca42b1fbc3f6811b242959be1cd82aeacdb0eb4159560d853202929edc7ef0fda58349ed809f2c19598e40083ce9e0b1fbc3f087ed05563c14b064c4f972a313c1c38caeacb3154c63c5655870a2e02b27c7b10b02137418d564d8e261ef2857c467215d58fe3328e92ac7b1ffc4008caaac6b154c653562d81aa01d2b0ec66518fd5836328829eac0b086c06181009def07bc77b55e58b7a5792b01c4db09a957ee6598b97070e3142afac3af0dfe4f0aacfc6d92b3d57ce11b82ac892312443088436abcf0abc1bd829eabcb16fc35055dd8ac2156466c55878fde1fb43f380750a2a0fc4ac344c98fc21f9c2ea86e5099200c2aa2c5cb2a895766327845cab8f1fbc3f695c3812a024c1045555a526555401855b387e20fac276559fa9aa13caaccc55918f1563e1d2936caafb157499655738dfe1b92ab4c7e702c255a470083ed20aa08d411c8344aad31a6434e87e707e2535482a8235068955763ec87e72bdd0f7e1ad83deaaab04d40b854af86a652ba986c5712619132e2658e38aa4f0be4a93555386820cfc0ae8254aaa304fc0bb554f8e0e1d6aaa2c5d10d41550e2b585a4aa6b0bc41bd5533846a08e419f551daa721da41c389750f3518263048636aa2f39241c3817f2aa91a5e34d8696a9e31b9c279524185f20dea919d4f10bb13b5e9208ed7246553fe0c59660a9f3051c0bb54f187e20fb428654d584720fc437185d8a9a30d4ca4b54cf86be1d6aa66c15506b24bdaa57c2f5292d41fe83f825b20ed52a611b82351dd941c6836907108ca41e2260c4c1270d5266260850ca92b13049634e359c6a09ecac4549181ca0822a42c21115dd51760ab8dd6a85f554c72d54119caa) (ReplayFast.packedGroup 6 0x170c31b57f98b9a171431b57f78ba6171433e57f58ba2170c33e574b846e5d2a95ecdf700e64af2bf9c3c3102e1a543f857f18e5a0d02bf7d50f03a55fb69e986c4afd708fc6154e5f870e3112702ce5f1c095fa6b5587baa99f1c1ca6757e3869208fc8a741ad8c7a19b20d5c1ad1fd206ac8084e1f973e33342af8cc69af335e470f5481845e520273bc5950b3603f42554d79afc639dc21a8d789cef09c473b57e789f65702bf2c19b025d5f8e00782731ced5f8608486cd09755f7e022804320d15f762fc95caafb7013c06357d983220492bebc8190d895f560c6821f0ade075abe9c0cd10d51c26395850c8df31c2437c85d8afa302c465d57cf8ada4ae2bddc1952f755e76023979caf9b027422e57cb82ae598e10c8172aa7b54f43cd54b58f3652d4b3157c9a96a0f42be2c1970efa134cbe257c7832e5f163c0837a86c30d841ec57c38e564ec2122c2450e955f062e285d70e2d5efe2f98716af630fbc2fb97b0af7b014420157bb832200c2ba9c35f02ed533e40494cea93312fca4c95750a1e1f7c39981f7252e176422b854aa96f52dc1e754a1aea617623bec19729411de63bc877d0bb15ee6afc840caf4317acbd057b78142117abdac6651da55e9e0278099018d5e562c9858f2f4d594eaeb97952ca55e5ebcb979eaf6709e470e57b18c9617624afc03f2f1e23641fe49058de224144af57af84f2381abd6c5930b1e0244322844eaf57164c2c785910b1a34a420a8d00af533a341808ea2a70f5e4c9c38562aec32044bb056538b221634b2957a5af4a0feabd3c8d310422374461844900060ff2bd2c2850a315e3e2c9858f2f1d2296452832eaf4713749d645638b1e16342b157a187f650a4bcfc58f0b221b3425a579d813200c22b1c78f0ac55e6e410840caf3316442c6851b2f125e5e47b8902af2b242446a57938b26163c31d8446abaf164c2c895d6af23242428d578f811a1122bc6c04307ee50a4bc4578b83521592bc4c58f0b22042425b578788924e1e4678918a5ef0464018472f8e564e1a0c1c05b0819023e954808f0522060c40f42ed8da20bb2268c53909aa1344397950c80ff01fc97b57858c761132bc1c55f07123942bc0c81327655dfe3c885e50cd1522e068948a922b085c48a577d87821cb43f8549f8ce2527ab21c0a32c855dee3db85a4aef31ccc289553b82fe52f4a9d8a34ab7717b4add4f299e524aea06fc0df04ad5dde95a977308b95dd68f091d508da406a36dc6df0db61fc228ac72f0fe21b7c28a577381b64ac2bb8c60f04ad5dbe36a86d30fe15db609c814927cd50c60689430aed71a3411f8982aed3089440692d7258e16942b696a08e531ca439385d8ad5719ccb55541d902a0d74a0e57678d0a1ac2a2cc21328b15d960aa82250e5a4f941ac817506125692bb1c35928f55d863958756aebf18d4b2f5459a8b203d2baec2e32db95d5e3169756aeb719e4a02575988a61252babc6332641393e40487b8911f18943fe80cd2626223c727575588563912ba9c02908bd5ace3958512ac37586cb595727ae4e5ca6b94827704d642e2098c6850261185630a87f0aea34e0c0ea574f90261692ba6cc4d00624f9c03382cca2d3096c1379168ae9708d416757498426516a53ec4f714fa13baba3c21307a15d1609f81daa9171a34518948b057d57262c983bb0d1a572415f5475a8b203ca076c21328ea03b2b93d1b92e4e435a75fc1f103f2030c75f96870292568aba1c65308b15d067cb84691f255cfe3f087d50d895cf6315863126415ceeb0882aa855f029c15757398faa1f7c3ab57378e0e5cd61d787c08c5f18bc3149320ae672a0c518948b91e6224a294c529001d04c6402948b079904ae098800502555cc62f885c70c924d3431b4a8190060844540572f88761a143fb86650aaa1d9c3558959116623cc299945383ca121a0d6c1a9035a421a627d4532039311e5c78c47070e32325ecc38517b12e165c28c4eae5b473480e846723ad5c1e01a83fa9d2f178474b52d58bca4b52a63c2db298d5c0614c9706adcb17bcb8056798cb65b92b1ec7ff2cf157d63fe963ca5cb1dd497247718ee257d2a93c7812a4d52663979498a503089494054a38d1a528ab95c0391c5552be39894aea7fb1dd49fe44c18e5e130295ec737257901ce30c80729d6b193c75a552b8b1e54aa42ac59310a912466368490987730ecb958c7e98770d241a78c3aae570d346155729a2b60974872572784c2453ab92d0d72e470a2c8d857218e8a1d248f3571f84c24572b8ec53903315c6e6f582b2ae330a1cb8bc8811171317e63e8c5f07062e9ab8ac64f08b15b56b6a9054ae27059c10440d5810e0352b88c2d117f95c3eadc86f4adfb019cb7e570d83ee151ab85c5570aba3452b84c0a10a820662b83c1932d5d45d68ba911d04c249a29ffc5eb00864ffc37a5009a03a09848045705ade64712b81c2d105be303ab79d0d904c24542b77c3af2785035625380d4aaab035c080554587063172a1dc61304a54f6e14996aea7af5bbc16882df18353e16401943b0d6105867c296f281ab4f6c1d7816104423bdcb62810127ae034c06a80d702865514aaa5443a8865b72b71c35f28313b9e4018ee70b3d4f6e1d7816105524f6c18096bca7b7058477b8ed12cc2088408080d727b55b6e7cd827921cd5b3e0838e26ad7b))))) (q (q (q (ReplayFast.packedGroup 6 0x5b9616e8caaabf741542ec864d256131be1d681da97b320243af4b87abf62f645c3838918dd2f661c18bd8abb35524aec96e496730b7c16e8b38acaf595c58f56e5a56a0b22890c09b013a1962381d6ff2dca44842ee911e8def1bdc38185d8b0770e841595839826a05d2c1bd83705c20b7c596583796ca0b74658583583e205d2c17d82f16a160c6aa492b4b05f0b7464a40db8786036c0508208a313462413382732195462689f825b23115f9e29a8584a2f71d0c8bd552386b6548ab81d70317ce0b5464a57b9af720b4c1688b22af732f9c16e8b02af2316242c297438a6a13caabbd5770b114306ba190c104ce447aba1c27304b645da8c0d74304e6096c8c05743a262099c8624fa38b9e3e8aae2c267200556be4c095c52b5d595e1708c7cac970b741688afeac9331ecb22c51718ed57460f882ccab8b0b4c1688b2aab5f2c2c16e8becaa470e841eb53d985e64b5a905c13f25b9440e8b490bd04ce440a8b4c27322d1441e8818743220d48261d083d8a40f0acc902c0970555480e33c82aaa4030414ae851ff8f62572a8fec7b12ce9035e06b82cca3f70604a9151f985c25a0a8f8c2110aa6167a879c55d1f09427606795aea0bf202ca0250438f2e4d943564fab82aa44ca4b6c96d02553ea639b93d89f4f14d4b504fa3852e417a008c01108e63e8c8fa90eb04e64692259c05b07d2208440f84b32b813e96b2b95c09f47004423991a5002211cc21a8fa304e243aa7d0d2b505593d4e26d982e9b6f117c49896449277194c29d845e9263590ca19845a904b5e4446a4747813a123c22d465f89f647c22dcc53b2e8512e612b939500d64ac2008c46d085e10c400892012fce3e9a008c431085e16e4008909d1ea609e48344111822221b2008c431085e197c236847511c20144008920b1f5648242f280092406138408c84030b8260c2008c8e1085e197ca0b84e70bb616fc2e08db7002243cc87a91fb241a00f402d84fb0d9a1d1c41088f7081a12d423e852108b10046218865f1f42002487c82791f5d002627d860107ca1d0c36684b90022003420888d51042234449c893b12620024376465f904a10c42118fa504f243b22dcc5b90cbe2096217842323f9197e23a865f0b72209401d85dd0846571482149018d9a56ea412c82509b260d2412c42323f116e632f85b909b224048ff882508623e867d08fa8904b042425cc6cd0c02179427d8743097223e447b882512ba592a8ffd0f3025210bc8fdc4311f5943ce21792049203197c2dc84d909ca481c09484311f5d16e632f84751202482c26f97b90b72480a480c4752f7211d402d90f30bca5922094c10907d200ec09445b982120fa401d8423208604a602d84fb120216e42d8841111ae217c41e8013025202a403e5043a3f613948ff4901821200ec02d84fb0972410c48057b988623eaab24d64725ea21f4058885d025521de02d84fb10ed57163a195c490ef5ee425b465f88da11d443b80190206009c20185bf0cbe389c8798e2521dd21de43b865f8cbe10bc2119649240a43d40848e26ac9300ec13c90ed21e2016c27d95c10212235c821c85f107a04a4058807c90ef410c43b865f08da5922821c65f08ea410ac1ac42323f560ce43a80ab103d60c6bf3982d04f243cabf3c27921dd5926c1690ef085e09e49005043a1e610bc13c92089f4309e487848778b82100c00b85cf0d8e197c236847510ee10bc2119209240247f4712845d08be016c902847d0a42042427d97b9097521de32f85c10806005c2e786c708da11d413c90f321de117c211852121da21dc71290f090ef042425d95f92fcd197e236847508623d8c7d58fa7085e108c7d68fa50c0259242fd9821002e0064c178fa9021213ec32f86c70b9e12e422e88f908fa2344205465f88ea3eac2f4846d1f4e60bc7d481091d2a3e843da87170e76504c43b882510fa242c43a860107ca17a4116846d1f4e11d47d586270cbe21cc363982d20863ea2b24cf630bd23ebca09874310f621dc49c88252c921bd2c17c6d7305b14d426a57638e5a5d8ac15c2f127c93a7e10680b11d3d54462b09487102a196c4309511055520560bf83870369077e2ac81de86c320541b055238422154c9af95230a6160a616f82e1165d609e0eb8deb03a5162e2f886bf0cf9091e29a8e3c845f225c11786cf020e21cc40f82470b1553ce2cc94f2b04b312c17e56378fee58dab6ac5c10cf95a66171945a83c35a64b6a418588761dbc0c28e553022244c0f088f1090d608e05382b2ab8b1b3408495c4832306442638544b0431394c0fc5fb0805468623383f6a317462c8d08365235d60761ca8de6a5ef012497b40f181e2078407b581b875e5ac26a8cd571aa209946fa581983e608040b946618dd619843cb58178ff606042ac8b6ab02b033ca7758138a9e10ecc08553f819e54fc6c758118b3e548c299493d88ca24f21ecc81907b149063bd9240ad831fdcb605439a8725052a8ac8032a29603e16e834f26056036170823f019a1a1c4c194ad01e9453e12e825f1f1507760ee914eb0171c1c3ae58098e5a1d7ac03ca5714a600c2c02c625050d0bb608782ecadfb1f9cb7e8342afc70b44bf15711ae222f9416a8c7cae230b7cb8857c1af820c52c01d6a11c7a0c52c00d7f72be53de62f08f78afff17c433e97fd8b8e16fc31b57fb8b96) (ReplayFast.packedGroup 6 0x6174a4784a114e1617653482110ff2295c2b080af13f60fbc1f88a5b0b3e248c49288ed10c6253472d8a3114ca1df451b881508da3092b6cc18514d208443fc8a570ac2066c3c2802b07d600741f783f11342031c81f859f0b0a24943be886308ee28daa47ca57015e27eca63849b1341061652b8185094629c20c2c0af13f6531c25289a0815f02bcc2e8185044e273c53c96d914e2523cc348a370ed2295c332910330cd61a6a478185015e61741138a792db229c4c2d8a5b139e00bc012802b003a0fbc1f8877d30d22992a47d6d9015e61740c2822714f2273c2e18387146e523cb5896d0b0d35224c034185815e089c05784a5030941362b6904c830b00bc012802b003a601c534985b14b661744e7855d015e61a451b84a714e21a14401818514ca1a26344904cb0d30354a475867894a29a2c2ec0af0436030c0439554adb3129c057566f87d60fbc81f8a56a8571ff4a155651909e24a42cf542b819e1a14170862528550cde19b8256815f548c05755a9814e2052ac3c19b0b0940c681882792b0d542628b89bea83f507c56c880315c5507e3fe87ff15ad41663ea8542a0a70d749b7504d87de0fc4b28498b81620fb41f783f10aba496c8299059209a1ffc3fc843b09f62ba45698ac7157a1cacaba48e58ed20e1c88147d387520aca296d46d2a1225a2057c0af14d2128c3e9447781622052057c0af14ca5b6423b87f911c911de4d096d90a9a085429680af14ca167c492886308ee239653c86898ae2297223bc3f107de1df451b854d102a11da296c9a114ae5b640578a65016211de4e781b98ae62972057d6d90a9a268410a985b14b6295c3e980cf13160f8421d81b90cb6239423c8477015e19e453c87f92b361d9c491892511da24344a68485090e14b43cb86050d121b342f5941e91cb239447488ed125256a424341b9b0b6296c52b96d90a9a268410a87d3019e06e4c2e859f2cde248ac2ec7f30ffe501431a8a74acdf616c52d843b11da24342438e550f9628dc4b482932cde273a0dcd6d91342085452b87d3078600ac00e80c7039a071c0df81b9280a10d40b98177040607fc79456d993420854c2d8a5b14ae1f4c015801d07de617406394ad14ca153c21d91d530ce06e4a02863514ea298628b959714c106e62a7985b14b61fcc3ea859f2db2248c0dc8a36b0cf1afcc33585db0b6296c1f583ef207e1afca71985d14ca153c21d9867a4ee09cc897585d87de0fc43be94ad2a96150c51b89cf03f21dd4a1a8a790512497ab64d4ad14c950de14982a896a715bca5647d394e22d4c53c87f70fa62684170985b14b61a141f583ed07de0fc4a1b843714ae1874bfd86652e5e1acc409978114ca2544b64854d0efa25344e78a37184b0e1c6125437b0b612aa5a9c7d314e22684170985b14b60fac1f68b5314d210dc30e97fb19f61534ad98a5c96a720349408a5c8fa729c44d082e130b6296c34280cf00ee1f4c53c8b5314ca61745349457139e295c106843b01ea50dca36585d85c2085440180f5109e21444948959282a1acc2a6862514ba29d4ad9c7052b652d4e1f783f127fa1dd44e785430a9a15b452b8a69143702c407447d394e20b84c2d8a5b0d0a164c1f683ef07e21fdc5a98a650efa28dc1db876930ba286c3e98a750e321c7ca868a60b0bb1fdcc2e58658cca601a5a9ca7105c2616c52d87f70d0a1d9c5a98a1b30bb255452b86650d612d4e538802f004a00ac00e8a750c4a5cbcc034a1b8fee01dcc2d8a5b0d0a164c1f8985d0e5e2d4c530835914360ee439287d2b0b71a7cc2d4b538fee0fc43978a610b2201dc1f7868516a629a42ca843514ae40b49c5875f0cca5df438c97671436253c4aa83b92a721f4cc31ca370ece1df45324b53819e085407a884f125250545a9955b0a9a2994a5689ceb0bb0fbc1f887d50fb2204c404985b14d229e452d8215019e03d44278929282a2d4c2a6854314c9616e1f683ef01c612524cac2dd05a22652ba2c16d0eb9565e1f683f129d3055c28754ad831a552a349c9d90d265d1274ec3eb07de40fc53f4693b0c20634557818b147a07e40be8e9d156252b452e8693018626b2349c807042e1dbc3498a9d302629fa349c3ed07de125434f869314062ae44198a7ea95b53a4c2d4a83ab2e52b4541585b957261840fc80c3135a3a74558818b147a063455783ed07de29fc255883330b53a760619861014e062c51e81f903da26b49b68a5d2e9e2aec4008e9d070a515c55e4e9db0ba0b7474e585d87da0fbc06680cf30b94a260719288b0c3086409f81d6afe30bc4bf8585f88ce29fac2eca9d30b74a2450146298b7a172431497ecb0b3061c09c81d6aec318d4bb0585786b2513a81cc6651f090d461d0835107b13b6e76d9038b0ab2ccc16e8c74b0a72cdc16e8c7ab0a352f445492a499b7055c66d523f88ce48fac27c7ad0f4a1fc2638cc710b1161362fb95fab097444413390beac97592c5f282d3163d612640c9384b08f205ca1f560d83a6062cb15419383265832c22c38518492ef62a7855d177945a639185849dfb11cc2338efca207157c108942484c745a41319102ab8b43048c08467201b403412d95c4a01b40341398ff0b087191c32487f0b08302540635491ab865242c1fc6d706355746ae883dcac4f16f4b13583d96ce0b74659531d8fae4c72b7fc2df1645)) (q (ReplayFast.packedGroup 6 0x16dc20484810dda207c78981108367069c1f583f121560a2c839410d842215341f683f1121e02344a1803f08ce0fdc46188c9119e23dc49c844d2f0a16a42d9863f0c860434a1286ed24922a5c3828a9a821b08442c8854d09f613f425d8eb7021204340d990a110c213a4499923b0ff21bb24a1c3eb07da0fc44a14e9f87d60fb41f783f115961df42b88a47151a2b741c3890f145a119c4a1d22f09f648aa1edd597005e3fd41ed8ad915822a8c1b08185128628b48178e9f15ad40be25089b901622a3274fca2d121e616c5058e8b08da2a324a1d85b14160e241c18add148e1c144048777151a4f0c3dd8ad70cb6201424d8e9f137123be34382d91f09228e16b945087b700bcacb852103023fd41ed88a307d60fc44a188ef2105250e4038211030215349ab85210336049c4a193c6945b0fb41f8902f09f640ca451c80704221534553849b30b626fc5098a97016254921edc21103361534057818521360d845098aa70936088c1dd9099019a228c1ed858491470d1c1ab88a31459426e0578a05153e126c4d88499150a2b0c0588dbaa1330d844df50979586544c4d8508387122ba4386814706be0c727fac5210336565c017854d0b0a215456c8ac1151a3fd4834c36103093fd621d890f0302083c1c18a4709fe50dc505490f87da0fbc1f8923709f648f242ac3eb07e221544778a9690ab08440c0890f030a21541b084ff1589243e21d82110302201c2cf8923121a243c4768482921f0fac1f88ac511df1c145384855815e06141b08a12890714cc29787cb09f6120a27fc43b0776396c34680d111de215448784ff0a5d3c7621d93aa9c030fbc1f893df14ea29e651f877d157d29d61078181036524063b387fb0f3522a645f92a48c070fb41f8909b09f64262017c02f028e180a32fc03d1201180e1f683f1060a565c55686030cbe13ec14590f08cbf0a2c876460387d60fb41f8865f23e500be3018381278e00bc18c8347075a0ebc1ca83a113b22af451e8185041e25e42c1c8a91c9100be9e383af05fe0e042ea802f07de0fc453a854d07da0fbc1f88e0102aa2ab40ba81ed044208941118219135a2ac40c285831ca2145c2a58ab9157618d49c54a7585fa1df41cb85868c070c44186830707d6180c87591eb04de4692301ca752fbe180c84b906904de420a301c3ef05163fd4877860326ee468253ac3f121e247b413791a694e3051c2794a6983160dda532c347069e48240c24a6183a24bca25ec5910b1e12f252ec22d007a0234a6b4a5b845a17a431d959125c1295e1f883eb146f051c2774a0f9a8a06124ffc02b003a58ba4fdc5e71e39273e05789fe937b1a1c34289a193fe616c53d49698d0e1a14553985b142519ae97683fa87f3179c33592d907f124d63ef87d50eb520ce404954e8d131f7c3dd439f84c65c9a0c2c833005e0094015801d0936601c1cf8a65030a1a2453c439f926a296c5348833030a29e405789fb0a9e10ec72d941111de23b451b890f124625a44e7839f05125ccc2538a0e92d325a43e291f0926b1294419c18514f220cc534893500560074a2b80c6926b26840c28a79106629a452e89350af629d249ac0af126a26f41f583ef14ad29760c28a79106629a48268a65015e24d44de83ef07e2297480b85232031295ea718a5694bb20cc5348a5d015e24d44de901a94bb061453c857714b920ce49a8a71134202bc4fd8a610a9a36ec4d0818514f20fc44198a651c7229d2419c9a124f2148405789fb126a29c44d0854d282a248c9989369051216740c28a7914ae1604419839f146d49e60c28a790afa29d652b80b1139d29860c28a7907d60fc45308a5d09da1c1453a4935805e0094015801d300e5b644d084a314d2085493c854d126a061453c880b015e27ec33c942f14ca396ca0888ed146e248c3bb839d0b3e1eec3ff870714e950be0c28a790cf202bc01585d107de0fc43be947ea4f324d40c28a790cf259ba49ac18514f200ac00e80c7076619e452e857d03731c4c3e04185830a273ca4781b9126a49e4a178a5b09426172a17c935005e0094015801d29e2299405789fb285e295a93cca652d9249e453487f9015e27ec0178025005600744d082150b3e248c476986314b6396cc03586389325b2493c8a690ff2268410a859f015e27eca628a70a91f24d4a4796c9a4f229a40c289cf0a9a1544b64585d805e0094015801d29e36194538542fa85e53c2a47c65b24f229a43fc8185139e02bc4fd94ad2cde2994053985d134208546dd859f14e2248c476986314ad24d652b948f14e206144e780af13f624d4a568a6529e2248c47698639cb65b6624c8a5a926b1e1493c98630a4215fc52b948f14e206144e794f1029624d2a78d27914d2156c3fc96d90b3d24d693c8a690ab61fe449a83eb07e224944a694f10f2d618e0c289cf03722992b6cc215094e2682a47c7850d465fd4a4781852cda273aa47d27914d25b642a6948f30bb061406189ceadb31a8c93c8a69030a273c3c294ad14ca1544a4797f5018659baa47c0af13f61a1c35189a1137a4afe10a8f84a4f306144e792790af2297293cca57030a273c3c2984714e25fd43328185139e2d4c532855507de49e421d849714b524d61f783f10ed2618a282c93509fa141495f8530830b1e140c297f509461e140c297f5093261720c2c1852db2) (q (ReplayFast.packedGroup 6 0x127e5608ac70fea15341f783f10422561c3be8a3f150a05fc3b4925b1362129ca1286651585113e56387f5070215341f583ef07e215e42b589db150a2afc3b38181089e26c410680b103be54f432d86e70e8a13cc1859024889f2a1456384a31586522424f8a9e874b0e042a683eb07e21ed42be85770ae213cc4ed8ac1157e049c108818126ae201c1d2818481b303640c2802f05ca0432224c467248504360a3835b06250366542810d13b60364562880108922b1c1c4820f005e15341f783f1089e2afc3be856b147e2b043b4950b2849113e1c4820f10020b9422792a5068e1d14a0581270625113e0c08389041e0fac1f788bd116e219c4a68e01036a55640838e272d59112608689db0aee2b042278a8481b304344ed802f0a9a0fb41f7873b0b5206142db8ac70aee15c45608abf150a21544038a9f089226c406c80d5092916de172838907d60fc438684f3062a049c1a38e012a364a922d4c10d13b61cec1e285b7158e59dc2d445b78a9a15dc2b88ac1157e215484d45a98b524db456045a98f0a276c1f783f10b3a497c51f877d0b0904362a685b70af215cc5638abf0ece197c5638ac10ff21d92017c54d005e565c08685a913b616dc5638aad0af215cc5608abf0ff21d9c3768765958a08640a081d3278e07dc9c1818b0dce05d40438a3f068e0d6c4d88185042a0e14a5a46ed8cbe2ab22dbc57d155916a608685a914fe16dc31fc9d30afa2a6a2dbc10d034a16a453f85b713ca044428b89ea8b6f00bc08681a50b5229fc2db87850282190c9e3870d152d16de53f89d30a9a08642b98141151a2a249e381d30ff21d9c373818b0f3628ec97f89748b5316dc017810d034a13f411486430c7e2af455d82190b5118fe017810d034a13f411485b70c861bb457481410432074c0fb818b02ea18fc52546ed821a0694114865f82961c349e346438a2e2ac456e81410432074c0fb818b02ea291c31fc35b0c070e140c245b7821a0694114857d0b6e145c55845b787de00bc08681a504524ff42be854d09070fac1f68abb15622abc1b08185042e201c1f08635086e129c24c80770b3e26b454e8929019e0b74a2543e1830a201c10b8ab926be248c49488ed121a213c4aa83e10b6e2a74a3784828b6f061410b8ab926be24a44aa884f100e0fac1f6985b0936280cb0d89ad0d0e0334aa087652d050f8621d8a9d30b6126c50189ad2a8211b4729422993ca145c4ec811113d506960d2822928ae2762114c1a5157a06944ec8b5309462abc53f97f50452125c1f045a986c206141c28a3d027e55b21f0c43b153908a60cf86651571067e1f683ef07e2067a0d2c3ed07de0fc42bc85770ad6274c4ef89ef0946125c4f497f513ae199421d819fa4ea13ec939411187d60fc43868a70821b067c017811109fa29fc086819f005e28b44a1803f09fa0fdc466885f034a15342bb856b15362a243fa8181028e08a2088c1a5033e00bc08881a707c202c427f85770ad60fac1f784a32fea3b6c14584a5092e26a44da8147087642a227fc4a513590f8653f85771536051c1c493c70c060614181936e834b04340cf8517005e15345588e9f07c213f40888181034a02c44dc82210936021caaa8aa309fe282a27ec90f145a119c4a143e18a2e2a32114c767278e0f84373879b12f604b445981090a61067e0869597005e08a456087ff155a067c54244bbaa4606120cfcac10422066c2a683ef07e2113c56385850efa28fca8b83871c921da40cf444f842215342b88abf030211244d8849b010e2a7c63698130c3a129c3e58ac32a163b9a224c571157e06042a680b1265a049c38993c6845308a45638577155908a6542844909462b0ca6394b1015e2812086d597005e04341148ac5155a15dc2b58a85158e2afc22784bb153e52242518ac28977616c24f849d140a26c4a638ac2889f0e242274449894a26c2114c10d0452112453f444d9dee05e2224c111094a02c44d64229889204340178577089a02bc0c2936f103608a425d835d152e284ca73935d15c6531c4df44bb86ba2ba2226c3891536044425280b113851126086802f121e28b44a1846708922a5c386844c87c30fb41f883e0889b15ac2bb83eb07e213cc093844d089f414c0c2444d9512060454d87670a9a083c3fd950b280d11264a1985f121d0f8685084fb21450436acb802f021a2ab41ed890f145a617c4a143db83360fbc1f88abb06c206141c18a3d0efa1602086d5970a9a0fbc1f883db021a2b0455f82110efa15c451f8ac70ed239243fc83872a2e067e453812712ea4f1c373879a821b0f6c0178e9f021a04461f583f1022213ec7ff828b208104461f583ed207a0a2c7fd410d87d60fb41f783f1021a04440cf828b0367496427d9250833f0fb41f783f1224a13ec8964111834e0fac1f6811109f6067c274906f0516429a0cfc4fb07d60fb40cf91170cbe495a0cfc08d07da00fc23383f71186233c22685a90b664efcaed912a82230fac1f683f1036613a408891270516494a088c08d034e067c108859107e2140428181110ff20f8401f846705160fdc89c88c3277e233c41443e1811a0fac1f8911b1d8a499c01e878912ae56ec43a85b3119e5a34227411187d60fc4088911b24ce00f42f6970f12ad0446046859107c20fc401f846707ee230c46488cf1272113422485a90b66) (ReplayFast.packedGroup 6 0x2abcad08ab1157a1544a0e83e081ef00bc0cd8025155a06cc558869309fe4edc6b684a307022af40c2849714fe2ae41098a9d0cca02be3429698805f00941f583f1028213ba012c19f2b2e02bc01780f7004a2b5c1b383a501fa5fec63643a5833e009401780f72b2e02bc56b8367151a2b64558941f0b521534015801d137227fc06384ab278e15f42b9985b0dce2b745658a0b0cca1d9c16d862520850d9e015801d06ce26e4063873b0a0a16a431f859107de0fc40e881bf089e0d8451481850e4a2014109834907a622e445a88a1126654143b182e52afe0dec565876f148d0d9e2d4863f0b22021c63694cd0c3a28a46a28725030a201416f83490d664ab44a9895b0ec6228445f95052dba0f341728367041e0e0452389e5037e0dea012c0f72b2e02bc28b8025157204445714025ab2e02bc28b802f014e15341f583ed07b60094241843700ee021c07483a4804b200c2a6849f010e31b407d861d1a8a00940c286b3042e54544ac449f814e1534015801d018e07440e6844f06c2061410b8d9526be0d1c4978177117e01dc074892d13310f6eacb80af0a2e141424f83db0749127e0438c6d07b6120e07b97fa87b7351416f8184804b021c24d80250b9619fc342868712d22804a66825705990e960cf9597093e02ba07bc19f005600bc00e84a7018e03dc2be81d1038e539c0c284830a9a565c05781cd037e0e9403b865f033e565c057802f014e15341ed849faa1226e21edc2dd07b5120e40387fb15b90f6e10980f1109e24a445d859f07a60d3c56c43a5894e17542e58dd718da60640bb820303fe055436184990c6a1aec1a38f290e7226543f88d950ec626e456e8a2915462b646028a0b0fea1c9411f95c881ef067cacb80af005e029c2a6802b07d600741f680c703a2071ca738185156226b410b88070366167c31a8929086e213c03b82dd01ed067e25183db074a565c057802f0056007425280c7033615e4a2b97f515722af4332819f0876125c24f43db805e00ac00e84a5018e15e45a98aae874b120c2bc8a7e815f0f6c0c283a507520f6c0c283a5101e02bc017802b003a4d7406343a5815e0e941ed8185005e029c25d84fd01ce425c5608ac70ff2276c108854d07de0fc454285850cca1df4a438a3e89fb02bcb4b802e89770f6c1d08184874b120c057c3a5005e07341ed80af140a0614053854d158237a41ad881902ee2b0c0438dbb1361120e017802b003a1294063444f839a071cc2b43db805e029c2a683db155a051c08885770ad64f1c2bc8ac5158e2afc37389db100206043b3820f071254f21edcaad1582201c10b802f0a9a0fbc1f8814702224f1c56286e70e262b1c1a783db13b60e24a5a87690ece29e21edc34f0a9a030c40d89b0874b15e455642858432074c114c1f702e906ce28b8aba834b147c14283f681b31894956402f834a00bc55883f107d629c401780d9089e06cc0d2854d0f6206ccbfa86e70e1a2b6453284bb15ba1fd40d9865b045213f43cf83ad12fa22a44f2422995ba0e041c4864313c900be06c8517089e06cc0d2854d0b8617441f8802f0cfa1edc1d282290afa120a1d2c44f01b206cc2e185d1005e19f43db84fd0f62145c0d283eb07e229c41ed402f81b2145c227802f05ca15341f583ed0eca10dc24c84a700ee180c108878915762a9c4df80cf01624a641d287f908762ba42b88ace8f1300942e593e504ae0d7c1cf460381b2113c0d986c1094e145c3018789135a197c4c84789889e03640d98517094e1b04301802f05ca15343c493e51a8a27240c2834910370b746ca478981b2145c22781b3034a15341f887890afa1edc241ce3909051e2610a80d9089e06cc36084990cb600bc172854d1bd20614403859f12462494497890d129a22fc40393e50f12288416e892c8f1308642a6857302824f1cab686e70f122b4c5558e55149d1e263cb87690ece290a301c65b157626fc4f582150afa15cc0a0821915d22b3cab68de91d26180c525476581b2113c35f81b28ddb0e041c490688c7f0ed41dd80af141516de40282d90d6516a634286871546616c505450585c60b6c05781851a8a284a227c1a501b2164427c802f05ca15341f583f1151a145c53f8a9727ca287c392844f0f0a1c142b8863f09e62a2410881270302141430e8635152226f48fc89a5093629ec42a838110064d5a282c3eb07da5d1421b444f951a15341f583ed15361fe42278a910c6a10dc24c84a700ee29ec4d280cf042a167c494884f01ea0b74507444f951a2a6c3fc89bd089e197c2c2444f8a9a0fac1f783f10efa15cc51d89d32a3a1b9c53841a581b2128c0d297f50366113c0d280d909465fd40d98a9b094a269454889bd0fee16dc54487670b5216442a68a7f0af2274c10681812a5614122dbc56b14fd16a606780cd134106ce1f583ed07e216a42db81b308da1bb482045a987da0fc42d4819f08ce416c27d904e834b03648268577092e29fc3b281a509fd1d963b28a9c834b02c40d2476581b20e9421d8aae8ddb13ec81e41b387d60fb41f783f1036516de2398465074916a61f583ed07e2499427d9254893f2a742bc89d6889f0ed41dd89ce874b0fb41f783f1209613ec82840d9ab2e2ab42a680d907020e945638111158a1fd42278ac1093e276c0e78573278e2afc37387670746061410b834f2969)))) (q (q (ReplayFast.packedGroup 6 0x156c56689e727fa2b924bcc6250d65043611c835b1c760434be0495b86a621c611c823527a10b9e0ab96b28117000c173808b10e212aa1b6c3ad131d0c9e2898a22864b0db41928327280521c611a823726fd217e1d8986090ab033ca2c478993c60e0c52246eb8abe5142356c4d709e116ee1a78625090515ee8188f351e6514b6a39856f0faa50fa254c4a913aa27b44e68665015f084c05744a9816208342548685019e6054b1b8a7689532aa4a588a5887370e14ba342e781c61a7cba5408b846e08d400182c7189a07c43ec937f2952022cb4585a505ce15dcc0042e7800652a411a823726fe31343ec82c703e2022c2d2968b05ce15b4c0042e7800652a411a823726fe31343ec82c703e2022c2d2968b0b0e57cc11b87b70551077e21d852c81171f64a1f857b2fee600411b960e8007548c4fb82370116271410782e7000628543fd83890552077c0538a0713fa0dfca8889f28007000c173896883bf08dc15582a90cb6029c0ef42e793fa000c1cd82e709522822173c2e7075e2852173c2e70702022c4e2952313ee0e544f987690d5a029c2dd886910a91ab604589c52be6196c881439b85ce548c4fb808b138a083c4c9968b01620e6c50a87fb072a27cca4386418cb657ca1cdc0030cf257ca173c08b138a000c2ae85611412285425481af8cf25a2caf9408b800606bc504808b0a9a611a0d7c08b0a9a000c0d789fd0ab6153c50a8a07101619e43ba87be835f022c1d9897b1429022e1d6839b13e6000ca9189f7046e25d44c9821309462824403859f124a2534155865b0cf2611450a40038006256c4e2400380060e644f987892a4627dc50688050472083c0bf8383075e0c6c18a8127068e0f3c45e88670115000e50a952313ee256c4e28389041e1e2411c8979253622f443380030636049c0d789f306fe281c2ac8a74835f548c4fb8389041e05fc045c1af014e5b12001ca152a4627dc4ad89c5041e25e494d88bb12aa22d445388bd10ce22e44b583890f1228344028989045608d41ca89f302fe3924a5e885f06a60d7cbfc89f114223bc431282e705d21c843a586eb0c82000c34182431c8654e2001c86f10e22174446828f0006022c09681ae8c83190432e86ac90bf548c4fb820f253622f443382390632049c42f93de92f30d1ca9189f7047208d49e8834913e1256e3c48239075a1e6609f831a8f13548c4fb8789142a1e641c48385138a0e6c4f94799941a1e2450a86e72a4627dc4028237132227141cd83ad13e6256c3b4879912fa22fc4ca89790426264c06182a8932b08e41a3813f062526465068789142a1b9ca9189f7100a083c4ca8a07030215643b38990932b548c4fb820f141a1e2450a86e7100a0dfc4f9817f0ed2217c4c8d53d014e60024bdc55b13f90e6e11c8237073629a23c4c3af0f1125be05395f28f1325bc4e28a0d0f12548c4fb897b1de227f44c584a51411262e2ae945092df28343c483b312de25eea9189f7141a264c17188052e8e22ec4aa8235046e0aacb79865b0d5d25be1d989748f131b9ca9189f7100a08e411b838127aa27cc1c189c50e0e284409f8313068e0d4c4f887211de218943a5896f117e5b7498182131412264c2bd878892eb030cb624969846e480a4adc66513f9254e11b890f2d160aa24a1c23522a1243e11b956f2a2622a6bfb82aa90c3051c18c485f8ac227f242ac2110abe24bca64437f832e0dfa1ccc239046e0e649ea48299002516240dc8132f02136c3ab469385be1894349479f900e0b74a2c478987663cea0f0c01d03c11d961d6831c8ddb007438287df2eae3552349c2170d0a120a32fc1cd0c870264a49463f8d721b04bb746038bde178487245d5808650222e8c7fb2cfa0f322e5c0c72926011c31045c3adf63ebc3688fdc8b53181ca4041ab83564f822bcc211041e0834594437f847208dc3c0837e8a0b083c106899c89ff08442ae80b1253113f6b4596c48977405c8e4847323b112c6c1782e12dfd127e59c965689072014a24444f8be219f2203c81128090fc6a4681f925910fbe40895ee87db04fc0a3858083bb453c0ee43eb8fc21ef21a1c72d06850f863bb839d27850f6e3ef87bc874b3b349e6926108da41221cbc3af06390d9e34392ac8367101c258941a833f203494041858436030caaa4111a63a51ea07bc8f3116610eca299468805f0e5caa3402b870e4f72012d6a912490076acb802f004a00ac00e811101ee4edc25284a3018e5fd474e40f7822203dc5584111804a295a07bc0f7004a0fac1f88517022228dc55d4111805e061408889d8830b00940cf83810dda0d840c28383036620241b38a3d0e0e1ddc3de41b382222af20cfc19f004a0fc41f581b309da1b9c277812707b6154c0c08cd510c624941d28211005e00ac00e935f15ce129c4e18499018e2a6c4c58aaa87b7154c10887f9281506ce0cf8553074a084455e81b3157258fc53f43a581ee00941f683f106ce0d7c4198e3b0e5a06145108349244213ec90d4367804a56ca0cfc02507de0fc4088835f155e552c2a1937d086a4e2a07bc02507d60fc451b8aac805f00bc07b8aad004a00bc0cd8693076200bc01295a11562066c3498381295a2abc55e819f03671fe42a8802507d60fb431a84a7086e26b403b8499042a3a4c54e865b019e3a740539298833f00bc53f8025295a) (q (ReplayFast.packedGroup 6 0x29b227ed1f70022408a191c32306d725d408643698426212442793311176260c3e3836486470abc4b4832286cb0b5c1e94323821a0abc1d58322864b515c533432380060ad4ad7836506460abc1928239046e4f54001823506d228cc2c5823f073e0d4c50c4369821a0abca2b8239046e4f541b5895b06d10dae11c8237055e4f54001836b148a266c066931086d7000c11f858a86d3000c11a8a27142e265c2c580cd04d650843cf4365855e08e411b93d5000629242c5823f12b628aa191c10d055e515c192810d047208dc15793d500060ad409f83132b5e0d4c8d5919306ca0c8a192c10d04720abcbfc87070f310c8e0018a45133629249558a16821b13f4252810c85ab000c16882d514d906d640694d8821b254c477810d06d6299a086c239046e0abc9ea81b50f1204341c1889a821b08e411b82af27aa06d43c4880713321634477810d1152000c1dd82351396279c1b283690d0e0b64155914d0cb6541c1919442821b08dc157810d240614ca086c325021a299a299c32512a60dae11b82ab0cb625f2192c32512b6271a192c239046e0abc9ea81b5070614ca0dac237055e256c4c981b5138e254c9018a19000628ac16c898b143906d64c98239046e0abc9ea81b513960c944a98a32864b08e411b82af27aa000c4778a4905b2262c51c41b5847208d4192916111520dac4c982370c820aac4cc82af0cf213f4b62890f014e27344c48a6d036a4cac9af4641864a19044a143c7a8aa4ccc15f43259152264c4cc83c700060ae415d858d055e0eec11b836b064a480c4ca4999842e085410889cd121e263a4cac8070ffe200c536836115c1264e11b800313c613f4155890f11de196c5338e8b15a926264e6855d14a525f600189cd14da294c108868705aa43ca477c969055d22a615788a926c613f2454c2af00060ad411b82ab0cb619e445489cd14ce29b452982111de21a1c87948a9855e08dc15586790cb65b1405388a9000608d44be88ef042e0e0c4f386410d0e433c8a2825d288525f64548003056a08dc4f193d707064632477c2af000608dc8c682d913ce2a3cab3855d159a466c2b88ab4915308e411b82af27aa272c5228239046e0abc9ea8a331137084411c8237055e4f5400182ab0cb619e451c8a490aba23ba448c89b0abe224244dc9dd0aa2278a448c5591591222645a9331117a0eec066821313060ca40f544a18ff65d1c723898e878f000c11c8235046e46648d182b722c10abe0868003047208dc15783c714665b142508a4d01862674169858b047e286444883651112433a448c239046e4354444c25d06a6462a2c5c239046a08dc8a283652299128611a84a10b1642fc13882731efa10d48b8458b800608dc15b825b21a1128611b82ab0ba608d425043c7855e043400185d3046a08dc16883c72d8a0aac0618a4d0943162cb8243c7855e000c16882372d8a0aac44884a1078e000c4e080cd05a208d435f94212e52128c3cf8ada878f0434526800305a20e1451c83c7111204fcbea4891846a454486c970504be10d47c6488984720e145208555027e0c4c1a38d95094629123cec18d0ae651921e3c0a700061fec1e3879d1112156c74389a2878f000c52289b7019a0f1a3cec79d28a122262a6810d149a22242a7855b15a20634c30488995320e1451c479d900e085c00180a70f3a0e14a92899a8f3b000c4e080cd0f3920be10a879daac6167a322c2191a15190616880028a67256c50b44a1846e22a21e6c8bd11e628c2157c10d000608e411b837f06f20ddc320876302fa062c1578a77145e2b444f682d10692083c11f83cd094214cc2ab8a988943000c4898917112222fca1893032dba2aa456d849d15c90f361578641145e0d8c001823f021a29dc1688239046a08dcbf1864522a10abe11c823706ee062c3208363021a000c11a82af079a08fc25089cd05a25b143ce97e30c8b42e48a2914d270219140488def11124aa483e889b10ea0c3c417915e8f3b007400182d106fe08fc2eb85c50ba608d42e6897d29420dfc1b185d7047200b411a8237230643148a491630f2a1e442f4863d22fe46143ce960322f925f6af69154905f4a9c4ab44a18006043411c823706ee062c1578641079a08fc1bf838914c615644be82a906fe298c0018235105e57b44c4917f22b20b4c16a899d14da1284529843b14b126262e285d30cfa128c2c2482f86fe0d8c11c85c5046a08dc86591652296461c41791830c8a02449c08def2552420443a9417128e45e2417c01d0bae17142e985cd29411e763688e331b150f3650c8389138d0abe0868003055e08fc1e642af847208dc1bb818b06f21d8c320837f0006286451289c705a2083c2ac9817055e52ea1e6c10d06c60dfc11c823706f21d8c1bb818b046a451c0f6817d0faa000c2e28989139a277416887fb06920f3445e88b5116e22cc998894d2862264c8b785d10f3a51a4373882f08ca0c6ca0b916a932715342a885a513c5262600e8235046e08e41bb818b06f21d8c1bf810d0006175c2e285d30b9a25f48b9898922de26445318a530cfa1614a50916d0876127452c499185a2083ca5d498986fe15842ac8a8692fb08dc5f14641847208d411b837906ee1f7c98242af8cb60aba086c3610219022e05386408007000c11a82371dda022a4bdc0290ba61174547854f0aba) (ReplayFast.packedGroup 6 0x5d24a77974708da0f32254c5d3035e00a422e810d0746000c15782db0d0e0e040168023003612a4c0393670a5a298a250c10d074e278a1d1c3d1035e04341d186a32d1660021e8c10d0752084408683d1076627521e8c003055e03340d782db04221a1c086838114562734402974929de5d1c45e88f3289a11b44e842af84220abc4c74211800606bc3518687042212844d3899b154627043fb8a49057605fc00180d10b2604341c08239046a14144ce83d1117a22d473493312a72053415f871906520d144cb44a1821a0ebc25044a98006033416d8687021a0e0404544a1954e000c0d782db033604341c0802d004600a400d84a9300e0e4608681af0702000c16d80cd0d0e022eba4808b29dd06be08684a1055e06bc2998391072a29121c8c10d072222241d0810d072a28ca444c10d0702000c16b94510abe15742a98a3906fe0e645684391821a0e0400189cb13720dfc1c889ed139a22444514533835e266c108c395021906be15784a1021a0e0400183bb14be06bc4c789a7136e08440bf8a490b2603444ce945528a222f42a6855f0aa623cc0f589c1136626ac51894a30a061dd421c9471135d06be08683a112f6085400180cd14be0abc444810d070208d40d7898d28aa2a8445e885101ea1afc299498d845627344c68a72835f0abc0d788889543000c0868381100e25bc743497b894204344bd83af15b525ee250888914be2a9c4bd4a5f855e1284001810d14be0b5c5528aa10742299a552c10d07422732550c10d0742000c52f82d7055e2224115898d035e29ce3458a7694bf000c52482d1133929261e289a894570ecc0864871846a08e47d48a5f10e2145c1ac8a7292f704341c08003046a299c55087fb1d0e5d1c05388bd116a21444799331124228c4a1884390a66097c21786bf1db62a2a444c4a1021a22244f3897b074e0aea4bdc10d12f60e8c536497b95aa04341c0897a9113128456a810d070228ac4448ae5149229b44bdc97b28a129261d4810c911304341c0855f28a22222515ca2b0219128608682af09462a9455184a114570e8415d44a195ca279c0868aab159a0dfc524876902fe1284444c3a114d912864dd89e7041a000c3468593021a0e041dd8239046a1fec25088bd116a39a4499814d0e3222241a28a2a955726ec4f3820d021a0e043b38559154e29b44c4808b29752a9e1d0810c95470ebc0864a9fa81e268254ec10d0766600254dc9c302e501b6038806c952f18cc31685d89523200ca2f4a8d81624c62544c1970f020e54a9a4a87832e1e04ad384d306f52a162ad935e94ff28440ea4a7b84324ed40e94a798e5a20ca53ac0e1006129c61a9944e94cb0ec40c6857530c129861d781b894af086409f817294a708640fb81d3017202fc4e146458ae606343224a4f83020844c084a4d842a508a000c001001a04b2525c5cd0c1e1834523c0750061290e3ba87ba81ef155434280f694831fdc3329558947f13749ce4a3d8ad616940f7955e9477156c81c47518766076a30ac60f046a17cc3a8874d2ede19542ec46118c22185200ec01d2bf528de00e984c8def007437b4a2f803a5aaa314c01d0c5128b600e954c94530074b664a27803a3e8a512c01d25ed1be600e86f894470074bce4a21803a5fa23bcc01d0ef1287e00e9498943b0074bf64a17803a5eea50ac01d2fdd284e00e974c94230074a874a0f803a3afa506c01d2ead18be00e862e8e5300743944a0b803a5db2504c01d294d281e00e973c940b0074a4f4a03803a5a92500c01d242927fe00e8e0a93fb0074b6349f7803a5a9a34bc01d0d2d27ce00e8dce93e300745bf49ef803a568a4f5c01d2b0927a600e94b293cb0074ab049df803a41524eec01d2a59276e00e949c93b300749a149d7803a4fba4e9c01d27a5273e00e93708f8700743e1497f803a25fa4e4c01d26a105ee00e817a938f007499049c5803a4a524e1c01d252526fe00e92968063007401845d9803a1762498d2b512625c54bb949bd8dbe14dc26b42b9857208d41cf810d137e0c2c4de49bf846a0e7c086830b20f90ae615c8003047226fc11f89c30472439486a88fb21d1270e020826123564d148f349bf847208d485c915b229a457c020874313610ae611a82b9073d26f68338261212126e608683990766272a4dac04113631b3cadd49ad8d1a36f24d4c10d074226721fbc03f07ed269631a872b2cbd19062e0864086cb084c1b2439b8ff60e6a349c34f0d2526862aa8f1c93331fecc2245b78d0e16da4cac04714c1264e1ce94d293130e24c0b497d84b6453a4afc46712bd25d63ba926a92d30b4cbb5495b833e5da24abc0771b8d254e1aa97f0928735746a8490f807a255a477c5ef1ef101fe0a9807e9153084cbae489b8b2a5fca3ccc01d056a000c9f34789842a4a62264c5d7099119062e4959e8b1716449a44533a19250821b5c1872d0d0c960709688864750cc93e426983ba42e486b82691ec10ae6186810c855f0eb4086c8ef06d6043415783ab05720aee00182bb05ae0b6c53642bbad2a000a15cc2370556196c1548323000608d48c6915105760ae44dd899d28b60434157821728ae26da15cc10d055e0ae410a821306490ae611a832322a208dc8c680a7021a0abc15c8533100620141924533821a0abc536880728ae2b5215cc00305720aec19193f51d0e))) (q (ReplayFast.packedGroup 6 0x35e410185950b3207d43f4859708ce10ec2968d2d0a6356c4a67857e8a5b16642cb85951a520fb403b802d0ffe1e240438b56840f081c21883ec840f0fb421a82068a4f10d41f6443d887a5b9a1f6c02d1af216542cb83ed186d14162e086368a070d3c5c444b3808619aa250c4fb094257e4adf44a9808625b2250c4fb25f111de01e95ba88b317b4b7c443d8d9a1b3c21e8e1888831bcc2d99358887b51046fe4427804e135a1e3c34f18810db65df8bbb0a2e2f0a0fec5171a4d036638f87fd01b100b601683af075a0f1a016c02d0a9a07d40fe836d1a160f1a1b6c7e30fb65932016c54d03fa0db442f802c87a359645c643cd98f21544640402d805a16542cb8cc7199a154466243c7805a16542cb83a719c633642ac8ba4874f0dfc5d5855117450dfe2a9855f19b90db6016859706da0adeb708b9e805b16542cd83c706fe00b41d382b71d8612ac214843501ce3b7c6b8805b007201f441e88cd2b1a38521d3c02d086a118c15b8d691cc609c470442b7885e00b61bf83cd08c600b4103c761001d00b6016800f0846109a016c3a706fe0f3423587ed040e16642cb802d0862352c6b083d10a523aec11e8d75059a148c27d82a5182a0adc6ad43d187ce003c05a87db0fd2165c2cd8d870eae177c3a183d11aea51046b282330d9e39044ae8873087a110468243d18b32165c23b402d801e00b41368528805b0e9c1bf83cd001e1f6c3f483d1089600b43ab84590b32165c7188e190e8611de29185b488b301dc39f43d1824e01dc61b43a786fe0f34234800f078e0e9c73b8d8304fe3a0a1bfc5970b3659ac1bf8458879b39b423b800e878f0f441e383cd001e166c2cb84591cad11de1398e14879b0f442cd8597078e116421783cd0d7e3c021e8c3d108c611a43f687db1daa10bc36243d18d7e11ac6c986bf001e118c1e884310ec10f4635f800f07a202cc11e816087a31afc2028437001e19e415384a107a211da250cebb10b2510418d44779aea09e470c43c78b8e173c2e98a05078d0f462ca85990b2e148c27d8d2f0ab634a21e3c7db06fe0f1c1e68f0108c63b521e6c46f08d23b0a1e3c5bf0ba6173c2178a1c874f0e9c6d8846b1e010e9e23a84691b450dfe2e385970b365a0499c845b06fe007cb42934f074e0f1c23a8d9f1b6a36942f2842f0012003a1e3c37f0a9a36c42178007024e13c21d3c37f09d6210a1bfc37f1daa11d46cd437f88de11c46d8436d8b2a2efc2ca85972e16331a194c55b1b290c9e13b82751fc50b6602f875a85772834b7642af813e05bcb8941eb828e5d4a0d0c55b1229017e38586fb0bb100b62708dca80530bf417f9666804704340118029075e2702014c023021a0eb41d7802d13da017c0148ae480bf07ac54c402d821a0e841d78a768047008c08683a1057600a624c805e80471e1402f8499092e0b64011802903422b52014c0030ff208542ad859f1252255410882ae8047043401680230052006c5478a8b075a0e844e89783300d0b6608683810006268c16c89bb0d0e1fdc33293670d6226cc4a8837f129a266cb60856106d90b664d1805f021a0e0424e89b70ab651444d442af821a0e041d683a113ce1bac536422b88ea473a108c7f70cca55020f5c805021a0e0400180b11d0d06be40186b28343000c343810d07022b6c33294c72e921284533414d8cca510a045c20d0ac211da02fc10d0702000c0d7868701160abc16d80cd029a084402f414d842a033416d88030d0e23d4476889510a6253ca61405f835e0b6415781a10116085400182db10061634343944d1b1e017c72d814d1f0a14942938326829b000c1948443088a0f9c06682db04560534a0a8a4d1b7633ec491803300b61774300890d0cda4ba44a0876b011e12cc298414d8a4a149c10a8003019a0b6c20288030b1a000c34383bb047208d41e386b3255a25644a787190a0239a4998814d03d60afa194c445042a033416d88030d0e4da45418893266224ac428894f0b3e47c407a95410d6600cc2ee94fc864f101400182db0d0e0eec11c82351d221ac4a8389590e321404734814d03d70ca41a2832680bf0abc0d782d903425134045800305b6200c343805f112625649b495410d6617741c8846908da36ea0d0c1a10219017e001810d00be068655483a914b1017e10a80cd05b6214407980f50066200c495859f0b1a0eeca268d8f011a11ac1d3850303d606842b4805f123d0e9e06682db0d0e0e9c4a7933126d20afcada88db25f10e9e16d86872a821accbc288db2b810e8e25f850e872356d446792a085b306bc04588030b1a000c343810d07020eec1c889a713520b64a289455042e516c2a8878b117a22d44d589b3126623cc38c94a3080a1404aba89ae872306bc045880300061a1c35182db07220e8c358894f26620e9c15c8d452ff10e9e0018a5910e225a450c43a38746196c001855f12de36ea1d1c00305b61a1c10a8a3b019a200c1d183a728c6000c16d83c78c3a0ae21d3c65d042a24ac42888f32b3603d40798033289a023469f43a3821a27541d38a58842351541e388bd117621444aa892104da16da045c003035e1a1c0868381055e0b6c06683a30422022c53342118746000c15780cd035e0b6c1088687021a0e041e6808b13990f361d183d1035e0abc2548003019a0b6c343810d07022aa453b8a99100a) (q (ReplayFast.packedGroup 6 0x1c0450249bd937a13da6aec5890a6e13ca4a5c8111295356e138913a9aab156c2ae8b9a941f58141d68a0e9297252c36240258ff200942cf4d518ab632626a5c72b17b1275e33a880b13ae271ca794a7394e60e9a6a3c35304a134fe0ab83a29a67077486b8f6504ca42f2696c80b0f7d25f611092ae83bb07744be827104de3dea688c2350fbe1cc42944d0b9cb2096c6ff445b8142116a682d06704c241f267ec6310bb12b165628f8304b63dc266ec2730516485a66ad5e92361331621984f6990b1dd41d34c6d8fc21efa0a4c14900612a660a181350061252e34786911531227e44f894a989708f4129852d9aae14b252dc3e714b52a8699b8aa0930b07ec4c24c41a21e3f0413c924a986f285cbdb40d18e3e0344ae44c15863655b417e4c0589ee13cc0e085390b092f8e11f943097a30bc4a684bbd998e0ade5de82b686430c84ac44bbb8cba1c5a28ac5152ef217625bfc0431fcd130e0ad84c288371ccc20d4b53a0123fca59cd3351f1d0566179815880e301c40ab842095d3044c2cc84f295cf16f42e4871695832b045014ae5826a05ca2d4c3e50b512b8e5718ee280eb08dc0b2811300a2082403a809f00612b8e236922c95c315746ca4adda1b2471413c8f8c937b26f42794adb8c161ce256cc80b0f752b5e370831495ab1bdc7794ad38086419a568ccc71b2a31d2567c5e929292b363989496959707fcc1a4ac9808e05da283c507074d2b1e32c85d88987130c2874ac584e2099486344c5898a1612561c5b326352b060268176957f17ac2f7967922852af63f387d90eb508063f582010a252aeeb2d95be95734acc9734ab590161b121f7c72907dd1be634786f92ab92ac60038420840b07cc1028100955f1f8c128419995561ac40cc4aad843607523b0c761207d2aae07f80fb04112aa639883a6954f0f0c16492b100d62a0a552c06b04ad2a8eaa484aa9543070481f4a9980be3bca547c835086d2a0e296825694ef19243bd85d894e753cc39985d894db50945cd441b8836186a533c43709324fa2531d02b204e11a48144a5f8b324e5a52ed0af216129667f58fef08ca3fb2398c7350e621762524ca170a91291632983a6947753cc9dc4a398c9a17623d7d5cd09e51e9e3d387af074d0b663f387d905b105c60f881ff10be05c216cc69905b128de04d80e4943328643a48745249d28ce10c81d294631f743f786c49457351c0974a19a4261d0c90849ed93aa1f7c5ec49e7821a202c50387ba866f185c19b49e3821a202c4ff86c493bb08f46ab859b06721cfc2ec49d58e0e20243dd49cf83f207c40eb49cd838e06fc10449cb8cba166c18d49c990324fe24e0c27304e23f0a4ddc729089526e640795d0936f0be418a49b3892a12aa4d7c16f02ce1ac24d5c16f02ce08224d4d65f0eba17dc39449a785ee00c24d1ca110411267608b80308f73271c3dc499b877e0bdc3588030932f270c96e498f942e151a4c6cb0905a22ca24c2c7e50a9125fe4df850e92f7242428c496f8df207d24b6c0a1013a16d24b4d71907a5236e3bc8548914718ec1f385e50d9a4bac971489585fe0aca030c3e500c22972448c5990061210e026816302d21ac442180c703760192444c5f12b9505660ac812486d30d2411f836890e30f040aa820890bf04d40a1879890b30d4ca6f48538ed609c41398fe49087008c358804d13d2031a420c80d29551fc6b7881788fdb08940ab8174871f0e3c9b647e98f320b3a3f1c06f00d608223edc4dd2ce50e4e3bb83930f791f0e3808a368f17027c104476ba1d2479c13c8f9c8ec3117422d86530a8d0dee4bf844e80db065c1be837b256a53543be4007800e01b230ac0070c2918460038610855f001c157463f800e18fa06dc00701b51d3600394908e7f001cc21470b800e613a36dc0073049145600385148d63001cae14667800e1b6a32ec0072edd174e00397308b6f001cbbe45b5800e4b422d9c0071bd9166e0038c4a8b33001cabc4597800e27722cac00729d9019600380648ad3001c4c24531800e273a296c007274914a60038e7c8a4f001c3e14481800e4d32225c007139110f6003874c87db001c9654113800e044a1d3c0070fe10826003820886430d1c6e18e352de9081e16882d3164907d6394875a816b2f441d3405dacc21c5a016c745277d003e01f93be800f0fb421a83ed005a35e43f687db001e001c02e8321089607d473b80b38cf21b1202ec0b3016a13ec2408e18800f02cc05a84fb005a35e402e844b000e0c846d2405d840e02cc05a84fb00ba003c2408e310e8610f2240c28b040d0176007802d1af2017429482611c3107d610380430bc200b46bc85950b2e16140cd896c8167149c00780b303ea10ac1f641f584c2383a05ac53103ea120429383ed001e02d4225800702da15a43a4852c8ad33aa44208d968a5b16640a38d10816b081c2f080b51ce24f2433388c28407019ca3b41f58a6216642cd859519f20fb4016820303ea33f43ff808719d62d040a3821502ea167c1ad892f190a22fcc074481890214b429883ed040616542cc81f50ad234cc0438b590b6605d40a38d0c8b670fb403b85950b320d1c1ad8c9d10020b7442a456987da01dc101859903ea021c6618b35028e05d41a3835b0f3e31da299c389122914c60168d79040616540fa87e90b2e14c2296c207005a) (ReplayFast.packedGroup 6 0x420e06280bd13864e8a3c5c09b0f150b3e0b882cea04f16548135081894e592a7e3c48f04112b5e56b90429e0311cc7e340a381463c0283ec1cd292528ee31e94f6934f582c51d4379ae02269c1bc5073abd60952387ca6727d601cc41a869527b227c40a181768dfb1bf438785d8837315dc0dc506f8d62031a834c4a70046271cb775055973e31d41c18c58a0a71974bdf42498d2a092214ec29d018d413614d85d8a0870c54b0f831c8a4f04e4293429d81320a7432c4dcf8bce373c1fd4fef9bee3fba523c0a513fa291a18bc31709e5293e5c48a4e8a17142c52f424b8e62092ca3d50418922408c21b503d80e210da81cc1571bee5de412b503388521252818c2372012017a7b7c42913653dae0f894269ebf15346ca4d339ed613ec7b742699ec20a2c7c741dd84d234cc0ee8f5ea05f16cc2ec502b8bea4f3a814c69f01c60b3a813c77f0bb112e630784b8a0470e9c3088738a03f554c9ca501b807201f280bc5f30c6d402e54b90098ca2195421e4ffd93aa1f7c4194ff591921d0c4bd4fefa266144a37ad5cd09e11bbe37a85ab0ddd3fb6bb393231b1d31ae3f1947698cb4b1c41a850d0a1e185c899415fa57a0944039825302be5de25dfcbbf19260e0c6324a4f949e314c1c38cb493771c1cb9c89ba98c749a4af4913a9893318c640838317552e0e6358b8319320e1c6244c6b97060e241c18c6a9fd731ec62e838519c53f9e7f3911e9fd35c2c5df445b942e116a297c90d0a5d3f9e937925d233a23148564a4f97122e624dacedf25c114be0c0852e839307dc52741c18392070410443fd936a0ff4af48ad28d6b285c2a541c5a1ba42e435a90d4823f07140de82088237046c08f4a5d9026602252cca5914ba11b423990a89fbb19946904e259c4a173cc164fa99c2a1d0cb964fa3a1ba43845e790d484573e8c809822b23953e8e7d1846f08e2407a7d1d1e108e6406a7c2cb33199231d4773ccb70ca7201442a44bb9dce12ea327c64f0ca61204bfe4c85901e32127c1d74309ed29163278a449efb012cc104eb79d6e010c01f8fe8950709848af45b78b6e2a0a4d8c9b122993de6382875c8897112c3d3810c9e77131427946b5894243821fed38d07f9145635a85149dbf011476f4f35a01600448b24f29b09609cc12d91708eaf204c3ab473f8e7e19f278ec8090f7908061008a7295530f045544f138e0e07d640481f49e0357647664ef1a3124304239900c9dcf3b9ca7a901e9dcf11947734eed81aa1c2a773c46d20253b8eb1982fc9cff0a5c73f49ed875e27b239ac73528f13b0e1708ec296ff00fc5bf4edf807a01047f543fd936a57a41fe90e92c2e435276ad71f21cd3b36b2197c72c11056e289850d02b63d4a282c5c90a093b1694484aa9d870b7c5944bc5846e048cae68299853200c2007cbc51fe643a400790da978b57a4809847723a12e0e5c18bc5070a2e42748ce9123990c5eae683169d7f5c848dc874323793aee4ef82cc9d6f404c01d90889d530e841544249849227c274fcba70c4a2ea274ed3730a593a4e2de85c72c493a468a98e8784c2436a741cccb0c4a332273fc24b0bb139f6b3a864d055139de2e796d49cdb173c2e096249cc713dc279856b09ad396e9cc8e578c4a317a191c0730c320c8a4a5c4a70046252a72ac30d0565390e41f88569c73344423390029c2b47448ed84672041344692e828b226114ae2f0852b07f5118e6888463223a11ac7fc446388c6119c8004d119ffa4464238912e989b2814ad64a4f83de074a2a9c553149d007671a801c942b043450a46f98fae34421b4c6910df10b5e16b836886f719241bd437f8aba0dfa520c5551481294e0868a5283c30e640f04a2d989a28b2514ce351451289e2df8a269a17158470a46418b9e19023bdc77b1b4916b62d68d0a90b3055442c4393901e0e4a71ad4a9004519d629a84d90b7e117c01385c109a919be33a866f094e008c2ec452d847a14b2719c7f7208526461c489908013177c004408f8462023a718c7fd2879389e17197489c33085484e46618ffa1982540c55d1501134609084d09c2b0e1ca9d4e0f84325d422e9c6470ba527aea9989ea93ff04344ff4e0b8cee129c0118a0513a6186a6d8d7eb17c935a66b48db099ab335486b4e098296524a616c219278a265a563c4a700462b1a1e3c3c7185a0d3464b4e01ac9231fa157c09b055d37fe42f8aca9bfb13cc27b857309ad26d68e891a521b626d48444def95ba27047b3827f22212fa65f4851717dd37b6640855f17190d061a09533138937a62a5854909b2162229cc5890b0a14e42794a09aa66282246dc54b09b2236a6e7d2d90cd136c66d88bbe93770ebc4ea46f793761bdcade4c37986e082208fc11f041116b66ab825d0b59364673f84731b21371e6618ccb0a2e331a685cd0b1aad2aae0c78aaa8eb320443ac4b7997320d345bc4dc39f6211cc7de4dbb88da48726dac1572a1a1fac28a4db18ac234826d2c2f906f1368e1078d9f8ff652da6cdcd2118ca0e146494d978ef21b926c9c0831395362e2e7865515b60e9a6c3c4bf0a892b1e4e98ac69b0730148b484f68c5f04343178753278518a640586290d8a1a3c56a4ad98c5e2b626bccd791e8211947a44d7988e6119c7eb4d75813e0a7a6b8cac51f2e456412f90e29ad31674ab88e1e9acb13bc2cc8a7c9ac3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12ac23e84ed02da059c0b78085010203c461b8d571c0a399473c8dbf0bc212cc41340f180a6021c01183dd095613b4040816f010a059c8508495019207e406e80f114e904be846812f0e9f38547d481a727fe404a078c0531c7605bc0b6808700460ebc339867b00ee0d1c3a780a72c82075c2a687a50f5a15f41008aa9169603c44268849109e228499888bb187a4c0c5268c948e9f58ac3bb958289db0f7402980870046059c0b78e3b010a020485095ae882f008cb208a2287bb10ac02943d5877e2aaa1ccc3d510390e4e110810d1dee05cc09a814313dd0dee83395e92111061626d95d480a7014c0c2435da1d2457c12f8f9c80a70d7c02990f3283217c430493b70c16250c385432583e21692029c053030b589cb7190f281af0b24ad740d599c6155c69e40d3a14e0b32029c0530752203c1ee80d326c607c4879835d077a17c4a0c86090c1a182c642911d0955034e029880f077a43cc06987a11585034e879805301a6203c1d490b50c1a0fac06a839326c6105c25540d58be24f3c1bd87531e39034e029880f077a43cc3d285b306ba5062029c67321e617c402980d5076606140619605021a081476880d3251a58ac3d287ad0649035606a80d7054e043402990f307321d4c5068f1c81ab035c02990f301aa1e940538399010612021ccc0fb01fe0a9c08680c1017650644e18ae51495035e029867321e617c41a382051dee3b4406b8399073a1ddcace939b05260c943eb87550f5a1ea4a0c860d09364ad428994452ce213b4225c2b7150d0c962d98f250b29035e029820521e617c406b874f0c5a035422540d7840a17c49dd94190c125fe430580d70f4e0c92543d70329c62b423edc4292c590c96b158017004e27ba029c67321e6008c02983b3064a1ddcab594ff054a1f6c17c8a968fb753fc1df85f128321824305870b0602076a192c05321e60ecc1af80230be24eeca0c86090c1a12ac20b80bd018a0c9220bd549055258ac8b08f76864b44544e1832480a7105c8798053004619cc54b87db0eee0e741528da48fb7105c3bb83bf21e6014c24084ab0d3e10a401186730fb62a5a029c41721e617c4304839d077e1ddca0c85b325161ea4305870b0c1a12ac02982a529264e0c9c74053873a0aa44c98053092a4f049a08a872c851f6e1ce92412a4e0be437f915903ee5aecab987e707d6144c3ed5159873a0aa4029952722b1105e1a990f322c60d7c21484ab2c820ebc01185f10c12141417e916530320c6c3d48416a2cb008c0a186432139458e87984ab08520d7c1d782a90be24eec30491612a92014c24a5161b06258228acd643092942c645f88a89eef026c24a4f3190a64504b1c8f76858f1e641634c4198823cc40d5827f2161174687785d11ee309fc1398f708ba3356c2e8515585c250e28a9c09f0551454695a82a88293043416482a50291453e85c828b22a545365748dfca29702f40628a9aa2931ec49db5147844a2034bbd444988921d0c81b923f2461141e3338506a14f217ca3e507384fe09cc7b44e398516429c3a18e38a0230c04be34c15a02246fc23391c08893112491a473fac4e41ca1b5c5a10e7d05261548c1506d60a540a451458e863dda0f0c1e1132544e6a199643251144d6aef8436a25b436c895d1cd04f23e3a893c43700e60582029c23703f2026cb15966105ee0c040298a74a24b39dcb1385f72f625ac424a511dabda125288dc0bd018a00c288cc0bd018a445288bc7a10f521bfc59f4527847a355c2935115843227a454d4ded847a355c06280bd0432149c54d4d559aaa37b2758cb8730520b8457649c7945e271c372485b9d6e471c8e291bf1d62468a097ceb7211a5cb470a812f0bbe216c42e88c912ca0fec72091a4992307e40f881d2969b33b45a68c91015e345a879c353151f2a3c0b050f18f324ac2877d0e323be43b613c8f9693df27bca4d4e8b9d163802875d0a72245432e3a19114a193444414592309a13125c68450c780e60944a1d806b0929427653a8494a077157c5b44c1586d6305253ac0dd14e91d460a087509d17365484c8e8a87d71f641f54fc782361b6a1edc7d707b53a2e66f8bfb1d162e925dec9fd02e5105e3d086ff145e16cc20b4b3f8a5a28ba29bc53d1f8d1126224903a8a0f5e8c29b85071779174684e8f7282632c8c5a88131167d0e161c285d0a14f429c80350c5a2f645da85fc5b3283142d6086867b138e1ef2858d0b5034e41722f6c8ef0bda178c9374fe99932349467a80af16a93a7674e825498c742ac6314bbd8cce4e7215bc2b71fd22ef2288c1570a2242a63eb90a88a2b08f441a8d570a261f5c28a50af8c4a1aba855d26920ba119c93b4e1f8c4a4c4a6b4cd691c3d105e20b8436a1531f7c3f38a72975b4fac1284417882e12aa090c1212e110eee1dd97d295e702c4078465397222f0457986531759429e23391348ba7174c22750a38fbe1f9c3f58a72a1430f0c2559289186f192c2478c3683fb344c0fe8d209c7f5a84c1f84d4987b30f468f8c0d1c7e347284ed5e91f91426e233847324f526b663d8bfb166e26b465e509998f655145d2508397de522c64541c1838216225bed3751f9611d479e4a7ba10629ea2a5c7790a950f262bc83c9042a2bba5bccb79069e0d245be504d965e157c57750278ede154a2cac595209a409a84bc73128f5) (ReplayFast.packedGroup 6 0x51c6e5861304961b7a309c5891ad22e0c90743c18276037c18a86ad05e20bd41e081170046050c0a38dcb0dea19cc33d8a2f04961cc484b93c1049e184cad7870b279e134c0188ebf27da4e7c68f8c97056e514237ad7ff0b1235a45c1910f04ee4322125c6730cf6092c51746dfab5e5c92356c1471b961ab406f84b12e491ab60a383c68ca70854a4245f981622db2283c7d72d7d108621b849708410fae82e900104f23d121b5c4dd0a0d04ee1f58e772c4e089432983bd26de35b4a8f8053027617e421886210e720daa329c0df063a008c1f596272ffe037c32987dd0d5a021404087d50cb6051c09a803125161b7c50b85b5013a16842a446df892e2e0c50c8b4d1fd233cc6658c9728ce31a2356c1770d5a53e46e546ad844a125c2484653a766125c1f597ff044a037c73b962700460c74afb96910286051c09a8587092202044218a170b6a1e6451b82a8892340f40bc43eb901a4dac40680df033e4edc3d2856d0ce619ec1f580df00460c7418a8143026a600c3298491086a058c35096fd15511a86aab839e892308940bc96291c8a280c0aa8153217e5c0424886da8ca704d40a1822500460f0c42f8511217e1a6c5018d090ca60a54167469b8046020442185b522a600c2329c17902a61242320c34f069a2c421f5c431282e05da0a5c35b01bd04ee02985f92f7a052c06f83a102750356aee80d48277014c2fc80df2d2235b4028813b2c825e9c1f596b108950faeb488d6d00a20fac225413b80a617e4bde80df2d2235b402883bd02763aa4326867d07b60fac6429643089517b6b658aed163a0e0c57d4449990202c45cd438dab322e32163c6410bda2e6a0f0cde32562273c06341ab809e0b1c22581f903e2075cb2040df86be06aa00ec67d2c4e39dc51380df003906ae02984310356112402985f906a60ebcb128e6d1d26606cbff864903c25f7401185f92706236ca3e98192fba17e416382250c4205cc39c815106d61ab20d5c0530862014c217816106a6014c81581e1047a355c224831b0356019c9d49557066e184cb1389930e161bd20d5c353047a355c01181ab054a51f46f695eb059506ae02985f90552193433e819f0f0a0d4c41a802308024e0c255847d0c8e590c9868571257228bc5e295cd0bfe015412683632b5e06ac56e838d115a22c4410885d081e04ac8454647906a4a2486346418aae158465445ed8aaa2e4a0f0c35303c114e6112817283c3014c2fc8403009600540f0962704ae0582276c2250c41078602985f90806012c00a844903c2351c0b041e18bf20ebc0f08403002a006418d82fd0b92095c0258160899360a4c1e4493884637da225c023084642742554449828e372c02943dd858209421a2c4fb1f490b1e21189b2858b3e743a18f9880c304644bf405380a610d403041318bda23bc89185df223d0186a91806081e3008c1578a371121035e0118031055e0b1a030c0d70c8e1fbc3f087d90fce014c043802307ba03c41a396271cee59d403081312bca51e40b6816702de0204042950d276613dc764849325fa08245089841089504c603080d70fb2014c043802307ba059c0b78081010a4ecc850406181e2035c32396751de603c406b86472cea589c0298087004605b40b3816f0102021409886a100c2112476441318fde125c2498209142214e2030c3dd00a6035c3f3950d010a02040b7816702da03c4b5885db0c8e59d473b87ef0fb2021c01182b52142112409892fb09e615ac7319671020659042cc8345058a04bcc1b8061093d04c602980f1010e035cb58816d010a11242ed8131054a3bec16380c70206066c2588e910baa0a2c833413180a603c404380d72d6205b40b3816f0102021401184490d3e176c03b865b068e132416382a902060e042768b531d223adc1fd8f850262233484680b11a3513b6ae2849e89931fbc1518295058a28540188d4f0b0d11263f087d906a614a2030ce39218a3f9c3a190eb24c24124030925683271b7c2864149ab560944160859913e1035e1af80f12c4e014c043816d02ce05bc040808502920a8c011952306a60c3412b80d7025d05260298085010205bc0b3816d010e03c40c98053010203c4b13835304ae548c042816f02ce05b473b8087004604bcc1b95af093e55241648a2705260524bbb82a51d621122259c295058d064e18180232c4659d432682a9014e020c3588031018e2844c3084db024904be9c6914f025e0a2c874906721ca1d0cb7395cf1e0a4f2436390d521c2040c17e82ff178a266c154412f9d0e4732078c35f00a604bca2b808701e21fbc0b3816f010a41bc097958f00a6021c8a4914701e205bca23819f02da125ca2b878500ee0d1c0c995af0ca612cc7c24193825e4edc0298087228e03c40b7884107ba1f9ca868081010a067c154869d00461fbc15782c50fce19ec3d885a32dbe28044e3412f80a6021c01180f10fde1f9c1ee867b0956124c34f848d0d361a5c0b6816702de38ec04280812a1a0824ad78a171422571c36380f10fde19cc3c2865b068e112c37e86411aca13242a687b70326216c745812f211a38547d481072dce4692225c581089503c60298087075e03c4a2b958f0f0a01dc1a3849702da059c0b79149033e021442096690962194c7c284b3014e031c04186b0896730543a7908c81e3014c043802307ba)) (q (ReplayFast.packedGroup 6 0x19c42fb86c10d721264218842b022e035c5dd95d50b120efcad58985016a2e0c26240d78ce2008c2fb86b90d8236d408b816702de0d4c18187010236035c1df97c71bf20fc40728d6481af13bc338811702ce05bc1a980230262382c3f5906f055203c406b8103098e02d46319175051617849e4907482631ae4aab85d102920644878411b8b0a136cbec86b513e21f7c3f295570ded0356251809b0606035408d8a6903160a94519411b81aa026c2fb80230d821ae408d813118de029ca97808306be2eea098c09b0bee035401186710932045c08d857f2c420d7c57395d50a95046e36086710e1a1c04502811b275e375a08dc8db0ae610dc3c198190c21035604d811b077e008c31f8a0501aa0d7c57340d58046046c1df809b0c7e281418186b907e25f1c386835b27824e0c1bb82a50b0a02d450d90ef18820b2c57a851715f102d606a80b5174a2f5c2aa8bcc8237026c2fb86c10d720d7c08d89431775046e3388499022e026c0118701270628149e081610ba2299c46d84df0a89045e98f9150813707d404d86790275026e15b80850102046c18a831d022e08e42d680851086026c34d411b856e0204042802302de05b40b3831b0236209c17b82990551046e15b816d063605bc1a98081010a0d0c4e484a30046573408d862b08661adc50282fb006227c49e282f882370adc1a9816d063657340b78081010a0d0c4e484a30ce219dc0fa802306560f0c34a89f10236144406483ed03362854c2c80a70a9a10c403b813109e6106c8648b4b08c6421c25491be88c70b7413990cb192d106e6cd8b4b03fa1fe43c443ed8786059c0b6816f139241bc15482c1086213cc5c188b086570d4c0b6831b2b9a059c0b789c92aae10c4011812f09e65ee218bcdff28690be627997b91ad22e0c2c491c285e33cec2c442b78686128c15b42cb840e2c1215bc2b7063a0c541a1867700460c5c1df82f105f228144e9832b054a3dacb4d95eb05960772195c62b05520a4c20d81471b96299c0ee4317863a0c5408b8677028e050c6e583170c561af435b896e862f07745478a6704924af215bc34300460c5c1df8353056e0a943bd8a050c560cac1bac16b009a059409f906e8657008ca3e83ed2bd60b2c0b042b7862e0d0c01182a9286e0cac1808147027e5f1c76685891b960adc35f846286570aa418d82f9140a18ac0b0831b05f219dc4e986c1077e0c6c4e583750a5a281218bc34306a60c5c195816b009a059409f894320dd0cae152802306366064a3e832b07db08648a5432bac8257ac17e82cb0dc21b741f68160862f0d4c1a18347062e051c6e586bf151d0c5e1a189c90ce219dc0fa802306364e0cc0c947d2b9a28cc4f98511065616245a58b83062d0cae1a1867713e60c6cae682a903ea008c27884f30b0a270419584990c564ad42a549c18552458495d8de92c561f543f080270db50cae172823d0d821ae47e3820b14420cac56e89c101d63d9a195ca4f170a58f428b859f124e24bc45088bf0656603c6174a218bda37ba50dd0ef01d650021a2c345204128067a382731e6503ae138827f01d6400a4f9c31b2b9a15342788d688837057c20d49e585ba0b4c6aa8bea92ff04a492343459e6e407480a90190d9a0d121b9c17f06e5174611e8d570ce21b0435c89cb140a1e0c2964463a1de17442318273215525be18a81dd2c26203c36d477f97aa2f6c2ae8d408ef3050410c8a9a862f0c5c8e141a18aba355428b81a117951bde1d3861b0ef113168f79245247212848b7444f8b0a13146cb4317862e3f021a1c1f502750c5e075903483eb008c0fa83ef062e19cc33d88090dee25ba18bc9f30be218b473b83e92d6207d4217843500a60c5cad2872d0972077218bd5bd085e17c43168e7707d2572c22780230f4a12ac4bf81f903e207fc07080dd18d61dfc1a189e5062d27ce37b875c83eb008c0fa83ef8cee19c41f7499d84e609fc7a641f583ea1bde6a280de83eb008c37b86730cf607d237bc31d133a5e0437b43418e5a554c1a0802721e11bde3ae8abd00461d6418a81171cee18b42f8802307d21bdc2558f6f0552013453a499d80461d644ce49dd858228da3acc6770ce218d43948758938f10d40bb499d933a24d440980230eba17c4ad2872d003a312c4d9c43503b9267618e85892c4e39dc0e6875d0be20fa41544991965a2c6c5b48b0d15f21da44c8499b970a140c6aa49938a2e32e237bc64b0dee572a4c5cfeb135925be394875f0c5a25ba4bfc4291d8923be5ca854f1725236e272961891633ca4b824417878248ca1bfd5eb082d03561bf80d4915b08d488b47518afa1d42448ce351d750f7603583dc90b738d45134239847226721f4c237147106ce1f481b283331dd46ae407582da01d207fc0ff033103662c880d8909b19446c541bd837a2a82413c2391335203e11c89dc8f8738d43e1406d8f0201b23d6c10d14411e9e53b956a89af075c0c3818d09ad1e66c0c87988f4b008c4f98f6e8f334e0c21b862115611d5620a92888277052cb4d813a8e9f1e64398c9df25611b7e10c86de8dfb4f1406289968deb4f14b0646df94f64f1404289968d5b0214309c08100610f063eb90a28137026c154413baa4604ea17ad39f1786325c68f898b199504ee06f813b0639092e2ae8a1a827704ec35683c101be0c5417882f50046) (q (ReplayFast.packedGroup 6 0xa9a15bcf8309324ad499c82ac854f0bc42c28199158d0a6615992071c120c6a127d073267908e67e58fc508da3cf2105c60321b6178c8e642019926354463a40d7879a156c06b41fd884e117a0fad43113062cc20f0d435154a0b220d5c0b51ae106860a3813f0b11064e1e08193040102962c685910b2633e204dc01d075e029421a80a50d7e17c404d801d054e0a8c01195cb034205dc9f8814313f9068605286bf0be2026c73b95cb1ed61e92052c01d075e026c00e839f0342029415181ab044a589c9d494791d1e37fc3f392b0835700740d0808101360e7c05282a32c4e12aca198254814b00741d6809b003a029418386710cee008c5668311054605dc2188317175a0e7a052c0a5013619c433b8023003a0c14566813502860a8c35c90f10d42068604d832083172f543bf8ce8814b007404d84a300461d641ca83a10ce219e433b82a70546196c36086b9093205dc218842b062e36d418c808501020e0401185ad073e08f437c8bad1d3a0e9c74782f313d6285c3b1820b03e226f405297b91ad210e40fe8ebf2976420a04dc09b003a062c0d0830d0355068635f809b803a062c1d6809a831719e40c5409b803a0c3404d414b806205260408a9a8137026c0a5412f966e145c59a409b803a0c3401183ef013503466ad8fde813708e435c86c1094619c433b8347003a0a9c15183810cb6008c1858353013605bc0b38081010a10c42158db501a24d040978aa70ec607f46b4836d1b46440c649412f8046555cbdc812e81a3008c2c2979103322a9c294812f2b8a592a04dc01d06a60c2c1ca823909321ae436084a30ce219dc1a382a705460e0432d802328fa50d404d84231b6a05240b0823d18961d8c12781e113ca06844c5877f2c7a0b140fa8bc916e603445d941f581624c3c62741a19aaa07d46de868d0342264c65f41a183421dfa0f0c13103c2262c2b08b6283c3440c0f0424fa1de286c16589910a2e26320a4c6710d72008c33b86c1047200741ca830b05fe196c1538353054651f4a1a809b084636d424c84a3068e0e042a685850b12136420081490b72312c0b041498a424e0ca3e802313fa2ef40528de9024a082c0188763148e015411e8149049e0d1414c80b11c0224544d6429985322e546cf8bd685333654536424f85ba592c16980eb0bf228020a4d28313220524162807d106e23dc7d1827910a642444bb91dc82930524b25409bb032128c21b824f2682026a127c5850b125e4417881991b06408a11cc3a1003907d60fa8bff0a2e2fda0fac77f0ab6145c60b41f38abe07862ae8b3c8357037c1de85d283170ea43d980de82930b2c09d81491f9e13ec7ed414984e241dc89b9003025244a209dc27304fe34ca098caf515e2156c57d409b9ad25ee4877401d8136007433c8131229222b455141318046026c00e813102761ea43d086730bee2b3484b86d9167d04ee00e813101361ea43d080230dfe28bc09d85ad0b6504ee00e809b0f521e84625839f02630d7c00e809b0cf2014c47085f706061c4c37f952f0806005c025962b2706017206ac12503da05d2012c6fb152d0076098809b0bee009473b962707d2052409d82a9009a0c24b1196b101aa008c1a0801d04a607742d68842829354bc154413b804a026c2fb96b10cfa192409896231cee589c1f482a9014e020c21e80d502760aa418980232ea61b7c040808528f259041bc976305f904ee73b962707d2008c00e943314ba12aa098c09b01aa00940988149031613ac09d418b828e17dc380962707d20aa4b588023062613bc0c5821f018a1e9c26b81e1257a57320c5c5f70e02589c1f4870d2ffe062c6ff87c283170aa439f839e829304c404d85f7004a1c04b13870d2ffe5ac406a84e911b61684189839f101e3c82098c09b0bee0094380962707d21c34bff80d5004612aca19813104aa0e7a098c0e10832449206ac02500a6026c06a952f1cf90356012805301361c34bff8401061e17dc380962707d21394b5882a903c25f740d5843101aa087c9d787f081ab1cfc0b040258136035401281310c6a1af435b85ad20a504c601280d50ce2026c2fb802313521c5c5738d59029204c404094af04ae0e7a0a4cdcb0625009604d80d5004a238409dc43102ed045e12789ea804b008c04d80250c563582012c023013603540988701140a4f040a386df0bee274c33889a901020214251807707b21b9c32d84990626045c09d84ef2ce2048ca308a4913e21d8c0128149133607ca0a4c18b170a17b44f28cd5210a46c4301855d095100960a48025221e09bc8e1413b8ce2045c01189a907b21b9c32d854d09b616143be86b50ec605240f98025970a17b41e4813b0a060094224414983162e142f68a4f042a009428b814919ae02c45e541f3a19209dc13e90d882772e142f68a4f0a0604ea0a4c149031743ec66e91ae82932e142f68a4f004a58f428b8789019e33fa09dcc472c7a033c3c4413183ba08f46ab811b0c7e281208dc62b0c3210da078cca30aaa31ea06bc3cd0a9e32a206ac09b061e026c01180d50c561af435b8a050cba1b5c36a8701078607ec0f984a301ae1bd4c1380a71b25035e6ab81fb0b12151c05a8e1b04b639ca06ac09b060617dc01180d506be0214040816f02ce035c50893c530c200c40c2812481af035404080851392128c04d835f0606) (ReplayFast.packedGroup 6 0x5ec10d83d10be60434bfe86090b864ebc0fd43d1814e020a10dc3b302f603143e081cd021a02f44e181fb886a598a0ecc7d70d1105ee1d9817b0be20aca0e7c09b056505ee1d982b30a6205ec31b860b0c121414bfe842f07660f4400e81cf23fa57dc38541cf810e073a0bdd63b01360ecc086963b0ce61ca421783d1101214c410d875b101204343d887a102f607640fd85b28ba300747fe45cd8f561e8c38385b30c6d17160868a0d13a9170e3d587a30cba40ba298c3b3021a202c33c8a070f7e4f0cb8d85c510160ecc0868a070c6218ac2e885cf0d1e10d42e1831303ba584c2988339272a0a5c55345c3886a18d41d9810d140e18ac31885d10d1e173c2e2880b0b860d4c2e683a68ba30ecc08687710bb11736be58ada8b8b202c33c83b3021a281c3df81cd0565133e87f84652209056639c84cf02b1170e0fd8083014e28ca2c1c5910b1e333a2c0c4a50039155601e80371e6d152e40c94048a17142c104453fa20e1d24786433b86763f1a294c5a309ed01b6253806c8a4308f4aa4451181361b1226bc6cf020e28aa262c7f70cca5d9a0a6c68502991246a2188bd10a223cc78c80f288c708e4226c4bb04e23b6a148c63d052102de01f80b688933b7c5bf44278b06391a20fcefd1716368220dc7d918d90ea61d489b887e30ebc4f143ef8b323d4a1f6c56b097e28f42d287df267d0fa6253809a87c30c2c80843d18cf2014a072c06301c90f365938b2f162a2c84b5c8afc8733107c2894393a3563e2413c90d4871b0b1c1c6436da1220cf613c8f5085eb3fcc79b8279203906c610680b103610b1613c8eda8443189487241cf84363b440ec417d8aee1f020b2d02108e647420a0c63b073104f626c840282773e1c7b98fd51eb623147f241158012438207fc4f7139a26fc8a640fb9f06590a05fc63d2dd502ee02a80c3010e0e4c0438055017601540e780be817702ec70740c18fb21f843dd40bb826604f405d40bfa8fa3ab205dc055094e030c54e89ee81730544c1c407f867a1cd4a4b4055810e250c043805480eb1ddc40687ba80ab015403f822102f2055403a977103b901d624d80551ed64df40608177028601fc110817902a212442e689db13dd015605d842f017610c41ad849b01f602ec9c180b92f7a16fc05f85c10b7a372c21184a5061604341808127044207dc3f8811503f205f41a9835f1da20aac05389db00ea0154129829301fe04eca868e11170637ba09dc0b90442039c52f813b058a0bd209dc5210172129c6f78b830f82290c2a687f307de04ecac0814104e2214c2e18fd51fb63eb47e79309021e13ec41f895c828343d489b8f732252043c27d88771a1e323c9cf86931a1904ee139827f02763dd48a286a91a6d03ee05d80c128fa0c2c05c80c128fa03ec6e582b2818302e41108209293605440a980c113b6171420141138c3e1344a7441019db609c411c40bb894e0884043849b06be040405380fb017603041f0830b0226059408689db0412015424d84a700a60884043835f07c20c2c18780f902ca049c1ad8353094a02e407383d12da20fa4525836d02820f321b6c0f90f822e0c1b64141894e14140be805301f202e4073854d0b1205043d687f307da0db41f7d09918be4cb416f8b8c87db129c02980f90172039c1b68bbf2afa2f0416f8b9087d3021c54743d1810e0f4489343e195361734bfc87988203021c253805302010f469ca87da8203088408082b3061651f211ccd7904710cae2f482fa8573093c89641418a7e160207ccabf268d02fe050845c8173021c11080f902820cac05f80b91536375c0a882b90c42294c0bb85d7061a37f207cc08701f10f361348379079903e60a3897d010e03e21e6c26925ea436a1b6c36d06f20f261458f6686db3efc8df8271221103e61b680bb01f204340608221028e2a6a1ccc5e50cda4b6496740f9828e021c0bb814701f10de680d8039107103e61b680bb014e0ae4110808306f2059c07c8209061a0e549a08ae92e3a13ca1bcc3af061a0d7c110862105720db40538083018202ec25380fb02e62a6c9a08ae902a6175cbfc8379137a41021bcc5a107310ddeac591bb244e09cc882436d810e0caa1a2c05305590d0e5718ed686830d04822906108de41721a0c34124da11c493f434188ea11cc9344317a136418215cc0870656088415c817902a605444ed842f062d0cae110844d0573051c15c4317846a0582068cf7101a10b163b582f9058a1d0c97a90e485f70bec89f85e522810bee2f185df0bba450a17ccacf21ce177487242d5ab724c2215cc221010e05cc0a98151094e0d7c1ad82f913b65fe416a82b885f3021cb5e42f7ac6a2e62179c59d07a2157447742f18d4a4b6a165d03b16c10a6e14d82aa8533281cb9f406d80da0c04185809b05310ade0b78167008e41ba153cb39266a3da412d8f7e8333450c87b95cf20f101b6279809b00460a9c1a9806d04320eb4b3680bd0636031454d8081178901b61a9835f054e128c27b84f300da0ebc17885852aee066425f82b7086a1aec3618adb30320e9a15bc09b004628c45478081055e0214018406d86a60a9c24c84a309e613dc04d831b0566573443283e105361614547862b0c6201b2153c09b056e128c27b82ad0556029c1d783ad180a020c1538353151e26540b7816701260822153c62b0c62)))) (q (q (ReplayFast.packedGroup 6 0x3646be8d7b06ce04ea1c5ceeb1dd2467c95686871189036603e8411081e11fca7280d9076e0e2a2c5d64710fa2174900883b10ea01041f391c50542474c7cc8e7b2326016c095807d118a023c10683ba8a3b25dc0144493887e124c2188f5a892710fcb188028887f16b421880bb06ea0c821eac0290e6611a4232926908623f7c13891de80531ccc234802922750bae08386cf1afd00a639984650052447a119c1092bfe4b52014c02908623dca014c73308da400c6f5865b00ee00a427385ad039a4b34211912901760dd43ae853f04663914a868589075e0762119d39d05d644da014c73320ee00a42119128827b0f54b20402988da400c6f5813d228201dc2e085db0e6a44dc26c82330d9e00a487a423380ee45040bb834700b600d431d83e70a3a1d0401490f50466041c9a2931510ae21744108873103e25943038605087e1bcc20687870b1500a60bb804f0246134cb508493005202ec04b97cb018d147637884d309f2241428e46f1a1ea1bc408395fe827b11b4801804f027a108c89b91290e6b042401a84fb1c8604b202ac1570d620152399cd1122621ccc2188fd48e6709c48eb473190fa010442246d5901a1b52061c15101850e66399839888930fcc22440dd81ba5d62329c06b13b9172e12b85c9046a16f439882508813085c05d8652836710240d94515846a14522cac10d0b29015602a85ca8e1738d43a746fba01a2d4a37cd0c11d211bde11b8e7e86f3179cb7b83788deb129404d46e1832e1e04b5746df8e0a393a36ec56b2e9d1b563ba969e8d83079492d46bd8abe556c472925f124a196c14488632b520ab235cc0a70f1106d61d781b48d6f0894aa146b5809a072c83742f59e8e0bd413890028d4b03d49f181ae8d431a8440287fb19cd1a8663e87f7190119669c5902d0cb11356ae985350b9e1d1c26a8ddb0b311a2683d909504e209cc344469b8d3610c47ae469ba16e09e483d46899eba10d485b467d80b6208cae04677847a355caf5806b00de2732338c1cd0f8119262d688428c5f02ecad745ad928605b42d646138a2256ba2dbc12b27ee56da2c0c0bb004644620bac35f02e90e0e10c80bb004628ccabd86ad2705061e10c80bb0046075c0ed9383012a061c023861282eb05dc05d821902ea008c04289c306fb0eb49e2436581be0aca1a5c0bb0046165c501433f8c7a4bac96f433ba97a1bca17ec20906fa0cec1d342cf860a0cfa15dcec316bd05f60bc82cf07060aec0be9398859f1924624838105fa4e64167835f1ff90b3e1c0864918920bf49cc835f021a0b3a17ecc4501762c5c17e8c5f05c620143248c490702026c1b289610e420d2c45488b912d61604a72874b18ae1b9c24b87c11ebe42622c0c2fd1cad0d9639d82fd1cb631141a78c4501762c5c17e8c5f29ca315c24b96a32132145c62d42fd85fa0e043248c490cf2279c389905485fb0e043248c490cf2278a167c67b0ce63c4a0bcc17901762bc20bccb8d02f2317c1b29399059e2e9417e864918920e042c081b51746163c5c0876f0b6e258417183b506a6256c06c8ba08b6f20141da834b0e4253ac4544581971a05e462f836527320b3c5d282fd05c6084c32d834f28850d96073809b171a039c0bc8c5f05c616043248c4907020d947fe45818c923124383838101365cdc0ec89ed0a9a1d5c1a38d95213105e63248c490cf20e044f186491892202c33c83810b021efc0bc82b28b0319246248381021a281a2bbc10d0e0e2b621b2cb8d01ce18741a3864918920e0404d836518be53945ce849721321714167436581ce026c5c682dd042618741a3864918920e04317939910020f4c45c88bd06a625ac4958b7b0e421d2c37384a30f8242642a6859e85fb1a1416bc49717390b3e9cc80bb15e20b8c3248c4907020d3c34985171b2a2e745d0854d01365404a9b42bb8c9231241c0810d0e0e0aec4ea93c31e3a19ec339872910660d5406f8eed078636c46ab42bb8c9231243ef8381021a0aea0bec17d070204343248c4913ee202c33c86c5140e1eec3898c7482fb31d43248c490e260e040be80bb013612ac0ec95372c9105f62c0817c82f315340538b8d01762bc40bc8213068e0b746ca8ba50946317c45488bd10a203cc24b80cf173905e65c686491892029c57882cf16de394c0bc82d7175229e44b042cf878659043248c49070204341b2857720fa0c7418987110f461bfc3d58a2905fa0e9c5548339052e0b3a2bbd6412bd619246248017012e15dc5d488090e0e0f0c49a96e90b6e1fa22bbcaf1171a0b743248c490a9a0d3c6ca8ba50aee41521b2caf12c8257ac5c6864918920e0408684351446026c21589bb02f64a249cc84a3173a0d3c72d94e518bd05e65c680a715e2394c42788bb1252084c2a688010b3e0d945d2834b0b46309c4b0815514e2210c0bc46498c9259545c646498712397a31fd0a90a1918661aa97708bf343e48d685f904e648322fcc5f9086a3eba2fcd1ad04e243e22f8c0bb0135175e960812a8ba7021c04d45318fc65dc210dc48b086d07ee0608ab482f74a2482f84aa82670b0415540c382663a9200ec3b3021a00740438a0e803b0ecc00e40a3876605ec061801d076605ec0fd85310186031410d9457039a106c38381390be618dc30693cf061212ac0868a75092a028c15541fb84361c1c1d98531085e) (q (ReplayFast.packedGroup 6 0x479c6f582f48023439403191cd08623e6401b809b23ca108c8e990910256477c1c5865f23ba00448d58367179d04ae03191cd01364794000847505ea149cbd3406380c6047e04d91e480c7180c000847308de40748ef86770132197c6db90910a6a3c148ee40018176026c03180010559018e03180bb01360004155406382c210c4029816101760e7c4d7804708ee059c13180230df2082c095819b023e175403182be8257014c0b0839f01760ada000c2630546000409582a12de504ae0298205083e05841cf80010e860a8c023847702ce05bc13180bb054a3b543c886ef12ca2174157812a80030a8c13182d51162000415291e485ab0a84151400188ee098c87280410546081420f80bb047621f443d887910ba232c49c89450256124c16a819b2f4e0002151c161073e11dc102841f02da098c37d847f21ca147415182ff1162069c2eb890e8a3b098c23f90e50df611dc8f285570a3911fe23b86fb0076081420f82630e86177c2f8855708fe435474495b68aaf22541cf42a385460c6a28ed6cf235511fe13089b0883f098c8748a8323cd0abe0cd906e840b11dc157804104090abe029816104c60e7c872851d08fe0abc2f882b302c2011c23b80bb004602040188103083e4f2437c451d8176177404d90e6840b02ec131851d0136081228ec16125c221f44658431092736b437c447f861a0e7a23bc161073e05b41318d05212111660a393bc84cf02ec0118c2c84c702ec20f809b08ee11fc35182631de2127a131c05304c6058420f86f904ce05b483f80bb01361c0c4d7845888ff014c1318161083e1be4133816d20fe02ec04d8703010a02040b3816f004611fc4d7803102063a84837447f88ee098c0b0841f0176026c8c486f902ce05bc0b684491de253dcb25863b2302036caec447786b6098a133c26304ce107e218816084cf014c0b08267083e09cc7f889af02da419437c85e108b3011c05d8023010200c408185d503365ada20fc0a7010617c4133827304fa058421590bd2312430c35485dd0c02107c86687430c4e24fc49c8e4105fe42ea20fc26704e609f418690bc878741ac1e1908687a3179c232888512e10f0e1e1827321490f0e1e184351ea90f0e8358271210d0efe63a8c990cca32520efc55703bd0ef6029804f20dd09ae90396b7056508162f485e323c9042e1f3808d0215073e25284a32b5d014e02980bb039e1fbc3ee83c3077a184a0e7cd571bea098473c805380a610cc4a140838176073a029cd57040a020c029826b1cb1014e20f84a700a60f441df441f840a18743f787dd07a20efc2888052877f020c7028d9108fd08161e88205039e1164041c3bf0786020c0538205077a592a1dfc083014e081404d8e05077e0f0cb61841e88b3116424980831c0a029c6c886bf08ed124e702847fabd237d223bce0508e2119c7398e6b0f6e2222102c087040911666ab8e7904b63882220c60f203d10fe63283228823122c98f41c780da12aa07fc1c7013214d4ae984d50e8e173c07f42eb806a0baa1eacbf105a62cba16ac7910bca110215fc103006108b634382be80971ff44bc403d8b9252bc12b401181b2004401e90b304ea0c0491140118022012c34d8275060248a2025c01105ea1b34b1883050602504c23b82d5143100f626c8fa680230bd42f483d501b22384c10801900963d4c0088307045a104421f803d12fd10fe08482750606488a01ec2f50bd22384c10804b01b200647a98011060e08b401e841184ea0c0c84f403d807a069c9619412845b3d6c7ed8fc302123a52008c0d9304200647a9804b11c20f5417a8011045a3d6c7ed81070da2504c43a84fb188508b61ea805b05ea004406c982100323d4c470803d0bd208b41f284112166041ca09983325e91046094963087ab108c2188fcf225209c48e9438b8cea13642018017003238921b3c5e92bc50d8e20985b125cd0366399846508da036482282f588620bd206cc73308ca00040148047057100a639984650052000406c926f07aa0d8c07e83670c9242b21b3c65b0bd20d9c155804125c221f442e83072bfa47d21b3c0fd0046381404b886520fa066c0df81c7215a0194020803125c2040c961436380521ccc2328001260e473206cc73308ca00a41ea800101b20ae407e90ad06ce1b34367926323ea0e2c43296b7233a0224b23887525520a441b195cd06a6485c13791cc8717048c07e80231c0a06fc0e381d100ca4f14018436780820d9c0e88f1524610d9e0208865233a231452d82b50bfe4734b49947922ed0366399846500020364014413b81fa192206cce05017619241ba8fc904ea485a000c3d51bd600a4000843110a500062188493005217a41ea873308da18ec211851d2c8e21e44a280d90cd202ec00040d9ac8e21f4485863b0f0a1e4409d8fdb1f86036426c81d10b12167428f40d98f223f0c3c3878d2c8e21f442e920110ea225c02087450e7a1ba406c8a5a827709c42c540d99f9e35f46bd80d90c0a181c49b88a51d550006399846d00520f5424984230002591c43e885d10f624e432d86650dde11643a2804f0256066c063920704e203667d682ff1f750006b238879128a21ec49c843f009e37ac31d858b0f224c24bbf85b10d961b24b23887b12721bbc3a08745115e21f441d885d10ea208402080010256066c06380970716) (ReplayFast.packedGroup 6 0x5e4a07fc0ff086709c474240ff9b0a03fc6d984331db211cc269443388663cac1398e8481ff03fc2188ed881ff011c07e802307e6111c781809906fe134c2378f2320fa03fc3448f17128e21d447b978889a702cc74244478b26163c31d8465088e233c4618e368997126c04d44b1810a02044f48996881f43f42399104870716fc2e7864d0c0628720a9c3ad02a5052600a801f0291098e10c80bb00464f1454d4153843204fc1be8153010a02ec01183831386061c3278a7104c60f741e2c4350001098e05d82628417084ca3a4189946606241c141d3827e054eb318153270608641d6858103a505360ab8f2d2651045e24b842908561e62057c0bb096101e6057835f029a303c0578d4517ce201405d961b013601e4000875d047a01cc0af83c50692132c5ee808528f24f941058116878b302405d8b03015e35145f3821307a646cc45c84fb114246dcaca84d3078901e605d8b03015e35145f38213029a586c04d8c0f0c3a10d4214842f099653942418f8b237646cc8d8868300f201ec20785e70cd5132e057834917ba1cb49f2928f17a2533c1728b7117c2109c60943c5a7ca2f720d7cc4b000105360578635094630340a68c1317ea02ec58182150ff2156c2cf892f117e02bc408984917ce06bc3af872d2f7224b45ee41af868e5ee4194414d815e18d405d8003013618a2057c0af2a462f9a057c0af029a128c606414d81760f1436280af18225ee45fa83291b2a304c2ae854f0a2e202c5b88c0b1812132c9e0866f262d02be05d95232c362f9c608809b035e02bc606814d18061ad46ca85170a9a2fd4604855b2a6e304c1d99500829b303c0578c0d2a462f9c3498c10815f06bc05d8b032a462f9c109961b181e515c6098bf50cca125c60180cf0d0a05340579637068e0e04053841e835f303c05d86c516e2026c6088625035e1b2c60941af81762c0c607952317ce539460188a9117a24ac0d7854d282a125c60641af81762c0c607952317ce539460188a91176255445c896b2c3630443fe93b7181a06bc28b87cf18121d2ca9b86db8dce4f2a365d52317ce303c05d8b0329622fd2362d52317ce1ad61a78c108d63187400046a9a07e02ca34dc7f72b2501560bf836e80a7014c02a469980a626ba26ac05309a903fe02980fe8cef014c4d5467580a61ad217ec05305f90d2e029834a8cd3014c4b6450b80a6142a333c0530f15170e02985c28b9b014c2e6463f80a618fa298c0530a610fbe02983ee86eb014c1ba465d80a641ba1b5c05306d5070602981c08a6f014c29b464f80a62732313c0532061185602990088c27014c574461180a6193a303c0531489181602989d68c07014c426460180a629ca2ffc0531395177e0298aae8bb7014c3f1400780a6001a2ebc0530c211756029874c8b6b014c36d45b380a61ac22d6c0530ccd166e029865c8b33014c6a7459780a623f22c5c0530b6915a602985b28aaf014c2cd454b80a61662299c0530b2d019602980648a3b014c2b4448180a6120221ec05308790e9e02983a68413014c1044511aabe12fcb8644b380a606ec4f481c3000d127e68b8d25192a26245e0449380a60b0c30a44918176524a23fc47f012e02eca498490846f014c11b900a892311fc56480bb2d1d11fe04b8237018a04fc4cb429f80a61e2c14f42e384260b8c34280cf092222a220fc13f0509045e30b811687531ab419042b780a60ada097c017025d0e7e106820f06cf02ec58f42d58dfe1c442ec42bf874644e2131c09b05550786293966c828b014c10c89a2825f009c25940b3816602eca91849e82570a4c15540b3b09207840a283530166098c16e84a709461f5c0958695057e54340974263894e128cc2987d702561a540598263057e5434b2242bf885620d4069426386a605120f0c4a7013607820a2c4a7094602cc13182bf028a10ac6fb812e828b0afc13184a7094602cc095812f16664f640a242bf857e098c25384a3016604ac097809b03c23dac3eb92bb106a543215fc263094e128c059842b025e543404d87d703c1098e25384a301661cec16e82bf013607843eb82d50856098a16ac4a7013607843eb84a301661cec0958e012a1a3dac41a92ba857f0b7425384a301661cec09598551c0237dc9ec842b028b09240a28176855f157c29941e182561a54362843501a604ac34a86c5085218ac31881e10946129c059873b1c020b7409741e18d2a38d46fb8fef03c20a5c1e042278d2a034a059c227016618d416a8226854b355463d4227816604ac11380a3055e129c34a867916760b7463f83a906a25dc4af587d2844f089c0958b3b05c20b746728c7f094652fc9c98ce1175231846748a9515261a2a059c12b01660a9467482bf16760b8416e8ce518fe152c25194bf2726196c6708c6111ca2ea215fc2a5044f129c67282df044e31fa152c0bb057e04ac40886950a2102ce1528367101602ca1b3c2af05ab02ec15fcd45093d0a960958695054a0abe67282df05c231fcab78b3a854b04ac34c869d1c6a2b52095d52302550a8e40b86b684c75434700420b860e481a095d0812e21047e23795e880c74e9c7ad40118022036408f4011a1ca000411a8063239a026c8f284311f32004409590ef08ea0bd402780992f4e066c105876b0bae591a105c5fb0ef2100a095c42323a60e2c8ee89770252))) (q (ReplayFast.packedGroup 6 0x2ebc65c80b1168106f603e85930b1e16440de81d5092e15bc67b41d58b1e16442c68d29014a15d424d849919a234d404d97b51a6106f603e85671d9608740ed85930b22129424b821f013632e40de81d48da315bc0c6821f03a91b2e18687ec843b15340ed838100e21f442c785910b1a34a466880a5031a11d424c849b03aa34c45ac821d1c4e327203ec56700f918fe31f87091cdd1936bcc8ee081d70c0c6e4407d88624a0c21784230c9a1b2c03e82791dd501f60c188d7107a016c03e80eb04f239ea365c42300ca3832326c42f086235f46a982731abd18a62118dd08c07108c215873d2f5e359a2fbc5f707d247fa2f5c8e11d79159e2b385630e9e158c73082711c0d159e2b18ecf1cc209cc703456391c200ca299d5d7030635f2038c03300e2362429988e11b3114ce2c8858d0a3624244648dad1b1912f62c8858d0a35043e368810f09790d8e36584970e6503fe2f083fa80e301c46cc80ff1a9210ac6ce84351b5208ee3148e70827316e42d083a681ff01c46cc85910b1a01946ce851b121223244c384291b5101c621884231a9201946ce4033806610bc07f8431084601c46be96531ad501c60328eeb04f23832032c5910b1a20940c1403380e200cc3af8064806708ec03880330be203fc2c7858d1b323b4c765878f0a663b0409c88751232159c0cd86430e9a373209cc0331b3203fc2f88ed300e23b2c2998ec10f1e08ec2c7858d06c6159c0cd86431b9a04e42b1896686c703fc2f88ed300ca247c43f86f2827303fc41085f11da601c476585331d821e3c03285930b1e163409c8ebd091613dc6778ced0daa33d209cc5930b22016c1b140658476008c03880330be203fc2c7858d027236647698ecb1ace1e3c2998ec106fe066c03285671b9a247c2b1c87f0e9914ce234938680cb163c2c6819b0376070c2b380651232233c47b86c52f3e289476341398dde08ec01180710be2158c78f8d770bd6377470e80450e7e3bd404c86430376070c09c85328bd701c407f804308563b9432684351e35158e2f880ff0ac6360471480450c0610d4793456381fe17ac2b146ef81fe17ac03880330be236bc6d3856388de158c48e88c907e908ee03886ef04761d6c2f887588eb700cc0438d488ddf1d6c038875f1b9a17c476980ff00e23b2c3c785e50dde259c43f85f11da603fc379d35b1c0d1bbe37986ef0d9e1d14bd4475f8ebe00e407f972b0c06230c4648821123a060c3b18ee508523c6a3b1c46f0ac51d7e2f88e8104e238a23acc0fd1abe1d64059475b824e01c42c9858d09ee129424d8cee8eb335dc2378d80847700cc6cc80fd1acd01c60388e0701fe01c411d8dcd0b221634b23887d1216146a362c099012e1b1211dc071047602ec32483750eaf359c70382751d451d3e21a8d668e9b591c7034071817601c23a0c03900863532038c0ff0e8217c43a68d8100e211940598d5e80e303fc2f586b50e821d346b5823b0b2616346b7865f0916104499c85c71f0601c429c8cee8e9b16442c688312e551ad62c985910b1a146c48189091042232435a474181fe10d4215828b1c1a594c711423b806608ec6cc473f888e23644b9423b8066363401980450be236bc07f873f1a9208ecb95473f806603fc0228603086a36a239ac58d0e6a1cca11dc8cd10fe08ea39ac497198d1c0e66684bf19ad1bee3658cc68df3164c2c680a5097e33ba365c58f0b22163466884bf19b11a4e2c8858d19a116be23684731d81023604685930b1e11acbc38692806717c401985af1da600fc37d8eef0be203fc3018e2b1e4e230c21a88210e6916be2f8842f08623c9c6c082791c5100ce07f85930b2216340198423085e10c436585af0e86146448189071042233c48d95d71c5a1c0c37c45af8b2616447758d7d00b6103446a88d3123a237471685af0e0711d42b146cb8b26164438188d50e7e1b2c775473f8b2216343a195d70a325e5c77047038b22163441589092f3e14643a18f0a8df33b741c58ee48b5f16bcbd98f1a8b5f0e2c77c82791c2500ce07f85e50b2616443818435085216bc6b38ebd00b6103446b887f00664b8470345af8e0610a407f85e50b1e163401f86f908e6134c4af88c9123a16bc76e87330ac6125c772853519b116be01f84d3118e2514461882101fe17944af84730df21c0c21a85930b2210342058183001616bc6b780b71d324bbc0cd87851aee1ccc24b97e68e0703fc2f285930b1e16442c687031d9e00fc37c86fb08e6134c4af8eeb1186231c77c8821128a102c2d792ef1e3614d4399849719b11c0e07f870301fe16442c697af1ace10ac75e95d70e8625ec46a473d884610a4767473583063602399c5930b1e164465c8cbb097e32da37dc6f901fe17ac4af803f0be2164c2c784291c561ccc4648f271df22474239856309161bec78d473381fe1c0e01f86028df714d465d46f981fe00fcbd085f11e1e134c46188210de23b8421486031e151bc6aeb81830dd33c2c21a8d728d97103402d8d7c8d8b3934bd68ec08d6b258c20646038b22163430146938b1e1634235978a8cdf0f04aba464d9c5618a697695d68c073fd471544f585ba0b4c5f54433af12042427a40ff81fe3cbc21985d31b0910ce21986031e5510ce717843508663612301c2791c5d03fe07f8e2e89a7179c70b41838b2616440c1444788ca) (q (ReplayFast.packedGroup 6 0x242401985910b1a146401f805b1b9a37142178de10e9203aa02dc03309d60c24746403f806600fc18488e11d1900fe005803311be3732002c5930b1e164401f84b7096a0014052403f8b26164447c882b11a22324205840d0b4e258a005c00b034e039c038807d007e164c2c7859100b612dc25a80a5801a16ac335840c80b701f40d380e700e200fc2c9859111f220ac46888c92cca102a005c1a701ce00cc02d80ab0016168c0c680a500fa3764032823b0dd1069e02d80ab0016168c2d080a500fa0fcc24585b90bae045a0c6c5350e8e0fba073c07d014a37440058071092e129404d8eef2f3211cc3998ee08157016c00585930b22125c252809b03b632dc399821f1971016e038805b03d202acbc788cf11860fdc03e40ab80b607a4052807d00e2163c2c68ef51baa06a42b2891d1181016e005805b0ada15ac2a6807d00e202ac233978f119e230c74b807100fa119c059800b007e00cc37387d10f9a164c39f8cb7199a38cc24e8cc88157002c02d856b00fa01c42c980ab1dfe11cc05bc497196d016e038807d00b6119c2398eff01571bd4005405b8016164c2c784971975002e2c7858d0016016c5e685931a0201c424d81a719b1016e05b85930b1a016c65e849b09322cdc66f80ab0a6a16342c88cd10b2632f420a928917f65a8c61c82e7111e3382055c5910b1a33442c98cbd082a53a202dc07100b602c403e84730016029401985910b1a02ec011818d16b2026c20a81d51bca3bbc228823b169e3c9c2f9866e80b7002c2c9858d1766016c24d8af480b701c403e858d00162e942398593176627842c88bc9016e029401f83e301ce02ac0ea809b082a14d46f28f0f1dde10cc11d805b1e4e10d46c0418d8b2616345d98cbd01622d1205bc0bb031a002c2c6809b03b602dc5d2418d801601c403e858d08e602cc5d2818d035239d20c6c0b3014a370205bc0a500e237940d48f1e80170294637818d0996163c2c6800b016e15f468a40b7af5616342c785911a5200cc2bf84db29d1002e0c68499093615340cd807d00e200cc37387d10f9a16442c685750016075466880b319be338c20a80b71dfe38cc2f0895e816f01c403e803f0b2616442f384d312be230c05b81bd1db9002e2ba8573031a12642a6819b014a01c403e803f0b261644245853503c6179c23984d31186208405b800b081a3744bc68ee083c7029403e80330dce1f443e687c90b1a3794777823b1a3a348435593650f2d06362c9858f0b1a34040f185930b1a32f42c78d01031a02940ed8aad07d212aa052c07d00e2029410d846708e617c477f421b848e086c2c68cc6848f091c10d80a5006616442c684e909c607a42a185450fbe07dcaaf8cd0848f163c2c6821b0b263404052849b03aa336210ed2a3021d086e03885930b1e02ec0a9849704362d0cbe88bb08437125c05d80a50066164c10d81d5196d086e27484e320b21ada0f4c07d00e2119c2388ef483ab01f4038846708e6026c77f40a58436125c10d81e900660c3c0ea9755014907562c9859119d5029605281d503b6086c2c985910c3e32e210dc0a503aa076c2c9858d197a122c24780a503aa076c03e83f30066087471e854108a216345458693006654342c583c10be6086a10ec48b014a07540ed94e90d2507a605281d503b600cc2c7858d09c6087410f81e90916143428787df03ee151c66c41e9814a07540ed803309c608740f4821f8b26163c10f848b197602361f687d70119087e28685070a1d08762c985910d26125c65c41d58066132c95a8311055102960528497006613a42c8858d1a1a02942458033048e53a2052c21d006613a412381d5014a4ad40ad87090da6586418882b083ab087c019807d00e2164c2c68cbd085211cc2fb81d4843f01f403885930dea10a40ea8473196d0756038807d007e3c3c74d8f27021e50a407f40a580e2164c2c7859119ee02942b781d4843b0c2401941e98b26163465e41db80fa01c423984711e3d06f6005979a834f02c45ae408d8faa144203ec07d03d2126c04d8ed300e201f42b381bd034e076c0f48499011a08742c7858d043e15cc2be8d3d0cca34ea10fc07100fa159c0de81a703b607a424c808d043a163c2c68d151a3a15d47ee421d8b1e163466c8573198d023603e81bd03d2105424d802303b601c42b381a71b9a00cc2c68ecb1ba64ec41cc850f0da6023476097b11da611d437d41e983b601c42b3807d037a069c2c9858d017632f42c685930b1e340425583e91da611d476581e38ae633ba0edc0710ace01f40de81a70b26163c24b84a328ae1bd476986d11a0632ec3328d06834f3734019859303b6125c25284a303c62e740d386cb1d65078e2c9858f03c62ec45da809b1da611d43328ecb0ada2ee20f1c0330b2606a40d380b11d963acc5a387b501365ed45a441db8066164c2c7858d03b634045d981a9034e3b2c75987b50b1212fcbcc8ec683b700cc37387cd03c607a43e4858d0936105475e81db166e02cc5d281a9034e3b2c75987b519c61e6c03292c483b7126c01184990066163c2c681db179a2f4c2658ed308ea16bc3328ecb091a114429d8bd70f561ed41d38e110c01076e24c849b006616340d481a701623b2c7598b5f0f6a132cbda8b62837b01c42c8858d037a07545e480a5093633440588b5883ab164c2c884a5092e) (ReplayFast.packedGroup 6 0xb5a0e6c49701762bc45d38347115222ec4aa80b31c622e720e1c0bb15e22e9c39582e7080a075411281c316de125c34380cd173a073424441d582ae02ec57882e7080a2e940ea97c31739075610988050166033c3428d8f1fda4c9c6ef88f50c3a22fc4549747068e1e546a58baa83870b9c202872b01762bc45d3822503862e746c781cd829a23d41a390b083875e0440982250e5e0b9c34f836b19b506fe0dd8b9d016651640dec805100e2e9c24e8ba48377084c05980cf10aa4e4441487c710922ea4476950305cd069e2518ba4832702c4067820a831b07b4114418989ea263207ac9231252229c427837103ca03d20c1c5cb000105ee3098e6282d718d41f4894a80bf0d7c32c805e82c31cb462541598e26071a08dc42302b210a4215816102360d4c7904159885605dc24c842b094e008c0ac81dd02d612cca49416ba7d2024c04b943502bd05662538374826316d418d412b8c0e1042089c4cf21f9043e2e7819281ff00dc7ab40fd8ece01c2078c13103e65ad45b140eb844a21c2073c9c707d227fc07581d901cd03ae1f4857713fe04342f986ff01ce54042e1860b06124f4439c83e9021a07743ef8147085a02040b494e915321344890850a81cf202c0868a07074d0386138826520c9037e09595ae81af11ac23a8fd6815714b412a4021804216d2001c2b50006277a052c2991a59028e09f8188800b0014178407d800a0eea038c005280501ae002953880d300144354065800a21b201fc005126500be0178ad321b500be02280412111007600e83b3056600741d982ab0176008c1d98219027e4f1406289c3003a0194051803f28ae00bc2e385cf0caa194414b8657156a4ff4034857d0f5606fc32783a700d600c40ac873704b20812035c0e1095501a61d985c7014602ec0118219027e4f144e189cf028a000403392af04a500be05d80230766086409f93c5018a270c00e803f0dfe1c442ec80690836273c0eb9859005e05146ba824d145901a605d8023007e1bfc38885d9003a2994b2180a30766086409f93c5018a270ca2b87ab0f46175c034830329fe05ec14f40698176008c1d98219027e1bf2032c707007d016e2ed8256807f0ec401f841f0762016c03289e703f5019633c805b81760eac06f83b1056600fe06280bb007e026c1d880a303f500fe1d583b100b600fc03280bb01be0aac05180bd0046270c32783dd0001019601f80bb07564c2c33c80de807f019400e803e80cb0ec4133405b876202ec011805b00ca0d4c18e8093076207344f483db00d62822032c04710b1016e05d8023003a02f4062930b138a193a01fc1cb0ce100cea6d898e801b035c078400b8662312a003c5f30b361762002c00700b601c40024007800e001402185910b1a20c407f4005800e001400580330c063af4027981f09be1932003c005001a001c3148dcc800f0034003816902d6158c3ab4007801a00fc00580bb0046019403481bb000e27a2034c00d0176002ca498065801600cc0498099012a165c184961502a601946f586c51d8e087474640658176164c2c785910b1a15145e38cf716ae34a424e85a51ada34ac4068c9b0b0652c4697403f800a17ac019400d801600cc00686d7007e138c9ce8065044a01f4005804d0066138c11286d7273a02ec011811900620c3c994834b00d2044a03ec093012a165a032c00b006602ec01181191c7a013403e830900ca07b40e1822306225f1c05280310132025c05588e3111a21fc4a38dfb1c06384c6d58df08157002c04b8099006616340558b85288a1ec415540ab9d725eb472540a5abd6002a03ec00b006602ec01181191c7a013453a86f880cb002c05d804d00ca02540dd80c680cb00cc27186d70b2e4e7201fc00d000a374401f84a509361be4bd5403f801a00cc03e8d4d01363794052854d09b6019401f40a5814a026c6f28497001a37742378732814b029404d8de4814b00146e897ab001a1be40028dd10b22163424584151baa1194668406593f62364223400d800a00346e8842b00c901f6002842b1ba10196006874100ca3762006c00d00e316442c688311b5901962c8858d00ca146a006c00d00b7016c71140658b1e1644481890911ee232461484b480b700142148e0c801b003402d80050856383202dc00d000a10ac1398e66801b00cc0068d731aa636b446188f7021e0c246b1400d8bc216442c6803910620fea002c005001a101421b80050016016c03280fd0c92378202dc00b01fa019402d807100fa372413e8dc080fb1924005407180660c3c6dc405b80b6575c46b887f0bc21e4a032c05b000a08ec711805b0bde1ad202dc00d000a3b3caeb88d5121212f2002c005001a10d42f88d811da6060c46b887f128e38a2002c435000900fe0058dd509aa3772002c00d007e016c00285e700ca11bc1fa88c310420d8c3784065800a00cc032874107f6230c41081831ae6136c6bb4065806613a42718f06807f003401f805b80ca359a01fc005007e01c46b9805b08de1cd2038c5e7007219ac0c1405b801635cc6bb84d51add00fe2c985910bce11942239795119e10344619270801b10c401985fb000a002c94284df00ca35ca002c005001a23e4468803f00ca359caeb84351d9d00fe00688f911a210bc2188532801b00142c9858f0b225e2408784b7096a00342d8841311aa))))) (q (q (q (ReplayFast.packedGroup 6 0x1a5425380230566481c1558297061217fc09f9492800f129c0118679101618ac4f382ab014a1a5414b8006814b007433c82b3094e279c0f880a50932056425398492f71029625380230be2029440587a30ad200743c28447094e008c35185f1061e0b5401784350c721474af5833704d2453c153825f1b9e439a223c5f11ca901fe03f955680e305fc3b48070870b1da41c243d3aca22bca197c28104da0cba1bfc20d01620dfa122c34f0c4a16ec1e987cf048903ae9be8f6b01d510ce2e085cf0b9244cc28a442da52251aa20fc7f90d825592113c13f14f504ce05d97b9044e02ba072c0bb0046270c04080e5028902f61a989ea8137104c24c80bb0136008c05e80c5138608640e98081086a284400083ad0265105e21a81d288270eb40514411827e0fd2206c0c90d723242205d6db04fe09cc7ba43f796fa0fda203c28b054d0ffeb5184aa87ef3d147808fe080c3009c03043f5875a061a131c08503a5052605d8023029108fe2ef8000839308fc57e4173827e08640b98263018a07220e5c2ab03960ab210bc217042a2cb21f7c6950fd1011601c80451ec105d609f8174856f1ff470f4087810e0ada178c44905e1082e402820a84371c1410d40ff808a03fa1f6c5c9089d0cfe118833e87cb0f9433e40058d4e00121edc3af0ba101fe0aa807e81c30384997437581760dd211ac2350b92095c2e786d915990f061d6864487770bd41a043b5817660da086c219075a04fc1be810c87674ad4be241b3895e06ca1d8c5f12cf50b5e1aa82d6875710bc1cd41f5816607d21cdc43106410e667248c4486ff199434d4371810e0dfa014c4310516021c15b80290136486413791ce86d30ad4a3b4029810e0adc1b48435005209bcaf4836b84ee4732014c435008e021c1bf827700510da6043837f008e5c8c059843504e600a200dc01b045508ee11d81dc80370a7c25d40158036005c00a8a9886c70ab495a86a8861318ac67e42f19dbe3fe401d906c85db02cc7c542d7875e3ff2166c7fb2f922402154c46f1f350a7e95a86570a6d0a6605991c4850b199c15842679212147a086c177021a0a14023899684cb1abc9f18af284b310242bc8b9484ab118427942539f564fc2123c11b086d08ee08794768273125c09c42298c1e3eaa10fc0032561087602180411e1102362b5808c843720244ba420b90021fec6a140ab81560002102c52714160b32099c209026617520fdc0d924fd07ce2b485d7086d073632081cc83e3013c063809b240907a655d82ec834343a4af491d0821f1b0c21a89c703d20fa40bc8695094e008c21486310c5610bc24c84a303ba07c414a82970bb2001c2d6810f26fa2b349aa8531002a0864063906910c206843b08dc683e3129ca1a82ad055607c40ff867483d310d434a8557094e008c318862b0bb20a5c7b5943483b70fa4a0241d7842a1a920eac3890dd5073659683491625070e2c2973f1bd104be09795d8837b08fc4c187cf065d06ee1298000834f03847a6825b1e9d018e4ce806282f3129c04d8635080d0196a948064807f06ec0bc8ba1007e145c0d341bb837605e45d0803f0e762e9c74f8517174a02ec57883df171a539416b41bb83762e340bc8ba1007e0f7c28b8ba483770d3c01f4179837606f4111835b265100fe01f835f175100fe0e181cd174e16745d480b303d22e340ea8ba1007e05e45bd8725069224b445c88b511424cc4aca930103b505e65d481cd174e070c0f48b8d01762bc40aa895302f239442a68b9f1a3207ac3868147198900fe5d481cd174e070c2ce81e9171a07545d080bb173a075c01f8b7a83af07345d38b9d0d0a070c57882150166053c3928349125a120c0eb88b904da1c5201fc15517521cb40e68ba70d0a070c2ce8b8d03aa2e841da80bb15e2200c05994cf12a62eac5c0839b0ed222f445a88f3007e14046c741e99a8a2ea20e6d8490399076e2908b6e839b073424c8b9c839b129c5788b8d175218d40e6807703d62e7a0e6cba9019e070c3cf83470399070e5d481c31749075e5788ba7100a02cc42a8b9c839b34645cf41c383860f7c5c641c385ae128c0e18ba1174e201405d8af1042602cc342976516f60d24b6e848310aa22e41368f10837f1a1494f41bb971a06ec9e08b8d037e2ea439581c32ec218d4baf81d711c20d640938f2108ed06fe5c6834f10021cec05d8af1042602cc1e988bd11e606fc202841503b62e746c78ba6837f02cc40080bb15e2084c1e988bb12aa22f449588b912d607345d293c10046055ca74950d0fce2e7c26183a3037e2e9ca0a854d016a078c30e843709be0ffc20093cb082e192c22541e38e321abc3a5865b0db506fe0a381d6837b02041e2842b207106ee0dd8347069e2ea44d281c2837702ec578808100ee06ec5ce9537082a1f9c81c80b301762bc410981bb173a06f41e988bd10a2055c0df892101922dbc5cf849520520e8cb2141d789462e940ab80b302ee05cc9c1834704462e346ca8b9f171a0d1c4e881d70fce0da40ed950c83af128c9e0815713a21534a6e81d70169076e0598ba9100202ec578821307a622f4479892b039a2e942028415173a033c0dd8489090a386403b867f087215345cf81472706076c6c380b483b701dc0bb93c113a2075e3028713101601b41ff87b8839b128c1a781cd1c8a01dc05d8af10376) (ReplayFast.packedGroup 6 0x30c15980bb018d030e05d80230432098c061814a80bb0c3c1fa8447061e01742f98753000e4f3c05d85f1061a0c0c0f886372ffa18249e082ab086a034c08e961080bb0c3c11487530be60c0c00393cf0be210d49c1830d0a0a5ff4159889100ba5cea114c43528f904f63ff874b1eb2167a08ec4ef2f8e29f408e813c838b453c134825f0389088e109820f15ed07fe06781e98d0a4c94a36415b85a62bba09cc5f11f7a0bb42178fb11b8611bc2328f391f723ed404c8eb5127610f40ad8139074e1b0c3d5881d044602ec0118ac082b717c417684291f6610bc6e18f391f7a3ec42378fb908ca3ed41668fb709f6056c75a8099127610f43698adb063e077419c81e91f3d056e2f882ed085e3ec46e18f391f7a11bc7dc84651f6a0b347db8eb5013224ec2148fb30be6056c3eb860b134e143c0fb81ef03fe08a47bd84a11f3e0c1c17e42cd89b6135211dc4a72bd608ea121d477037b02ecaf541b78e5a4e52029c22500a5064e1ce94fa81db1994033408ba6a61d2a015c02b01da343c0a783491a460d340c98d25036e02bc0a98bc1192a391c45c88a101762d4445a9331037a01e4aca82432a0a22dc4a688a7117a219c1b083890fea2adc166981d18ce1da404594bd13320ba49bd833e859b00ac1a48d23069a03b468781931a4a06dc05781531782325472388b91142565412188bd116602ec1b0838916a208345598d17093e51acb6982d7059a02c445141b787be03b468783490706348a076d52302a62f040c98d2501da34742af83491a4600ac1a68c95015e3652076c3491a46064c69287f502a62f0405d8b51044a0f7c64a80af06c20e2472388bd10ce0d645b581b703ca049c07680770c4100aea918c3f0692348c0c98d250fea054c5e08c95015e0d84015940d093e2a24633402b832634941b08153178232541c483491a460d3c0578c3f06a61fd405d8b51041a02c40158c67072a46ba015ce47116e253445a88a7117a219c1c48769084e0e14a5e802b184a4dec755889f25bd0d860a9844b1781064e1a48e3b192a02bc691815317820d3c0c98d1d06c636520c9c34f1002054c5e080bb16a2125c033819319e10d26033838f1a3a0d240a98bc1017615741b08c9528a236541c4834707b634921b0c38f1a3a0d240a98bc101762d441b08e3b0702107c692438f869202ec5a8815317820834bc084970a9a33c403380cf016203cc425884f10c622ec1c780e31a490e3e05d8b5102a62f0410688151c8e319c1c78c948897158403344498aba20ba1c1c5171a390d8e2ae806686b302c403343578f8a1f2c35943499a8a02ba16bc3832da6148ca5c426da0ce09e484840d181a243ba116ceab0725078e13c90de82f30d1c08641118e6e144a05bc54d279654da033c0b300ce05e405d8d45166631d4109822d198e078c0888807047a09b498189691172187445080b7199a0b5c61a93a92b2a4f0466142d781762ccc1ac872d2ebe0d5a136c0b3069230d4c15872d29a231642f882d705ca33340ba8427007d08b66a28c7501762cccbb28c35069202cc25184971dce33220bcc07700ce02cc05d8d45166631d410981110946125cbb28cc9196e30d434283492dba120c45c826d0d62228441a959505ce330a088c0671a8a31d46638111199a078c116836302f201cc216c43707d30d7c1d5436381762ccc1abccc92f0605d401f422d80ce078c0888ccd198e351463a80bb166618d43168cc91f565e0c52b803e83c7331c05d8b3300021ac4bb18635186a33249558aa300f1044603380e381760d7c1ed40b780ce0d7cc054067816602dc2518cc700ce10d421486bf309231d41b18d950a9a371c0ab950d14ae35a41d7950080cf02dc251800101c6019c21590391b8d038e000823d016e129c59980b3093232dc66584a3198e038cc248c7506c63654c0788b51b8e4cc40ab943114ae01e4bad8d68816f038c05b938518e902de05d8b3302223324741836329ca02da088c0b3199633243fe8e83198e02ec59984ab042a044463a83631b2a22a41228dc70a9a22e445d953712d6255485781e3176d04469c280e3845a02ec0718110845b205c253880b198e206463a8b330426332cc0788bd12561f5c3f9859f1b8e35a40ab8f2d024304fcbe541118fae31d41b180bb1666332474194e5196e0444666880d2a6e371a088ccc918ea0d8c05d8b331d06539465b8785092e2072071c0b3166633246a28ccb01c601e444782b7019a30d44a79331045a08f411183570221038e1ef84ab01c655241118dc718ca0ffc21993c102ae165c96986472752295c0904383885a391a1b1c34f19950a162a6838128a1071e00e8b908357174c040816902c62a642d9828482670e544db40a58e4e1b92003c353085e10d424c84a30d760fa4253984903a60c240d58007061a0ebc0e3858902660d8c15084b8800f0fa418481ab086a4e0c0e98353093210a425186bb0d8618d4318862b094e008c15992070556001c05285952c824ad49ca94e12c223b8c1c1831b29d21c8c0c280b515890c2618582d586ea0aca0d5c43503a60d4c21784990852128c35d86c30c6a18c431583e9094e008c9c182d50566481c1558007014a1654b2092b5272a5384b088ee307060c6ca748723030a06aa16ac30d075e0bfc0e38d690b12472c8d4908f2b9e478a052c6c30d7e)) (q (ReplayFast.packedGroup 6 0xe408f90df08ca024402bc973007e230c02b8379041a023c03e83d0823f574c2e7861100da60b201cd0db07c61b9c85c85f121ce179431e823121c21b3401c888b10de09044b890df025e13cc03c4039a1b63d84465803881c318742f890e70c7a15341a3823d28ee5974bb88283056a435418f88831d5622cc44e889911fe221c4b8828f051a437ca4180891b6e5f8429a90e0814b00dc043830b054212ac0de811f025a149c0d1819d1ea20384052826c83473cc41ae80a5859a02920cec0932c8e21d444b819d059a0294398915704be3e52052c5f5009e51dcb2e97711bc6092438587e1014a40aa0cec00103060c7c198822c825b06f41858087006e047c0ce85f1159e03fc43e885d005e0a2c15c82a7025a597408391a4833b0a2c844411f80ba37ac14582b8806f021c18582a1037a0e04127811f097e149c044819d061a17c401b81a304f2097c0d281ad2125069621780d883475d047cd40378be22b3c01f80371f2e3e6c7a88041034500de2f88acf006e097c0d290930346423a0d2cacf035a068c8c880d11ae247540d291e2835b47a48ca818523b245740d2c3691189068e9708875119e068c3c78559232e56d48ed41a3a5c221e44a292f1035a463a0cec5f121ce438c7b090cf20ce437c8698231006a0f9c234803f00ce068c0ce81a521d217943c783910cda14944a092a9119e015c148828f2c0e11f4734868d112622ac0fa822f06dd069601a90cf0462017426f800121ca10fc87090dd021213ec1f2411f8be200bc12d811f21ce433c86d846f0c7a00fc0338e99147613dc2af805d0442069208fc5f105160ae4153805d2cba13dc08f806684b7472c14590e2849f093c04381bd01a22b141a99770849f02cc04385f104b601740c2846f08d2093c25f832501b1096e1d080b3010e0a842f8830b2e6a096c25f842f030a0364234832584fe09cc7b6425b89ee02bc6b484cf286a205c192411f84b6047c16cd1cf0516439a08fc34905b2419c847811f21110d268e8846f23c50b6616c91cb2b9e46a216cc46f266a0ae48d29771063e0d22011c02305b1093601186ac8447008c12640bb8176088a296c0bb2d39056e05d815a8a4f02ecbed41ab804606aa10bc0bb042d01860118060839302ec0e44025804600921ffc0bb07fd07d605d81f484b302ec12c452381764fca0f8c0bb03e10816011820480bf008c02f41598176056206fc0bb01bd1486011911a831302ec0c44033804600ca113c023044d1476011863e8963008c258426b817609aa008c0bb0021051601181448753008c1d443bd81760ef21eac0bb07a9132605d84c886cb02ec1b242bb81760aea28cc02315310f6e05d83da879b02ec1e642cb81760b2a1f6c02307d903c605d80f08a2b02ec329451381761972288c0bb2d6d14360118a748a1702ec321429d81760a720e6c0bb0399141e05d904c8a0302ec2f6445b8046116a27ec0bb1d8513d6011860089df008c53f44eb8046265a103c0bb040d13a60118a9689c7008c54d44d98176197a26ac0230dd9134e05d8578899f02ecbdc44cb80462892261c0bb305112fe05d97a6897b008c50f44b780461ca225ac0bb130112ce05d9286895f008c34b44ab81765902253c0231385129605d899e8063008c01844a181762c6224fc0bb1629126e01185d8891f02ec583448d81762baa245c0bb161d121605d8afe890702ec57e447781762c22238c0bb1601119e05d8b2088c302ec5b0445181762d52227c0bb1645112e05d8b4a888302ec5ad443d81762caa219c0bb166d109e05d8b04883f02ec586441b81762c42207c0bb15dd0fd605d8af687e302ec57c43df81762bd21e4c0bb16c90e9e05d8b66871f02ec585438581762c921c1c0bb16510d8e05d8b2c86c302ec597435981762c9a1a6c0bb0955008e05d802286931b3c55c8eaa84eb46c486d82751f1d0cfe87482751f390ce69d08bec862f298c23a8dba85fb0bf414c8f6704e63e3217ec42f07923efa11dd3970176398c25541b7836e1102101c9231521058640885f12cbe4e2ca02816081cf020c061c339062e030c3da800705fa08ec10180e684770c5c003801d04750ce618b84a70046281cb7740ab8be25cfc05543178be20fc2061c5f1075e106c55a85f1075e129c01180c285fb001c08742f18bc6177488942ed8be256b20ebc1d71e910ba6217829908623d9c13f8adc853317c4926829905d210c47e1911104e2471214cc0bb206e0a64864843102e65e9a14cc5f1249a036414c42e9a46211cc14c409f812a027c15642d7842a54849c8410589de019a02bc057020a207a166c4d925390aa6058951884c71a0c9b04017804e005c516424d906a40e4219950d049a313212dcf9705523e3a01cc03907f508a6b0e8cb483af401413c9060838b437c13c8f92830b102cac0410181b24ada010c33100424de207dc1010be20accc1d82ad061a4ad407d8499015d040617880b30be2296476d827304b604041a982b3112a0c3407c89b510fa2174096810709fa3cd4a1680d9062d052e06682db14990476897913d08da400207fc0ff25c1034e2078ff6818f1a1c06681d68187281c696405d80ba17cc3a980070b9a141438b84e50c6e18340c2860906b60c0c9e780bb0186021406995af0389030e181830f00ba17cc3a980070b9a06142f8830d240e) (q (ReplayFast.packedGroup 6 0x32406e8c79014203d46409577024a0b947248c450f02072207ac84702fa602c1d78c7f0c4a0a6206ec2151006167c4948955124624342a9946b0f961db41ab92bf0c4619b2064c10b2be21a0495f40a18142049495c95a705ca0e6464040a1898e019a030c0dd18f5017e042808118fa01dc63d83670166059c02f816702de31ec63e880300ee0d9c10a8a5114aa02cc01f80610206032408286770b32063c63c82f3188a05f48f880e9149a052c3b780ad0152032ca9880f480c301840428c7d18f6093405086770a1a0d32050c07706ce02cc0ca82f3149a052c0678be518e610ac944406198fa31ec1b380b308720184082824d014204de04e8676820b00fc0b3816f18f631f44018077019219dc2cc818f18f2409c62240c998f60d9c05980c903f2293406ec54d054a0bcca52806680c3059c042808100ee017e0a280c9149a1534208401780922b2c0c68c7d00ee0d9c63d8215069a10ac00b81ef0432017c944849517ca5bf4c068c2a80bf00fc40183670872114c63c82f30aa6052c3b3876f17ca32044238c44802f10ac218834d00922b2c0c6843518fa01dc1b38c7b042a21c42cb8c2b301a2f9434f9289002e037422a93a90b92185c0fe8e01020a04345ec8584809305b402f804902c605a403b836718f60854059813718ee020424c8c731e5a10ac9c887370a1e018481c88491856132c9988be30cce0fbc5f24137827e00fc63d836700ee02cc10a849918e64e4442789292ab6320421a816d00ce31ec7bc851718fd017e21a813700be38043ae870d00cd04de09b806680bf10d463e816302d201dc63d85f1278209343338669039a31fc02f875c839b0d9c10a86252856031c639875517c907260cb8367072a379cb5794c117c9070e173842b09d906ee26a86de835b10540ab82be834b105469f4151819e077a062c1d10a9a04fc29080c50b0205440a280770819068e10d80668313062438396ed0be2076206ac15101a9039604280e4833b083415440c785b6031a0c3c13f030d06262f885c482bf04fc275415d8be22252029c15300a504e602e813880c30064030415b8be2417a097c0a5076904b62f8973e825717041f6411f8b8208d2006c7850019046e17090ae822317cc2e640e78a2e0e12047c4d30812023c12c40c3a65a079441740238d3a008a037c2e92211002e005835300de030c5d680c302b6047c2f880e70d220accad6811b0c35039e0dd80c382b6001c0054073aad24e52037c4310be2047c01cc2b3009e481c2538a5703e1002e00582d30016047c16880390c5e01bc073836080df043400582d1014a00e41b187850c5e04ac097820680db14b41594039823e0f5a005c0390016000201cc0391366002e08f815b00720f64052800b083e057c09584268073002c0ad85f1023e01b4b9f8001094601cc23b80b306a6312c1289557101601bc245855b0be2000424c82ab0566034428a80c30c9e00e2036c00702b5002e005800102b6044402e842f00da01e2088c00b000210d40ee800b825a056c052807300164e54a3b815d06a20b740888be88017056c2f8811f2e7e062440c939329ce0f64beb80ab03da002c347801f037a579a0c4c15b0be256b4039812d05ba0294a868be883073f8c2188100825b04b40ad98490311056ea91862e825b047c9b681ce823f0e8431784b5075a0e541d7812d02b60b745b683d517be047c4fc89f50d15056e09683af075a18bc052848d0906122c20f834f254a083c45e892b116601e40ad8183299606220c1c49d011a11c424789a10165056e052841f084e145c2518476825b0ebc1d680a505a20b4c1ea815b06c604b410384cf0306145c0c4418385a60b44317849d08ce0a8c0598a9f06b104be2678157014a11640a38189257a057c0bb8507039a106c21581c9074616148b3412d875a0b440ad839505a6127c1d783d50c5e133c09684d30d7a0622096c49d011a0f34059412b8a2e047e251818881c317c47d040a586be05ac6a280a50e1a02ba052c75d086a35140b581eb015d025601a82aa811f084c1ef407d8e26237c02e8353151e00740434059aa6e0d3202bc2bb09fa5b9201ac3ad006900de21190dc806b015c21783af07420a8401a80590c5e50cc2f8805700ba03e40598037010e0c2c0de834d015e1674279856b126201f439d808f20e2087404a8619054d02561fd809184ce2322047c3552ee2101a03ec34d00ae017418584ab0a0a014c11d405980ae00dc251805d00da162202bc087054200d41858063061a3cc402c8057086d016600085f1030a02cc0de84bf0a4e0364049827f04e6060c18f833111f63d8a02bc5f1010e06141508037006a0c2c031830d06563cc40de8001066e02cc191843f09f214241d78c710846167415c821d0b425e94095874301b100e62f88499094610dc2938095097e070c1a64035814a00d418690e8806b0c2c0529067054206f401a80390a4e436cae782ff21a900e687280010126060c18f833111f6435201ac5f1014a439c2f280871ec20c2c83380350542433c31e8037037a038485c807d0112026486f805721c200e408486cd084a16a486e405787ce3d8485c805920ce00d431e8231014e0b3486d846500ad01f604380a51ec206f401b82a1219e0c2c83380e12172016437380350be2439c31e82310956029c29390db07c6) (ReplayFast.packedGroup 6 0x161405a80d08143035c07080390be2028411c40d7b09200e42f882b307020ab41448013016602a41a3835f08260ec4186830b072a00fc1cf83cb117a22d449588a701ae128c0828ce281af02a41a394bd09460abc62e40a9a412035c25180a9075602cc09280e101ea04dc06e86351bee53e46e34137824a02a40ee8c3b0c6a058207ac5f10d46016c8da91b1237618ec1fc40dd8756049421b80d7824a07741d584290e1d02a607080a901ae00e42f89025085e0494176812d01ba002c0ad889b2aa21624273817681af17c401c80d7062e4892054c0f5050203d407085f1015210bc06c827b23c902a601c85f1020202a425d40f58072038409285f1047210bc19380390be203d47ba412581c200e42f88077086210d40929025030609f425d4125886a0bb4baf80813092126408684a300ee004c07280f11016056c05540e5997a10cc67080cf069e0392078c03f01660754078834f19d103c601f8d95055e03c416b8cc081c3126401c80e0820b00fca2881052ab6153405a8d690a2e1c0c2784119810a020422d86770a460462090c06f221a3c141e1411d8c2e51e208cc1370499043e2ae83d2820b2e240c5945081cb02cc6708829086500e601c80e5021a17c43518431020a0dc40148865159650d400590db005e439c86f90cf08ca28ea082c13b0071039624c80390d320414288808101ca00e402386990a22129c0a285f1012a0b040004105886a00e608280070071042e87390d90f2243a201cc1050be2091c01a8038820b05dc09f81050642090c0ee41058d2a11fc0b892b081fb08143b240f59e6611b47b640dda376403c23691b481af153418b8a6308d6487a065c1a90f1e135a064c17303e102b602d85f100e20fcc0a9802906e2044c05640c781a602b605990d680e3016c21a80708153043c005407180e246c487e8273242d024615a828e80e310c402dc05b1f6210bc190405b87e63d941458fb080a30dd42f88051089a014402d83750be201c423a8091085e036413f97748123578406c846d04fe078c06c407180b601441ba85f100e25784048913f04e24792048c16d0be2102a038c5f1085e018413c90630239016e02d8071085e17c41ba816d03ad01c61ba805b0be2411c81f805109461674038842900ba413c1d2972b1192242428f851b0e7613e427d8505147e416a038c37500b617c482380510b3a040418783a50e860244b95405b86ea016c03840a1858a0402038c5f102da118a02dc42f084603641f488e100a20dd40b6805b276e0fac234905720961d0c004878f20a21384693405b91c20dd4a0b85bd00b609e47fd405b844a016c13c900680b7139c0b6800906a609e47ff857b09a2016a028c15306ea05b42f88225047223841f480511e963d047a484691e8a108c21784e7282e3cfc7f185c100121d0c7a193ad06b60c2c42083e1149e0bf2028c2250be20dd40b6823901ae01447f095e108163f8a028c16d0be2035c1ba823900a223842368fd31fb2139caf0941708463f8c2de85c11f9a3db400482611fa23e0408c8a3f09a227642cb406181b20bd40fd846b24f5017e29e85372f9a0822025c22b00cd004e033800d094631f40308c7f0c4a004c63b871f00be1a8464083670166012c2b5849718e6033c34281e91c6210e44a7946100d63112025c00d092e017c6408c790ece00340a9838d094631f40308c7f0c4a1a8401f839f002631dc5288367016631cc067942b0d0a07a4025807b088611144ac8951116623cc4a696d3091219840d94061801a128c02f86a1190231f40a9803f073e004c63b836710265d9424b8c2b18e60ee40a78725019e1a1403086b718f2060407e406180be3204006976518560ee41b3849718e6033c0098c77029e054c01f839f094631f434287250d4201c462297810b0e1b841ca83b280bf00340cf8066809317c40da4013801a31d40248c7f028e13b403b801280935e04397872b09ba206c21a84ec802700340a9803f073e0d9c251849718fa50ac639400d98ea012463f9649028e00349c185f106ce31ec009805f000e17f41a98c2b009231fc3ff849918e60854059815727820484260849b00c2167c491933117c62f94111885a80c31534a6e82f2801b17c41b38c7b0026017c00385fd009212646398215016601dc218842b010a4e440ac884f1c02320449484bd001a532202fc14718f6012463f87ff002612646398367042a02cc0bb8e0100ee10ac0868157272200fc1d1884f18f224a48f8404982d6004a00bc35f1a31004e009801717ca31ec63e880306ce08540248e0118ea055c090803f069a105402f94e925120e8c2cf84ad087231e429789228093004c0f58066802f31f41b382b518f6200c10a801700ee0d34030805f0091018610c813f14ae4e0c0aa8417047d005e00b8c7d06ce31ec10a80b3029654fc2a68c730822017e63d85f1054a0bcc0d18067034a380200bc01706ce31ec63e840500c2031c30e80130242017a030c40500ee048420b805f885a380200bcc7d18f617c41b3801700ce017c2a681bb0549017e4018215009353142cf401786ce31f463f8e0107fe223c6154013810a31ec63e8803086a012403b8367042a294452a80b300be063400b824d0962129c081803f00c2167c0748a4d0296248c05680a90196033c5f29331114e20b4009894911c6)))) (q (q (ReplayFast.packedGroup 6 0x187c2cb8429084602741a083f708ba1d0c13c8e6f228500ce0ab822529d2107428c81430066115c02f403182ae4f04112808d092e13b40a48119010a036c22e80310b7e1334201811729d10146003802f001a014c0ab81530be202e403b8435030618940b481610162401413980a8805f1cbcbc0814d038614d40284007803217c40328061025e001c0e78360800f018401784972eca04bc0328153003203043328b9b19423234619820d0162033c0ce83b9029e01a4424817f266231545f1981d000d0306030812f002102e629c805127e10186030806502a600642f88497017202ac0e78b9a817302bc054866501590186032822502a600642b593b30dba1fcc3ea87d9001a125c03040ad81720d82030c6250be2030431285f1028e29c40a480ad256a152403088652705018681f842f00c1030620780ab171e07fc0548009127902b631280ad06c2130c05cc04f191902b63328561015249fc0059771059101961128153003217c40b4816101c203c410680b10ac200ac2b593b30fae125c0b880cf015a068c09d83b702fe342c0328289029e0aac747815a815b518495a86e0814f1d9c0a8406b80d6131203ec037002501d6332801280e30c2c167406b81ee2562027c19d27c638c2024c76900922054612925f26f61c7438d93608093229c40188150ed23924612806b070e497c33093890d9e098a01bc0b10891009e038805a803f002425d4019803e00641ba83b0803f0ebc00c93b70be2168ca2b8027006e1e8c05c8143022201241a5801f03564ca403e4049828607dc289967a806f00642f8880d0f7601d456b81ab01d5009e2f88019276e203401b843100ea1eec0758ad68033029c02483af276e006405385f10b462034a2b831b00ea030404184ab077a0ccc2da4019875e067c9db8067014e0d4c71d835f0be215b42d1880d28ae01d43dd80c102621dcc00c80270956117c027834302020e943a1939e814f0e5c9db87b50f62515c0bb80850a5a59ea03ec80d03e61082024c07d076100360248cb506c605640538b99001a2fbca638012801b012465a836302b200bc0538b99001a0dfcc0e8c52814f012465a802f195a085c1b18159001a08a42ad8a85124a24a4473895504222fbc64b8573016a02b405384790872064494484190a4102b63ce8c968093325c2f8857114c100be0a98b9918fe00bc629815906c60dfc0248cb4805f065c3c0802f27b6063a017c159005e32d463f81970f020d8cc0e8bef0d0e0334a6382111732253c99882bd05125b5a017c1970f025f3c406856d25ca064cb30959d073a19cc33d86e302464ad43de84af09ea1c4c757400580e217c4056972101520be41cd800505160daa002c02f20ce37cc87290e921b65b9c71593ff095216c436488c90f1e14ac48480050406147a056c0ad0a7e548c09740ad84de01c603b8071051601dc03885f107e602b406340d387e6034c089846f09b244020eac3110355032e2f280ca808b200c8f88215298900b6004822a80470d1ca9194f90642183c9ca83c7014a008c1f482750972011414b862709d20cfc363802c83a30d1c0ee41cf8cca02a20a6c2250e56053200bc1eb086a005a003c007067102ee00380ba8057001c01541cd800e082a0e4c007202d037e00380de838b001c1df41b9800e0d120dac007099106ce003836480af001c02b4111800e04420d4c0070a0902be00380ae825f001c09741a5800e5ff20d1c007170d065600395f4831f001c259418d800e334a0c5c007279d05f600384a082e7001c5f64171800e32220b5c007088105a6003843c82c7001c1fa4161800e2e5a0adc007186105660038cb08297001c655413b800e314209bc007194904b60038c1e8253001c1e44125800e0e9a08ac007071d04260038c1a820b001c5ba40fb800e29aa07ac00714dd03c60038c9e81cb001c5fe40e1800e32ca06ec0071a71026e0038c2080b3001c6a140378bf6505a004c009002317c40544009885e035c00480111fe6035c0704009802200dc13c846d01ba0024072843107163e4a004c0090862108c7c84009813610bc008800900b103962188f94806f11b404d80dd002203948748115006d03961c590de813703747be88e10022026c19e906681370374c1080191efa10bc06b801101ca03c423680f501360e2c13c8f9481eb43847a990de81cb001c2fd80dd09ca3df421780d70022177401586650846039408484ad09f603c40948f611d2a0bf43da851d1a2503c69878f36802310bc00840dd885e0372072d0dd04f23e4206ec0d70cb603747f983bb01c310c413c8f3681bb11d487191df086243b206bc39b086200d406440d1800e019c0158cf5077e0b8c228405988623cc2027c43509c501361d78713000e03442f887c10ae2076406b804d009e016412a40d78be2007429640d18be206e205ac007069902ae00380ab172e0b741fa40ab85c20b7c20740a9a1ce02a405590e7085e479413c8f9a815710c416c40a98516473a050c43506ed00e681c8000800f001c21a8007015210c40b680e1007217c405080fb0975028600380810142076c05540a1800e612400980b30946020404280a902de12640b68077068e00e4408880b01ca03c46ca854d09dd026e008846d0389001e05480070152028404d80390be20acc251812d01c20ec418593831bd2) (q (ReplayFast.packedGroup 6 0x52009c01300ee009c0408435000200a40b385f1008e051404a835307b900561e5967f0175004e040843504ee0974137915b068e011c009955704ae1a746f1815f0051004e0aa8347241600a2006d52302a600540068019000e002c0128c01007e391c45c8881002e01dc21a8081000208f412880132eca2ffa00bc00b000e003400c80251802054c01f8e471176255445e88f3002a007400b8e311b1e06fc5ff84050c3a10b2012c00b001a00642f880a902a6005400e80070cca2ddc24b8c07009e0b8c61183470049005e24b8bf2802b003400c8007003a002c04d815301ca041472383890162158498c88bc801b001c00a800d069e04b400b8078801b00540728109000e002c570800d0209005600585f10152001c00e80150cca2fecbc1803f02f236542a8807907822fe200ac015000e2014005801d183a30040188b7701622b84024855d01860d1c03b812702ed00c60bc8c01183a365403c854f0782306200ac007100a002c2f8801d042600c45fd80b5002a2ffc1a78517048a36545fb86e7016d005600a80788063002c2f8803100f10076003800b022a12142f880a90cca122c00c801d08ee12345708347069e0f6c20f40259026003c52e938b035d00562f88189050a06ea007c4350be205dc00a8037004a2af4ad280390b9e04cc00782ab0566584407e852c801f1b1c01280e3014a17c439d842f075a0c14095800f0a16124405a80932065003e016800e807305dc052862d0c6617c421784e9008a0acc1568039060a0a5c66a81b703a100962f88311004901160bb86330be20054022803700960a8404b852d03c22822025c0150556072c182807109561c2c0db404589d217c400a8045062208dc1554045926a2af402240378c5a18cc21787df0fce00dc25b4045853a0eb414d904280730ab49dc801e806f038c00a80a50be204340f58f6b053a0774159804b1f56094c0e04025804a1854155403382c605f4092985102d100be8e684732039004e1a79804802304a41f8846105964d7a006c02b007200340b5851702ea04a2006c051000e05d40e9818d001a016428b80dc801b0b7410c813f06520d1c1be84b0800f004401580130022003400380a50be2073c64c4011802e001a006c0e3000f001c008800d192500460068c97001a113c009800d000e0044100855d038d004610a80330c4a4d7c8aa892510c60044058800d038e0712008c0330c4a45541708cfb042a200c00685f1105e03a40f280770022145c02f86e7038a320c64781d32a6e2e440ec838115bd004601982e101d201dc401800d068e00440bb8053172100461a39550801b00cc0038011195a00341b182171006329c0178cb50aa2566c492886311ce25340098229148245541c08623006e2e6409f8219030e028c0a480c4806f15443b3818123f602c40d88f0508f500be008800d194e00cc0038cad10060d8c09785f1009a01445cc82f723e20114491892517de229c4318013001a329c0c0880306c6092c92d81b100ee0e040939383108e314c389831b0ede0ac4172828906e5004600385f10022004c01780570063013400f802d009a15c4018402f806600bc01b800b05c206b407340378022004c2f880370ae2013401640378022013400985f1003e17c4018d643055900be00380b4802300bc0088153086a004c0198625000e17c416380310b0a32bc332927e805f004403b80330c4a001c00983c100622e5402b8383005e32ba018c007011e004c03b80330c4a17c46aa935f124624944948863129a255415b803705c209ac1ca8030806f1abc332836104962e6a008c007006e32bc0198075000e015c00840378066189401b801300c2074c5cd8d550cca4552030c1d3081d017e31291f90f9e04f201bc007032a00cc269805f0986004c1b086250aba02b40588049006e2a042cf94390186079c3e789270cc6049c450896b02ee0d1c28b874b19420bacb51832d1865017e00384d3033600cc2f8955b124624944948863129a255415b80130cca046c8578031072a037a029c127018500ce015803300ee074c0b0815929f20d1c1a9815b00a603840268713075e06ca029c007032a03d407d814b02d217c42af868b2ab604ec4938395114225ac06f98230e4201ec061882f03ce0cbc045832c8067001c0a581590066145c0784051809a1d42024c215021d00ce015803300720582019c033000e05640ca814b02d201240b980cd00f900ce015800702b206540a58169001606b40b880cf007200cc0b04039a8ba105c040842b007101260b4802b035a05c4067800702b206540a5803389fe004a018c49f081e05a440184a506c2141c2808048805f199413240078026054c017800700320e3424b803300a200c40298cb5194e0d8c0538c8a80a702b433290af12b225444338851116623ac4a680530162013c10680f308f6321c0f287672da606c43308f0480a7119c4d0835880a304bc0da82e10c4a119cb97835880670e340b4816101c205c409b8159016208343fa80cf1342060421d89111226245c4b5884f11d223c4434819d01de11e42438a3504f609fc3e787910e9500c60b08b9b171e01ac5c9402f802e006400381530b0e5e02003c007011a00640e28007044a17c401780a1265100be003802f001a014c112808d092e00642f88051006205b401985350a82) (ReplayFast.packedGroup 5 0xe40334015844a052424b801909c64d5420080af004202a2006c0150019005e00b800c80130024069407380120662038c2b5023901be004810a80d7087c0064069856a01fa032c0092c9d000e001800c80c7002417d40618dee003202fc8910019016e15a955680b3217c006405380123b6a028ca130019013eb68800c809b27c4006404b80124392024c00921f9011e14a800c808b002486d404380124412020c009050500fe0049066806f002486a403380124362018c0091ec100be00490d6805b00248744029856a0942012c0091fe5007e00490de803700248704015801206ac18982b500de0f0c00a80430246093415982950132006a00ec503000d006e004911321a20f44885401580120a64178812080271ebc18d400b801217e434493fb224500262f88009002a10bc00580130036077401280a9005e251caf48465062a0c6443a887d075a4aa4465801d054206f4285849128ee463c05f808901210076054847300523cda00ac031001300241a3800b00260c241388015003a04e418d401d80120c24059800b002609c4139818500c63eb406c85e90082041c970887d10ba005415982ab226a5f940f84015801200d41d082ad05120072004c0a90bd2002c009830900120acc18d805d008a0104970887d1196035c15c970704d1002618480a90bd20d1c0098381006a0ebc1868395075a0e842aa82ad000e4b84144801510ea21ec45a88971272229c004842f0066007c01691612f22168c19a829e8013002c0098f31072600dc3678009007e011419d82ee808b004c1b6403989e614a42a58e628067002caf4837b234a5b3c8094029ae560592005c00b006600a400980c8806700a40414021805603b4068400b807200a4005803306060c0400985f101f203fc43e88cb05565b446d682a70c1e3a9c161802103161f5424040398052002c019801300024cec21b403380260c840ee860f006617c490382b3055600e424981c88073124418e4017824638fc6f395cc8017005c014801306060c04005803700e6101a01bc013051644aa00bc017005200ce0098226802f00a400b85f10106481c248403180260c82014c305005100be2f9800f0315006e009801a80530bfc00b4025802609d400dc27104de016a00bc1770027005c218801300ee17c4013827704de02a421a801a803b001c13782dd05be59b415983952cf600ca00dd1cd005e57a200bc3c5003a0a24a9180070026005c00582dd05be0a4c2f883472cf6104c0194017802617c41598381047a00740b3816d02de0d1ca918007086201dc00d84470826057400b81a10e860ff200ec431002606e200bc2872e2e))) (q (ReplayFast.packedGroup 4 0xfcae78036800b001c1a38381075e0734000842f00ba06a4001808f079e22e4440861d047a009c0204003a8fa0894276817a8003548c00080030eba00140ea8320800b00042f880a50152000c816817701020214025803f0bba00140268103279210c4022400386be0006006800300220d1c2f8813507520c840009207060a01a2006c00300220d1c002c0010be20c84040808500d20014038805b060e481c05e4003800600441a385f100b204d4190858b013e0932001c0030022001c1a7812e8007000c00881790be202a41a3817701020014025803f009e1d242ee8001023e00349cf8032801b0ebc1838717006e17ec08393c90089000e0088179068e17c4a7c8acb010a001402785fd0e021c4c00e806b0006017c00682a1008e0184028830716f2035426d80648023054c00c85f1002a004401081f106a609ac5474021802a00d4008c08f000e17c4041815d2cf6111c1c0830b039a018c1e788bd004e02a401f8025006e00b401d80cb005a00dc01f804b125600843a185b70862004454683fc804f001c05581b5055e015a010c04b007e00dc01696010061005600a801992ae009a00ac2250be20c241a98149002a021c01a81f126aa000200ac001092e17c415692b5088e0894184814906a600a428a934b007a011c00a843100a6) (q (ReplayFast.packedGroup 3 0x232449c95b7060a00da002c17700070d6c00084350be2000c16a830b0007000420b800100ba10bc2f880030e760294002803f008a00b403793fe800b000402e842f05fe0114006802c8007000402e842f034a001c1a385f106a6000c18d82ab01060a24002802b015e00fc0548045006200cc016823306f2006c72e8016800b13dc27980132ba6037c00f803f01520114016806f08ca0502001c00100ba10bc2f880f905fe002c00180af001a0112001c00100ba10bc2f880f905fe002c00383af039a0e541c081a9068e000c04783cf116a229c0028007054e01cc00681b501560b7c16e81a70f0e05f4ae78054801b) (ReplayFast.packedGroup 2 0x1523000210d4001800502ee050c11385f100d9001600481d10002183c00283050016000c007800929f2001c129802305ba4b5c2254009800600140058001085e17c40218049001202ca005c005062200140008003085e17c407c802f0062011401687452e56)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36151 : (runProg 6 (evenMask 217) (s36151,get4 s36151 0) p36151).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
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
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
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
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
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
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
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
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 51] [30] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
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
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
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
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h20 h42 h44 h76 h82 h86 h88 h90 h100 h102 h104 h108
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36151 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z3271 63),(R Z6913 u82 82),(R u1 Z3 1)⟩,⟨(R u79 Z752 79),Z4340,Z7609,(R u79 Z752 79)⟩,⟨(R u100 Z1753 100),(R Z5480 u102 102),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2597 49),(R Z6190 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z3510,Z7066,(R u100 (R u76 Z176 76) 100)⟩,⟨(R u20 Z990 20),(R Z4597 u102 102),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1990,(R Z5724 u102 102),Z1990,Z1990⟩,⟨(R u63 Z2808 63),(R Z6395 u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z400 u88 88),Z3706,(R Z7234 u82 82),(R Z400 u88 88)⟩,⟨(R u90 Z1317 90),Z4805,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u44 Z2197 44),Z5828,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u90 Z3001 90),Z6624,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u15 Z622 15),Z3881,Z7374,(R u15 Z622 15)⟩,⟨Z1500,(R Z5129 u102 102),Z1500,Z1500⟩,⟨(R Z2396 u102 102),Z6023,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3166 127),Z6771,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3318,(R Z6958 u88 88),(R u65 Z25 65)⟩,⟨(R u79 (R u76 Z789 76) 79),(R Z4444 u42 42),Z7674,(R u79 (R u76 Z789 76) 79)⟩,⟨Z1817,Z5507,Z1817,Z1817⟩,⟨Z2658,(R Z6222 u82 82),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z238 65),Z3575,Z7119,(R u65 Z238 65)⟩,⟨(R u86 Z1110 86),Z4634,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u104 Z2066 104),Z5742,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2855,Z6454,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z450 65),Z3756,(R Z7255 u82 82),(R u65 Z450 65)⟩,⟨Z1343,Z4851,Z1343,Z1343⟩,⟨Z2295,(R Z5849 u42 42),Z2295,Z2295⟩,⟨(R u63 Z3025 63),Z6696,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z680,Z4008,(R Z7489 u88 88),Z680⟩,⟨(R u90 (R u86 Z1537 86) 90),(R Z5159 u102 102),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u104 Z2494 104),Z6070,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3208,Z6807,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3375,Z6995,(R u1 Z43 1)⟩,⟨(R u20 Z924 20),Z4494,Z7710,(R u20 Z924 20)⟩,⟨Z1879,(R Z5636 u42 42),Z1879,Z1879⟩,⟨(R u49 Z2713 49),Z6282,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u86 Z285 86),Z3620,(R Z7178 u82 82),(R u86 Z285 86)⟩,⟨Z1167,Z4680,Z1167,Z1167⟩,⟨Z2112,(R Z5795 u102 102),Z2112,Z2112⟩,⟨(R u104 Z2899 104),Z6539,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u76 Z498 76),Z3810,(R Z7291 u82 82),(R u76 Z498 76)⟩,⟨Z1390,Z4877,Z1390,Z1390⟩,⟨Z2339,Z5871,Z2339,Z2339⟩,⟨(R u44 Z3083 44),Z6723,(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨Z707,Z4046,(R Z7514 u88 88),Z707⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5175 u42 42),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2527 113),(R Z6115 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3228,Z6835,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3451,Z7034,(R u1 Z104 1)⟩,⟨(R u20 Z974 20),Z4532,Z7747,(R u20 Z974 20)⟩,⟨Z1923,(R Z5678 u102 102),Z1923,Z1923⟩,⟨Z2764,(R Z6363 u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u79 Z344 79),Z3668,(R (R Z7209 u82 82) u88 88),(R u79 Z344 79)⟩,⟨(R u20 Z1201 20),Z4722,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2171,(R Z5812 u102 102),Z2171,Z2171⟩,⟨(R u113 Z2956 113),Z6579,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z557 79),Z3845,Z7321,(R u79 Z557 79)⟩,⟨(R u76 Z1439 76),Z4899,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2368,(R Z5976 u88 88),Z2368,Z2368⟩,⟨(R Z3123 u108 108),(R (R Z6750 u82 82) u88 88),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z728 15),Z4173,(R Z7562 u88 88),(R u15 Z728 15)⟩,⟨Z1659,(R Z5447 u42 42),Z1659,Z1659⟩,⟨(R u49 Z2544 49),Z6159,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3254 127),Z6879,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u127 Z3291 127),(R Z6918 u88 88),(R u1 Z7 1)⟩,⟨(R u79 Z757 79),Z4354,Z7627,(R u79 Z757 79)⟩,⟨Z1783,(R Z5488 u42 42),Z1783,Z1783⟩,⟨(R u113 Z2621 113),(R Z6196 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z194,Z3522,(R Z7085 u88 88),Z194⟩,⟨Z1023,(R Z4604 u102 102),Z1023,Z1023⟩,⟨(R Z2002 u40 40),Z5729,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2820 63),Z6402,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z415 1),Z3729,(R Z7238 u82 82),(R u1 Z415 1)⟩,⟨(R u90 Z1324 90),Z4809,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2230,Z5833,Z2230,Z2230⟩,⟨Z3005,Z6660,Z3005,Z3005⟩⟩,⟨⟨(R u79 Z646 79),Z3915,Z7395,(R u79 Z646 79)⟩,⟨Z1516,Z5136,Z1516,Z1516⟩,⟨(R Z2400 u102 102),Z6031,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3184,(R Z6793 u88 88),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3323,Z6978,(R u65 Z29 65)⟩,⟨(R u79 Z794 79),Z4456,Z7686,(R u79 Z794 79)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5591 u42 42),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z2678,(R Z6227 u82 82),Z2678,Z2678⟩⟩,⟨⟨Z249,Z3591,Z7129,Z249⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z4646,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u104 Z2076 104),Z5746,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2872,Z6464,Z2872,Z2872⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z3761,(R Z7262 u82 82),(R (R Z481 u12 12) u42 42)⟩,⟨Z1361,Z4855,Z1361,Z1361⟩,⟨Z2312,Z5853,Z2312,Z2312⟩,⟨(R u127 Z3049 127),Z6704,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z689,Z4020,(R Z7497 u88 88),Z689⟩,⟨(R u86 Z1541 86),(R Z5163 u102 102),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2510 49),Z6091,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3214,Z6812,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3392,Z7000,(R u65 Z63 65)⟩,⟨Z960,Z4502,Z7722,Z960⟩,⟨Z1893,(R Z5656 u42 42),Z1893,Z1893⟩,⟨(R u113 Z2731 113),Z6300,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z300,Z3637,(R Z7185 u82 82),Z300⟩,⟨(R Z1177 u88 88),Z4694,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2119,(R (R Z5799 u42 42) u102 102),Z2119,Z2119⟩,⟨(R u49 Z2914 49),Z6548,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u90 Z502 90),Z3816,Z7299,(R u90 Z502 90)⟩,⟨(R u20 Z1399 20),Z4882,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2345,Z5955,Z2345,Z2345⟩,⟨(R u44 Z3091 44),Z6729,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z713,Z4140,(R Z7523 u88 88),Z713⟩,⟨Z1618,Z5179,Z1618,Z1618⟩,⟨(R u113 Z2531 113),Z6123,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3235 63),Z6845,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3458,(R Z7040 u82 82),(R u65 Z118 65)⟩,⟨(R u20 Z978 20),Z4540,Z7763,(R u20 Z978 20)⟩,⟨Z1932,(R Z5691 u42 42),Z1932,Z1932⟩,⟨(R Z2775 u22 22),(R Z6368 u88 88),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z364,Z3675,(R (R Z7214 u82 82) u88 88),Z364⟩,⟨Z1248,Z4732,Z1248,Z1248⟩,⟨Z2181,(R Z5816 u102 102),Z2181,Z2181⟩,⟨Z2966,Z6589,Z2966,Z2966⟩⟩,⟨⟨(R u76 Z602 76),Z3854,Z7340,(R u76 Z602 76)⟩,⟨Z1456,Z4903,Z1456,Z1456⟩,⟨(R Z2373 u42 42),Z5992,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u63 Z3128 63),(R Z6754 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4180,(R Z7566 u88 88),(R u15 Z739 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5458,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2548 49),Z6168,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3258 127),(R Z6887 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u127 Z3295 127),(R Z6948 u88 88),(R u1 Z15 1)⟩,⟨(R u15 Z762 15),Z4362,Z7640,(R u15 Z762 15)⟩,⟨(R Z1789 u36 36),(R Z5492 u42 42),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2632 113),(R Z6202 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3540,(R Z7092 u88 88),(R u1 Z213 1)⟩,⟨(R Z1048 u22 22),(R Z4612 u102 102),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u104 Z2009 104),(R Z5733 u42 42),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2837 127),Z6416,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z429,Z3737,(R Z7245 u82 82),Z429⟩,⟨(R u90 Z1333 90),Z4827,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R Z2238 u108 108),(R Z5841 u42 42),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u90 Z3009 90),Z6668,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z657 79),Z3980,(R Z7407 u88 88),(R u79 Z657 79)⟩,⟨(R u86 Z1528 86),(R Z5141 u42 42),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6046 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3195,(R Z6797 u88 88),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3327,Z6984,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4469,Z7694,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5605,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u100 Z2685 100),(R Z6232 u82 82),(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨Z262,Z3603,Z7150,Z262⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z4660 u42 42),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2096,Z5750,Z2096,Z2096⟩,⟨(R Z2883 u40 40),Z6492,(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R (R (R Z485 u12 12) u26 26) u42 42),Z3765,(R Z7269 u82 82),(R (R (R Z485 u12 12) u26 26) u42 42)⟩,⟨Z1369,(R Z4868 u102 102),Z1369,Z1369⟩,⟨Z2318,Z5857,Z2318,Z2318⟩,⟨(R u127 Z3057 127),Z6713,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z693,Z4028,(R Z7502 u88 88),Z693⟩,⟨(R u90 Z1545 90),Z5167,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2515 49),Z6096,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3220,Z6819,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3397,Z7010,(R u65 Z70 65)⟩,⟨(R Z964 u84 84),(R Z4517 u102 102),Z7733,(R Z964 u84 84)⟩,⟨Z1911,Z5660,Z1911,Z1911⟩,⟨(R u113 Z2739 113),Z6320,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3644,(R Z7191 u82 82),(R u15 Z320 15)⟩,⟨(R u20 Z1187 20),Z4706,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2131,(R Z5803 u102 102),Z2131,Z2131⟩,⟨(R u49 Z2932 49),Z6560,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3827,(R Z7309 u88 88),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u90 Z1421 90),(R Z4886 u42 42),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2351,(R Z5962 u82 82),Z2351,Z2351⟩,⟨Z3108,(R Z6734 u88 88),Z3108,Z3108⟩⟩,⟨⟨Z717,(R Z4154 u102 102),(R Z7530 u88 88),Z717⟩,⟨Z1630,Z5186,Z1630,Z1630⟩,⟨(R u113 Z2535 113),Z6135,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3244 63),Z6857,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3465,(R Z7045 u82 82),(R u65 Z129 65)⟩,⟨(R u20 Z982 20),Z4544,Z7768,(R u20 Z982 20)⟩,⟨Z1942,Z5707,Z1942,Z1942⟩,⟨(R u86 Z2783 86),(R Z6380 u88 88),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R Z376 u40 40),Z3684,(R Z7221 u82 82),(R Z376 u40 40)⟩,⟨(R u90 Z1262 90),(R Z4759 u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2185 u108 108),(R Z5820 u42 42),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R Z2989 u26 26) u42 42),Z6600,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u76 Z612 76),Z3866,Z7350,(R u76 Z612 76)⟩,⟨Z1471,(R Z5095 u42 42),Z1471,Z1471⟩,⟨Z2380,Z6000,Z2380,Z2380⟩,⟨(R u127 Z3151 127),(R Z6760 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4318,Z7588,(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5463,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2568 113),(R Z6175 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3263 127),(R Z6901 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3299 127),(R Z6953 u88 88),(R u65 Z21 65)⟩,⟨(R u79 (R u76 Z785 76) 79),Z4426,Z7650,(R u79 (R u76 Z785 76) 79)⟩,⟨(R u100 Z1798 100),Z5502,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2636 113),(R Z6212 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3557,Z7098,(R u65 Z227 65)⟩,⟨(R u86 Z1057 86),(R Z4618 u102 102),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z5737 u42 42),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u127 Z2847 127),Z6440,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3742,(R Z7249 u82 82),(R u65 Z441 65)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z4846,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u44 (R (R Z2263 u36 36) u42 42) 44),(R Z5845 u42 42),(R u44 (R (R Z2263 u36 36) u42 42) 44),(R u44 (R (R Z2263 u36 36) u42 42) 44)⟩,⟨Z3018,Z6672,Z3018,Z3018⟩⟩,⟨⟨Z669,Z4000,Z7412,Z669⟩,⟨(R u90 Z1533 90),Z5146,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6063,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3199,(R Z6803 u88 88),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3352,Z6990,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4478 u102 102),Z7701,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1871,(R Z5621 u102 102),Z1871,Z1871⟩,⟨Z2700,Z6260,Z2700,Z2700⟩⟩,⟨⟨Z275,Z3616,(R (R Z7174 u82 82) u88 88),Z275⟩,⟨Z1141,(R Z4664 u42 42),Z1141,Z1141⟩,⟨(R Z2107 u42 42),(R Z5790 u102 102),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u104 Z2888 104),Z6503,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u90 Z491 90),Z3774,(R Z7282 u82 82),(R u90 Z491 90)⟩,⟨Z1382,(R Z4873 u102 102),Z1382,Z1382⟩,⟨Z2328,Z5861,Z2328,Z2328⟩,⟨Z3068,Z6719,Z3068,Z3068⟩⟩,⟨⟨Z697,Z4036,(R Z7509 u88 88),Z697⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5171,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2522 49),(R Z6103 u82 82),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3224,Z6825,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3415,Z7023,(R u1 Z91 1)⟩,⟨Z969,Z4522,Z7742,Z969⟩,⟨(R Z1918 u102 102),(R (R Z5673 u42 42) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2750,(R Z6354 u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u79 Z335 79),Z3661,(R (R Z7204 u82 82) u88 88),(R u79 Z335 79)⟩,⟨Z1191,Z4716,Z1191,Z1191⟩,⟨Z2167,(R Z5807 u102 102),Z2167,Z2167⟩,⟨(R u113 Z2947 113),Z6567,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z550 79),Z3831,(R Z7316 u88 88),(R u79 Z550 79)⟩,⟨(R u76 Z1430 76),Z4890,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2358,Z5968,Z2358,Z2358⟩,⟨Z3119,Z6744,Z3119,Z3119⟩⟩,⟨⟨Z721,(R Z4164 u42 42),(R Z7544 u88 88),Z721⟩,⟨(R Z1654 u88 88),Z5191,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2540 113),Z6147,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3250 127),Z6862,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3491,(R Z7051 u82 82),(R u20 Z147 20)⟩,⟨(R u20 Z986 20),Z4552,Z7813,(R u20 Z986 20)⟩,⟨(R Z1948 u40 40),(R Z5720 u102 102),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u86 Z2794 86),(R Z6390 u88 88),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨Z380,Z3699,(R Z7226 u82 82),Z380⟩,⟨(R u90 Z1268 90),Z4766,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2189,Z5824,Z2189,Z2189⟩,⟨Z2994,Z6619,Z2994,Z2994⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z3875,Z7360,(R (R u76 Z616 76) u108 108)⟩,⟨Z1495,Z5116,Z1495,Z1495⟩,⟨Z2387,Z6016,Z2387,Z2387⟩,⟨(R u127 Z3162 127),(R Z6765 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4327,Z7599,(R u79 Z748 79)⟩,⟨(R Z1735 u36 36),(R Z5476 u102 102),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2573 113),(R Z6182 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3267 63),(R Z6907 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u63 Z3272 63),(R Z6914 u82 82),(R u1 Z4 1)⟩,⟨(R u79 Z753 79),(R Z4344 u42 42),Z7619,(R u79 Z753 79)⟩,⟨(R Z1763 u102 102),(R Z5481 u42 42),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2598 49),(R Z6191 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u76 Z178 76),Z3514,(R Z7082 u88 88),(R u76 Z178 76)⟩,⟨(R u20 Z992 20),(R Z4599 u102 102),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1998 u40 40),(R Z5725 u42 42),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u63 Z2811 63),(R Z6396 u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z406,Z3725,(R Z7235 u82 82),Z406⟩,⟨(R u90 Z1318 90),(R Z4806 u42 42),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u44 Z2198 44),Z5829,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3002,Z6627,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z630 15),Z3884,Z7375,(R u15 Z630 15)⟩,⟨Z1503,(R Z5131 u42 42),Z1503,Z1503⟩,⟨Z2397,Z6024,Z2397,Z2397⟩,⟨Z3175,Z6775,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3319,Z6961,(R u65 Z26 65)⟩,⟨(R u79 (R u76 Z790 76) 79),Z4446,Z7675,(R u79 (R u76 Z790 76) 79)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5508,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u20 Z2660 20),(R Z6223 u82 82),(R u20 Z2660 20),(R u20 Z2660 20)⟩⟩,⟨⟨(R u65 Z239 65),Z3578,Z7122,(R u65 Z239 65)⟩,⟨(R u86 Z1111 86),Z4636,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z5743,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨Z2859,Z6455,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z452 65),Z3758,(R Z7256 u82 82),(R u65 Z452 65)⟩,⟨Z1350,(R Z4852 u42 42),Z1350,Z1350⟩,⟨Z2300,(R Z5850 u42 42),Z2300,Z2300⟩,⟨(R u63 Z3036 63),Z6699,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z684,(R Z4014 u102 102),(R Z7490 u88 88),Z684⟩,⟨(R u90 Z1538 90),(R Z5160 u102 102),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u104 Z2495 104),Z6072,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3209,Z6808,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3376,Z6997,(R u1 Z44 1)⟩,⟨(R u20 Z926 20),Z4496,Z7711,(R u20 Z926 20)⟩,⟨Z1885,Z5645,Z1885,Z1885⟩,⟨(R u49 Z2717 49),Z6283,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u86 Z287 86),Z3632,(R Z7179 u82 82),(R u86 Z287 86)⟩,⟨Z1168,Z4684,Z1168,Z1168⟩,⟨Z2113,(R (R Z5796 u42 42) u102 102),Z2113,Z2113⟩,⟨(R u104 Z2902 104),Z6540,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z3811,(R Z7292 u82 82),(R u90 (R u76 Z499 76) 90)⟩,⟨Z1392,Z4878,Z1392,Z1392⟩,⟨Z2342,Z5872,Z2342,Z2342⟩,⟨(R u44 Z3085 44),Z6725,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z708,Z4048,(R Z7518 u88 88),Z708⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5176 u42 42),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2528 113),(R Z6116 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3229,Z6836,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3452,Z7036,(R u65 Z115 65)⟩,⟨(R u20 Z975 20),Z4534,Z7756,(R u20 Z975 20)⟩,⟨Z1929,(R Z5679 u102 102),Z1929,Z1929⟩,⟨Z2765,(R Z6364 u88 88),Z2765,Z2765⟩⟩,⟨⟨(R u79 Z346 79),Z3670,(R (R Z7211 u82 82) u88 88),(R u79 Z346 79)⟩,⟨Z1202,Z4724,Z1202,Z1202⟩,⟨Z2172,(R Z5813 u102 102),Z2172,Z2172⟩,⟨(R u113 Z2958 113),Z6580,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u76 Z593 76),Z3847,Z7324,(R u76 Z593 76)⟩,⟨Z1447,Z4900,Z1447,Z1447⟩,⟨(R Z2369 u42 42),Z5979,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3124,(R Z6751 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z730 15),Z4174,(R Z7563 u88 88),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5453,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2545 49),Z6160,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3255 127),Z6881,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3292 127),Z6919,(R u1 Z8 1)⟩,⟨Z758,Z4356,Z7629,Z758⟩,⟨(R Z1786 u36 36),(R Z5489 u42 42),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2622 113),(R Z6198 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3524,(R Z7086 u88 88),(R u1 Z200 1)⟩,⟨(R Z1044 u22 22),(R Z4606 u102 102),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u104 Z2004 104),Z5730,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z2824 63),Z6404,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z421 1),Z3730,(R Z7240 u82 82),(R u1 Z421 1)⟩,⟨(R u90 Z1326 90),Z4810,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2231,(R Z5838 u42 42),Z2231,Z2231⟩,⟨(R u90 Z3006 90),Z6663,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u79 Z647 79),Z3930,(R Z7399 u88 88),(R u79 Z647 79)⟩,⟨(R (R Z1522 u22 22) u26 26),Z5137,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2401,(R Z6034 u82 82),Z2401,Z2401⟩,⟨Z3185,(R Z6794 u88 88),Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3324,Z6980,(R u65 Z30 65)⟩,⟨Z811,Z4458,Z7688,Z811⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5599 u102 102),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u100 Z2679 100),(R Z6228 u82 82),(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨Z251,Z3595,Z7131,Z251⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),Z4648,(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5747,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R Z2880 u40 40),Z6472,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R (R (R Z482 u12 12) u26 26) u42 42),Z3762,(R Z7264 u82 82),(R (R (R Z482 u12 12) u26 26) u42 42)⟩,⟨Z1363,Z4856,Z1363,Z1363⟩,⟨Z2313,Z5854,Z2313,Z2313⟩,⟨(R u127 Z3050 127),Z6707,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z690,(R Z4022 u42 42),(R Z7498 u88 88),Z690⟩,⟨Z1542,(R Z5164 u102 102),Z1542,Z1542⟩,⟨(R u49 Z2511 49),Z6092,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3215,Z6814,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3393,Z7001,(R u65 Z65 65)⟩,⟨Z961,Z4508,Z7727,Z961⟩,⟨Z1894,Z5657,Z1894,Z1894⟩,⟨(R u113 Z2732 113),Z6307,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3639,(R Z7186 u82 82),(R u15 Z305 15)⟩,⟨(R Z1179 u88 88),Z4696,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2121,(R (R Z5800 u42 42) u102 102),Z2121,Z2121⟩,⟨(R u49 Z2917 49),Z6555,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u90 Z504 90),Z3817,Z7305,(R u90 Z504 90)⟩,⟨Z1401,(R Z4883 u42 42),Z1401,Z1401⟩,⟨Z2347,Z5956,Z2347,Z2347⟩,⟨Z3093,Z6730,Z3093,Z3093⟩⟩,⟨⟨Z714,Z4142,(R Z7527 u88 88),Z714⟩,⟨Z1627,Z5182,Z1627,Z1627⟩,⟨(R u113 Z2532 113),Z6128,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3238 63),Z6846,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3460,(R Z7042 u82 82),(R u65 Z126 65)⟩,⟨(R u20 Z979 20),Z4541,Z7764,(R u20 Z979 20)⟩,⟨Z1933,(R Z5692 u42 42),Z1933,Z1933⟩,⟨(R Z2776 u22 22),(R Z6370 u88 88),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨Z365,Z3677,(R Z7217 u82 82),Z365⟩,⟨(R Z1257 u26 26),Z4753,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2182,(R Z5817 u42 42),Z2182,Z2182⟩,⟨Z2976,Z6591,Z2976,Z2976⟩⟩,⟨⟨(R u76 Z603 76),Z3860,Z7343,(R u76 Z603 76)⟩,⟨Z1464,Z5090,Z1464,Z1464⟩,⟨Z2375,Z5995,Z2375,Z2375⟩,⟨(R u63 Z3136 63),(R Z6755 u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4184,Z7568,(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5460,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2549 49),(R Z6170 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3259 127),Z6891,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3296 127),(R Z6949 u88 88),(R u1 Z18 1)⟩,⟨(R u15 Z766 15),Z4364,Z7642,(R u15 Z766 15)⟩,⟨Z1791,(R Z5493 u42 42),Z1791,Z1791⟩,⟨(R u113 Z2633 113),(R Z6203 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3542,(R Z7093 u88 88),(R u65 Z221 65)⟩,⟨(R u86 Z1051 86),(R Z4613 u102 102),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u104 Z2013 104),(R Z5734 u42 42),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z2840 127),Z6420,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3738,(R Z7246 u82 82),(R u65 Z434 65)⟩,⟨(R u90 (R Z1335 u82 82) 90),Z4836,(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R Z2240 u108 108),(R Z5842 u42 42),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u90 Z3010 90),Z6669,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u79 Z658 79),Z3990,(R Z7408 u88 88),(R u79 Z658 79)⟩,⟨Z1530,Z5143,Z1530,Z1530⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6048 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3196,(R Z6798 u88 88),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3335,Z6986,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4470,Z7695,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1860 100),Z5607,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u100 Z2687 100),(R Z6238 u88 88),(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨Z269,Z3613,Z7160,Z269⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),(R Z4661 u42 42),(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2099,Z5751,Z2099,Z2099⟩,⟨(R Z2884 u40 40),Z6495,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u76 Z486 76),Z3767,(R Z7270 u82 82),(R u76 Z486 76)⟩,⟨Z1370,(R (R Z4869 u42 42) u102 102),Z1370,Z1370⟩,⟨Z2319,Z5858,Z2319,Z2319⟩,⟨(R u127 Z3061 127),(R Z6714 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z694,Z4030,(R Z7503 u88 88),Z694⟩,⟨(R u86 Z1546 86),Z5168,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2518 49),Z6099,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3221,Z6820,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3399,Z7012,(R Z87 u82 82)⟩,⟨(R Z965 u84 84),(R Z4518 u102 102),Z7735,(R Z965 u84 84)⟩,⟨Z1912,Z5661,Z1912,Z1912⟩,⟨(R u113 Z2743 113),Z6328,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3645,(R Z7194 u82 82),(R u79 Z328 79)⟩,⟨(R u20 Z1188 20),Z4708,(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨Z2133,(R Z5804 u102 102),Z2133,Z2133⟩,⟨(R u113 Z2940 113),Z6563,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3828,(R Z7310 u88 88),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z4887 u42 42),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2352,(R Z5963 u82 82),Z2352,Z2352⟩,⟨Z3112,Z6735,Z3112,Z3112⟩⟩,⟨⟨Z718,(R Z4156 u102 102),(R Z7536 u88 88),Z718⟩,⟨Z1631,Z5187,Z1631,Z1631⟩,⟨(R u113 Z2536 113),Z6136,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3247 63),Z6859,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3467,(R Z7047 u82 82),(R u65 Z130 65)⟩,⟨(R u20 Z983 20),Z4546,Z7774,(R u20 Z983 20)⟩,⟨Z1943,(R Z5717 u102 102),Z1943,Z1943⟩,⟨(R u86 Z2788 86),(R Z6386 u88 88),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R Z377 u40 40),Z3686,(R Z7223 u82 82),(R Z377 u40 40)⟩,⟨(R u90 Z1264 90),(R Z4761 u42 42),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2186 u108 108),(R Z5821 u42 42),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R Z2990 u26 26) u42 42),Z6608,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z3868,Z7351,(R (R u76 Z613 76) u108 108)⟩,⟨Z1473,Z5098,Z1473,Z1473⟩,⟨Z2381,Z6007,Z2381,Z2381⟩,⟨(R u127 Z3152 127),(R Z6761 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4322,Z7591,(R u79 Z745 79)⟩,⟨Z1712,(R Z5473 u102 102),Z1712,Z1712⟩,⟨(R u113 Z2569 113),(R (R Z6177 u82 82) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3264,(R (R Z6903 u82 82) u88 88),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3300 127),(R Z6955 u88 88),(R u65 Z22 65)⟩,⟨(R u79 Z786 79),Z4428,Z7656,(R u79 Z786 79)⟩,⟨(R u100 Z1799 100),Z5503,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2645,(R Z6218 u82 82),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z232 65),Z3559,Z7101,(R u65 Z232 65)⟩,⟨(R u86 Z1058 86),(R Z4620 u102 102),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u104 (R u100 Z2063 100) 104),Z5738,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u127 Z2849 127),Z6443,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3745,(R Z7251 u82 82),(R u65 Z446 65)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z4847,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u44 (R (R (R Z2264 u12 12) u36 36) u42 42) 44),(R Z5846 u42 42),(R u44 (R (R (R Z2264 u12 12) u36 36) u42 42) 44),(R u44 (R (R (R Z2264 u12 12) u36 36) u42 42) 44)⟩,⟨(R u63 Z3019 63),Z6691,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z671,Z4002,Z7440,Z671⟩,⟨(R u86 Z1534 86),Z5147,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6064,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3200,(R Z6804 u88 88),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3357,Z6991,(R u1 Z40 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4480 u102 102),Z7704,(R (R Z889 u22 22) u26 26)⟩,⟨Z1873,(R Z5623 u102 102),Z1873,Z1873⟩,⟨(R u49 Z2706 49),Z6264,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u86 Z276 86),Z3617,(R Z7175 u82 82),(R u86 Z276 86)⟩,⟨Z1142,(R Z4668 u42 42),Z1142,Z1142⟩,⟨(R Z2108 u42 42),(R Z5791 u102 102),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u104 Z2891 104),Z6524,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u90 Z495 90),Z3793,(R Z7287 u82 82),(R u90 Z495 90)⟩,⟨Z1383,(R Z4874 u102 102),Z1383,Z1383⟩,⟨Z2329,Z5863,Z2329,Z2329⟩,⟨Z3071,Z6720,Z3071,Z3071⟩⟩,⟨⟨Z702,Z4038,(R Z7510 u88 88),Z702⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5172 u42 42),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2524 49),(R Z6104 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3225,Z6826,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3417,Z7025,(R u1 Z92 1)⟩,⟨(R u20 Z971 20),Z4524,Z7744,(R u20 Z971 20)⟩,⟨(R Z1919 u102 102),(R Z5674 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2753,(R Z6356 u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u79 Z340 79),Z3663,(R (R Z7205 u82 82) u88 88),(R u79 Z340 79)⟩,⟨Z1192,Z4718,Z1192,Z1192⟩,⟨Z2168,(R Z5809 u102 102),Z2168,Z2168⟩,⟨(R u113 Z2952 113),Z6568,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z551 79),Z3832,(R Z7317 u88 88),(R u79 Z551 79)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z4891,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2362,Z5972,Z2362,Z2362⟩,⟨(R Z3120 u108 108),Z6745,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z722,Z4168,(R Z7545 u88 88),Z722⟩,⟨Z1655,Z5192,Z1655,Z1655⟩,⟨Z2541,Z6148,Z2541,Z2541⟩,⟨(R u127 Z3251 127),Z6871,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3493,(R Z7052 u82 82),(R u20 Z153 20)⟩,⟨(R u20 Z987 20),(R Z4592 u102 102),Z7815,(R u20 Z987 20)⟩,⟨(R Z1950 u40 40),(R Z5721 u102 102),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u86 Z2797 86),(R Z6391 u88 88),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u104 Z383 104),Z3701,(R Z7227 u82 82),(R u104 Z383 104)⟩,⟨(R u90 Z1271 90),Z4767,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u44 Z2191 44),Z5825,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u90 Z2995 90),Z6620,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z3878,Z7361,(R (R u76 Z617 76) u108 108)⟩,⟨Z1496,(R Z5118 u102 102),Z1496,Z1496⟩,⟨Z2390,Z6017,Z2390,Z2390⟩,⟨(R u127 Z3163 127),Z6767,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4328,Z7601,(R u79 Z749 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5477 u102 102),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2575 113),(R Z6183 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3268 63),(R Z6908 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z3273 63),(R Z6915 u82 82),(R u1 Z5 1)⟩,⟨(R u79 Z754 79),Z4348,Z7620,(R u79 Z754 79)⟩,⟨Z1765,Z5484,Z1765,Z1765⟩,⟨(R u49 Z2606 49),(R Z6194 u82 82),(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z3517,(R Z7083 u88 88),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u20 Z994 20),(R Z4600 u102 102),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R Z1999 u40 40),Z5726,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u63 Z2814 63),(R Z6399 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z408 1),Z3726,(R Z7236 u82 82),(R u1 Z408 1)⟩,⟨(R u90 Z1320 90),Z4807,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u44 Z2199 44),Z5830,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3003,Z6628,Z3003,Z3003⟩⟩,⟨⟨(R u15 Z634 15),Z3885,Z7376,(R u15 Z634 15)⟩,⟨Z1504,Z5134,Z1504,Z1504⟩,⟨(R Z2398 u102 102),Z6027,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3177,Z6776,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3320,Z6972,(R u65 Z27 65)⟩,⟨(R u79 (R u76 Z791 76) 79),Z4450,Z7683,(R u79 (R u76 Z791 76) 79)⟩,⟨(R u100 Z1847 100),Z5587,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u20 Z2665 20),(R Z6224 u82 82),(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨Z244,Z3579,Z7125,Z244⟩,⟨(R u86 Z1112 86),Z4638,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z5744,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨Z2860,Z6456,Z2860,Z2860⟩⟩,⟨⟨Z455,Z3759,(R Z7257 u82 82),Z455⟩,⟨Z1355,Z4853,Z1355,Z1355⟩,⟨Z2303,(R Z5851 u42 42),Z2303,Z2303⟩,⟨(R u63 Z3037 63),Z6700,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z685,(R Z4016 u102 102),(R Z7491 u88 88),Z685⟩,⟨(R u90 Z1539 90),(R Z5161 u102 102),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R Z2503 u108 108),Z6080,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3211,Z6809,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3378,Z6998,(R u1 Z45 1)⟩,⟨Z935,Z4498,Z7719,Z935⟩,⟨Z1886,(R Z5654 u102 102),Z1886,Z1886⟩,⟨(R u49 Z2719 49),Z6284,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u86 Z290 86),Z3633,(R Z7180 u82 82),(R u86 Z290 86)⟩,⟨Z1171,Z4688,Z1171,Z1171⟩,⟨Z2115,(R (R Z5797 u42 42) u102 102),Z2115,Z2115⟩,⟨(R Z2907 u88 88),Z6545,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u76 Z500 76),Z3813,(R Z7293 u88 88),(R u76 Z500 76)⟩,⟨Z1393,Z4879,Z1393,Z1393⟩,⟨Z2343,Z5882,Z2343,Z2343⟩,⟨(R u44 Z3087 44),Z6727,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z711,Z4130,(R Z7519 u88 88),Z711⟩,⟨Z1606,(R Z5177 u42 42),Z1606,Z1606⟩,⟨(R u113 Z2529 113),Z6119,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3232 63),Z6840,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3455,(R Z7037 u82 82),(R u65 Z116 65)⟩,⟨(R u20 Z976 20),Z4536,Z7757,(R u20 Z976 20)⟩,⟨Z1930,(R Z5689 u42 42),Z1930,Z1930⟩,⟨Z2767,(R Z6366 u88 88),Z2767,Z2767⟩⟩,⟨⟨Z349,Z3671,(R (R Z7212 u82 82) u88 88),Z349⟩,⟨Z1235,Z4726,Z1235,Z1235⟩,⟨Z2179,(R Z5814 u102 102),Z2179,Z2179⟩,⟨Z2961,Z6587,Z2961,Z2961⟩⟩,⟨⟨(R u76 Z594 76),Z3848,Z7330,(R u76 Z594 76)⟩,⟨Z1452,Z4901,Z1452,Z1452⟩,⟨(R Z2370 u42 42),Z5980,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u63 Z3125 63),(R Z6752 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4176,(R Z7564 u88 88),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5455 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2546 49),Z6163,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3256 127),Z6882,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3293 127),Z6929,(R u1 Z9 1)⟩,⟨(R u15 Z760 15),Z4358,Z7631,(R u15 Z760 15)⟩,⟨(R Z1787 u36 36),(R Z5490 u42 42),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2623 113),(R Z6199 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3525,(R Z7087 u88 88),(R u1 Z201 1)⟩,⟨(R Z1045 u22 22),(R Z4608 u102 102),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u104 Z2006 104),Z5731,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z2826 63),Z6411,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z424 1),Z3733,(R Z7242 u82 82),(R u1 Z424 1)⟩,⟨(R u90 Z1327 90),Z4811,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R Z2236 u108 108),(R Z5839 u42 42),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u90 Z3007 90),Z6664,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u79 Z648 79),Z3931,(R Z7400 u88 88),(R u79 Z648 79)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5139 u102 102),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6035 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3188,(R Z6795 u88 88),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3325,Z6982,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4464,Z7689,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u100 Z1854 100),(R Z5601 u42 42),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u100 Z2681 100),(R Z6230 u82 82),(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨Z258,Z3598,Z7134,Z258⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z4652 u42 42),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2083,Z5748,Z2083,Z2083⟩,⟨Z2881,Z6488,Z2881,Z2881⟩⟩,⟨⟨(R (R (R Z483 u12 12) u26 26) u42 42),Z3763,(R Z7266 u82 82),(R (R (R Z483 u12 12) u26 26) u42 42)⟩,⟨Z1364,Z4857,Z1364,Z1364⟩,⟨Z2316,Z5855,Z2316,Z2316⟩,⟨(R u127 Z3051 127),Z6708,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z691,(R Z4024 u42 42),(R Z7500 u88 88),Z691⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z5165 u42 42),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u49 Z2512 49),Z6094,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3217,Z6815,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3394,Z7005,(R u65 Z66 65)⟩,⟨Z962,Z4510,Z7730,Z962⟩,⟨Z1896,Z5658,Z1896,Z1896⟩,⟨(R u113 Z2733 113),Z6311,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3641,(R Z7187 u82 82),(R u15 Z308 15)⟩,⟨(R Z1180 u88 88),Z4698,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2122,(R (R Z5801 u42 42) u102 102),Z2122,Z2122⟩,⟨(R u49 Z2920 49),Z6556,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z512,Z3823,(R Z7307 u88 88),Z512⟩,⟨(R u20 Z1403 20),(R Z4884 u42 42),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2348,Z5959,Z2348,Z2348⟩,⟨Z3099,(R Z6731 u82 82),Z3099,Z3099⟩⟩,⟨⟨Z715,Z4146,(R Z7528 u88 88),Z715⟩,⟨Z1628,Z5183,Z1628,Z1628⟩,⟨(R u113 Z2533 113),Z6131,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3239 63),Z6848,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3462,(R Z7043 u82 82),(R u65 Z127 65)⟩,⟨(R u20 Z980 20),Z4542,Z7766,(R u20 Z980 20)⟩,⟨Z1934,Z5704,Z1934,Z1934⟩,⟨(R Z2778 u22 22),(R Z6372 u88 88),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z374,Z3680,(R Z7218 u82 82),Z374⟩,⟨(R Z1259 u26 26),Z4756,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2183 u108 108),(R Z5818 u42 42),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z2986 u42 42),Z6592,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u76 Z605 76),Z3861,Z7345,(R u76 Z605 76)⟩,⟨Z1465,Z5091,Z1465,Z1465⟩,⟨Z2377,Z5996,Z2377,Z2377⟩,⟨(R u63 Z3138 63),(R Z6756 u82 82),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4186,Z7572,(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5461,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2550 49),(R Z6172 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3260 127),Z6893,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3297 127),(R Z6950 u88 88),(R u65 Z19 65)⟩,⟨(R u15 Z767 15),Z4366,Z7644,(R u15 Z767 15)⟩,⟨(R u100 Z1796 100),Z5494,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2634 113),(R Z6204 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3543,(R Z7094 u88 88),(R u65 Z225 65)⟩,⟨(R u86 Z1052 86),(R Z4615 u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2029,(R Z5735 u42 42),Z2029,Z2029⟩,⟨(R u127 Z2841 127),Z6428,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3739,(R Z7247 u82 82),(R u65 Z437 65)⟩,⟨(R u90 (R Z1336 u82 82) 90),Z4838,(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨Z2241,(R Z5843 u42 42),Z2241,Z2241⟩,⟨(R u90 Z3011 90),Z6670,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u79 Z659 79),Z3992,(R Z7409 u88 88),(R u79 Z659 79)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5144,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6052,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3197,(R Z6800 u88 88),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3341,Z6988,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4471,Z7696,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R (R Z5618 u42 42) u102 102),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u100 Z2690 100),Z6248,(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R Z270 u22 22),Z3614,Z7167,(R Z270 u22 22)⟩,⟨Z1129,(R Z4662 u42 42),Z1129,Z1129⟩,⟨(R Z2104 u42 42),Z5752,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z2885 u40 40),Z6496,(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z3771,(R Z7271 u82 82),(R u90 (R u76 Z488 76) 90)⟩,⟨Z1375,(R Z4870 u102 102),Z1375,Z1375⟩,⟨Z2326,Z5859,Z2326,Z2326⟩,⟨(R u127 Z3062 127),Z6715,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z695,Z4032,(R Z7504 u88 88),Z695⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5169,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2519 49),Z6100,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3222,Z6821,Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z88,Z3403,Z7014,Z88⟩,⟨(R Z966 u84 84),(R Z4519 u102 102),Z7739,(R Z966 u84 84)⟩,⟨Z1913,Z5662,Z1913,Z1913⟩,⟨(R u113 Z2744 113),Z6336,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3647,(R (R Z7202 u82 82) u88 88),(R u79 Z331 79)⟩,⟨(R u20 Z1189 20),Z4710,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2134,(R Z5805 u102 102),Z2134,Z2134⟩,⟨(R u113 Z2943 113),Z6564,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3829,(R Z7312 u88 88),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u90 Z1424 90),(R Z4888 u42 42),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2356,(R Z5964 u82 82),Z2356,Z2356⟩,⟨Z3115,Z6737,Z3115,Z3115⟩⟩,⟨⟨Z719,Z4158,(R Z7542 u88 88),Z719⟩,⟨Z1645,Z5188,Z1645,Z1645⟩,⟨(R u113 Z2537 113),Z6139,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3248 127),Z6860,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨Z139,Z3488,(R Z7049 u82 82),Z139⟩,⟨(R u20 Z984 20),Z4548,Z7806,(R u20 Z984 20)⟩,⟨Z1944,(R (R Z5718 u42 42) u102 102),Z1944,Z1944⟩,⟨Z2790,(R Z6387 u88 88),Z2790,Z2790⟩⟩,⟨⟨(R Z378 u40 40),Z3688,(R Z7224 u82 82),(R Z378 u40 40)⟩,⟨(R u90 Z1265 90),Z4764,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2187,(R Z5822 u42 42),Z2187,Z2187⟩,⟨(R (R Z2991 u26 26) u42 42),Z6615,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z3873,Z7358,(R (R u76 Z614 76) u108 108)⟩,⟨Z1491,Z5099,Z1491,Z1491⟩,⟨Z2384,Z6008,Z2384,Z2384⟩,⟨(R u127 Z3153 127),(R Z6762 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4325,Z7594,(R u79 Z746 79)⟩,⟨(R (R Z1733 u36 36) u42 42),(R (R Z5474 u42 42) u102 102),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u113 Z2570 113),(R (R Z6178 u82 82) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3265 63),(R Z6904 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3316,(R Z6956 u88 88),(R u65 Z23 65)⟩,⟨(R u79 Z787 79),(R Z4434 u102 102),Z7663,(R u79 Z787 79)⟩,⟨(R u100 Z1800 100),Z5505,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2647,(R Z6219 u82 82),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z233 65),Z3560,Z7104,(R u65 Z233 65)⟩,⟨(R u86 Z1059 86),(R Z4624 u42 42),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u104 Z2064 104),Z5739,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z2850 127),Z6444,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3746,(R Z7253 u82 82),(R u65 Z447 65)⟩,⟨(R u90 (R Z1340 u82 82) 90),Z4848,(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨(R u44 (R (R (R Z2266 u12 12) u36 36) u42 42) 44),(R Z5847 u42 42),(R u44 (R (R (R Z2266 u12 12) u36 36) u42 42) 44),(R u44 (R (R (R Z2266 u12 12) u36 36) u42 42) 44)⟩,⟨(R u63 Z3023 63),Z6692,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z678,Z4006,Z7450,Z678⟩,⟨(R u86 Z1535 86),(R Z5157 u102 102),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2454,Z6067,Z2454,Z2454⟩,⟨Z3201,(R Z6805 u88 88),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3359,Z6992,(R u1 Z41 1)⟩,⟨Z917,(R Z4488 u42 42),Z7706,Z917⟩,⟨Z1874,(R Z5634 u42 42),Z1874,Z1874⟩,⟨(R u49 Z2707 49),Z6272,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u86 Z281 86),Z3618,(R Z7176 u82 82),(R u86 Z281 86)⟩,⟨Z1153,(R Z4672 u42 42),Z1153,Z1153⟩,⟨Z2109,(R Z5792 u102 102),Z2109,Z2109⟩,⟨Z2896,Z6535,Z2896,Z2896⟩⟩,⟨⟨(R u76 Z496 76),Z3794,(R Z7288 u82 82),(R u76 Z496 76)⟩,⟨Z1388,(R Z4875 u102 102),Z1388,Z1388⟩,⟨Z2330,Z5865,Z2330,Z2330⟩,⟨(R u44 Z3074 44),Z6721,(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨Z705,Z4040,(R Z7511 u88 88),Z705⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5173 u42 42),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2525 113),Z6108,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3226,Z6827,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3418,Z7031,(R u1 Z101 1)⟩,⟨(R u20 Z972 20),(R Z4528 u42 42),Z7745,(R u20 Z972 20)⟩,⟨(R Z1920 u102 102),(R Z5676 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2755,(R Z6360 u88 88),Z2755,Z2755⟩⟩,⟨⟨(R u79 Z341 79),Z3665,(R (R Z7206 u82 82) u88 88),(R u79 Z341 79)⟩,⟨(R u20 Z1199 20),Z4720,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2169,(R Z5810 u102 102),Z2169,Z2169⟩,⟨(R u113 Z2953 113),Z6571,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z555 79),Z3842,(R Z7318 u88 88),(R u79 Z555 79)⟩,⟨(R u90 Z1433 90),Z4894,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2363,(R Z5974 u88 88),Z2363,Z2363⟩,⟨(R Z3121 u108 108),Z6747,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z723,Z4170,(R Z7554 u88 88),Z723⟩,⟨(R Z1656 u88 88),(R Z5436 u42 42),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2542 49),Z6155,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3252 127),Z6873,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3495,(R Z7054 u88 88),(R (R Z163 u12 12) u36 36)⟩,⟨(R u20 Z988 20),(R (R Z4593 u42 42) u102 102),Z7817,(R u20 Z988 20)⟩,⟨Z1977,(R Z5722 u102 102),Z1977,Z1977⟩,⟨(R Z2800 u102 102),(R Z6392 u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u104 Z392 104),Z3703,(R Z7228 u82 82),(R u104 Z392 104)⟩,⟨Z1287,Z4802,Z1287,Z1287⟩,⟨(R u44 Z2192 44),Z5826,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z2997,Z6622,Z2997,Z2997⟩⟩,⟨⟨Z618,Z3879,Z7371,Z618⟩,⟨Z1497,Z5125,Z1497,Z1497⟩,⟨Z2393,Z6019,Z2393,Z2393⟩,⟨(R u127 Z3164 127),Z6768,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4334 u102 102),Z7602,(R u79 Z750 79)⟩,⟨(R Z1737 u42 42),(R Z5478 u102 102),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2593 u82 82),(R Z6184 u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u63 Z3269 63),(R Z6909 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u63 Z3274 63),(R Z6916 u82 82),(R u1 Z6 1)⟩,⟨(R u79 Z755 79),Z4350,Z7622,(R u79 Z755 79)⟩,⟨Z1782,Z5487,Z1782,Z1782⟩,⟨(R u49 Z2610 49),(R Z6195 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z3521,(R Z7084 u88 88),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u20 Z995 20),(R Z4602 u102 102),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z2001 u40 40),Z5727,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2815 63),(R Z6400 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z414 1),Z3727,(R Z7237 u82 82),(R u1 Z414 1)⟩,⟨(R u90 Z1321 90),Z4808,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2229,Z5831,Z2229,Z2229⟩,⟨(R u90 Z3004 90),Z6659,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z645 79),Z3886,Z7393,(R u79 Z645 79)⟩,⟨Z1510,Z5135,Z1510,Z1510⟩,⟨(R Z2399 u102 102),Z6028,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3182,Z6790,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3321,Z6974,(R u65 Z28 65)⟩,⟨(R u79 Z792 79),Z4454,Z7685,(R u79 Z792 79)⟩,⟨(R u100 Z1848 100),(R Z5589 u102 102),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2668 u36 36),(R Z6226 u82 82),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨Z247,Z3589,Z7128,Z247⟩,⟨(R u86 Z1122 86),Z4644,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z5745,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨Z2870,Z6460,Z2870,Z2870⟩⟩,⟨⟨Z459,Z3760,(R Z7259 u82 82),Z459⟩,⟨Z1356,Z4854,Z1356,Z1356⟩,⟨Z2304,(R Z5852 u42 42),Z2304,Z2304⟩,⟨(R u127 Z3045 127),Z6703,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z688,Z4018,(R Z7495 u88 88),Z688⟩,⟨(R u86 Z1540 86),(R Z5162 u102 102),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2509 49),Z6087,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3212,Z6810,Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3380,Z6999,(R u65 Z62 65)⟩,⟨Z937,Z4500,Z7720,Z937⟩,⟨Z1892,Z5655,Z1892,Z1892⟩,⟨(R u113 Z2727 113),Z6292,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3635,(R Z7184 u82 82),(R Z295 u102 102)⟩,⟨(R Z1176 u88 88),Z4692,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2116,(R (R Z5798 u42 42) u102 102),Z2116,Z2116⟩,⟨Z2912,Z6547,Z2912,Z2912⟩⟩,⟨⟨(R u90 (R u76 Z501 76) 90),Z3814,Z7296,(R u90 (R u76 Z501 76) 90)⟩,⟨Z1394,Z4880,Z1394,Z1394⟩,⟨Z2344,Z5942,Z2344,Z2344⟩,⟨(R u44 Z3088 44),Z6728,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨Z712,Z4138,(R Z7521 u88 88),Z712⟩,⟨Z1617,Z5178,Z1617,Z1617⟩,⟨(R u113 Z2530 113),Z6120,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3234 63),Z6844,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3456,(R (R Z7039 u82 82) u88 88),(R u65 Z117 65)⟩,⟨(R u20 Z977 20),Z4538,Z7758,(R u20 Z977 20)⟩,⟨Z1931,(R Z5690 u42 42),Z1931,Z1931⟩,⟨Z2774,(R Z6367 u88 88),Z2774,Z2774⟩⟩,⟨⟨Z353,Z3672,(R (R Z7213 u82 82) u88 88),Z353⟩,⟨Z1247,Z4728,Z1247,Z1247⟩,⟨Z2180,(R Z5815 u102 102),Z2180,Z2180⟩,⟨Z2965,Z6588,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z599 76),Z3849,Z7339,(R u76 Z599 76)⟩,⟨Z1454,Z4902,Z1454,Z1454⟩,⟨(R Z2371 u42 42),Z5991,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u63 Z3127 63),(R Z6753 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4178,(R Z7565 u88 88),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5457 u42 42),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2547 49),Z6164,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3257 127),(R Z6884 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3294 127),(R Z6947 u88 88),(R u1 Z12 1)⟩,⟨(R u15 Z761 15),Z4360,Z7639,(R u15 Z761 15)⟩,⟨(R Z1788 u36 36),(R Z5491 u42 42),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2624 113),(R Z6200 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3536,(R Z7091 u88 88),(R u1 Z211 1)⟩,⟨(R Z1046 u22 22),(R Z4610 u102 102),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u104 Z2007 104),(R Z5732 u42 42),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2834 127),Z6412,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3735,(R Z7244 u82 82),(R u1 Z426 1)⟩,⟨(R u90 Z1330 90),Z4812,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R Z2237 u108 108),(R Z5840 u42 42),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3008,Z6667,Z3008,Z3008⟩⟩,⟨⟨(R u79 Z656 79),Z3978,(R Z7403 u88 88),(R u79 Z656 79)⟩,⟨(R u90 Z1527 90),Z5140,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6036 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3194,(R Z6796 u88 88),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3326,Z6983,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4466,Z7691,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z5602,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨Z2684,(R Z6231 u82 82),Z2684,Z2684⟩⟩,⟨⟨Z260,Z3602,Z7135,Z260⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z4656 u42 42),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2095,Z5749,Z2095,Z2095⟩,⟨(R Z2882 u40 40),Z6490,(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z3764,(R Z7268 u82 82),(R (R Z484 u26 26) u42 42)⟩,⟨Z1366,Z4858,Z1366,Z1366⟩,⟨Z2317,Z5856,Z2317,Z2317⟩,⟨(R u127 Z3056 127),Z6711,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z692,Z4026,(R Z7501 u88 88),Z692⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5166,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u49 Z2514 49),Z6095,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3218,Z6817,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3395,Z7007,(R u65 Z68 65)⟩,⟨Z963,Z4512,Z7731,Z963⟩,⟨Z1897,Z5659,Z1897,Z1897⟩,⟨(R u113 Z2738 113),Z6312,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3642,(R (R Z7188 u82 82) u88 88),(R u15 Z309 15)⟩,⟨Z1181,Z4704,Z1181,Z1181⟩,⟨Z2130,(R Z5802 u102 102),Z2130,Z2130⟩,⟨(R u49 Z2921 49),Z6559,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z531 15),Z3826,(R Z7308 u88 88),(R u15 Z531 15)⟩,⟨(R u20 Z1412 20),(R Z4885 u42 42),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2350,Z5960,Z2350,Z2350⟩,⟨Z3106,Z6732,Z3106,Z3106⟩⟩,⟨⟨Z716,Z4148,(R Z7529 u88 88),Z716⟩,⟨Z1629,Z5185,Z1629,Z1629⟩,⟨(R u113 Z2534 113),Z6132,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3241 63),Z6853,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3464,(R Z7044 u82 82),(R u65 Z128 65)⟩,⟨(R u20 Z981 20),Z4543,Z7767,(R u20 Z981 20)⟩,⟨Z1941,Z5706,Z1941,Z1941⟩,⟨Z2781,(R Z6378 u88 88),Z2781,Z2781⟩⟩,⟨⟨(R Z375 u40 40),Z3682,(R Z7219 u82 82),(R Z375 u40 40)⟩,⟨(R Z1260 u26 26),Z4757,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2184 u108 108),(R Z5819 u42 42),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R Z2988 u26 26) u42 42),Z6595,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R u76 Z608 76),Z3864,Z7349,(R u76 Z608 76)⟩,⟨Z1470,(R Z5093 u102 102),Z1470,Z1470⟩,⟨Z2378,Z5999,Z2378,Z2378⟩,⟨(R u63 Z3140 63),(R Z6758 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4188,Z7584,(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5462,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2551 49),(R Z6174 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3261 127),Z6899,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3298 127),(R Z6951 u88 88),(R u65 Z20 65)⟩,⟨(R u15 Z768 15),Z4422,Z7649,(R u15 Z768 15)⟩,⟨(R u100 Z1797 100),Z5498,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2635 113),(R Z6210 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3553,Z7095,(R u65 Z226 65)⟩,⟨(R u86 Z1053 86),(R Z4616 u102 102),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z5736 u42 42),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u127 Z2846 127),Z6436,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3741,(R Z7248 u82 82),(R u65 Z440 65)⟩,⟨(R u90 Z1337 90),(R Z4840 u102 102),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u44 Z2248 44),(R Z5844 u42 42),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3012,Z6671,Z3012,Z3012⟩⟩,⟨⟨(R u79 Z660 79),Z3998,(R Z7410 u88 88),(R u79 Z660 79)⟩,⟨(R u90 Z1532 90),Z5145,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6056,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3198,(R Z6802 u88 88),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3351,Z6989,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4472,Z7697,(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z5619 u102 102),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R Z2695 u84 84),Z6256,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R Z272 u22 22),Z3615,Z7171,(R Z272 u22 22)⟩,⟨Z1130,(R Z4663 u42 42),Z1130,Z1130⟩,⟨(R Z2105 u42 42),(R (R Z5789 u42 42) u102 102),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2886,Z6497,Z2886,Z2886⟩⟩,⟨⟨(R u76 Z489 76),Z3773,(R Z7280 u82 82),(R u76 Z489 76)⟩,⟨Z1376,(R Z4872 u102 102),Z1376,Z1376⟩,⟨Z2327,Z5860,Z2327,Z2327⟩,⟨(R u127 Z3063 127),(R Z6717 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z696,Z4034,(R Z7506 u88 88),Z696⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5170,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2520 49),(R Z6102 u82 82),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3223,Z6823,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3412,Z7015,(R u1 Z90 1)⟩,⟨(R Z967 u84 84),(R Z4520 u102 102),Z7740,(R Z967 u84 84)⟩,⟨Z1917,(R Z5672 u102 102),Z1917,Z1917⟩,⟨(R u113 Z2745 113),Z6340,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3651,(R (R Z7203 u82 82) u88 88),(R u79 Z334 79)⟩,⟨Z1190,Z4712,Z1190,Z1190⟩,⟨Z2135,(R Z5806 u102 102),Z2135,Z2135⟩,⟨(R u113 Z2946 113),Z6566,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3830,(R Z7314 u88 88),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u76 Z1426 76),Z4889,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2357,Z5966,Z2357,Z2357⟩,⟨(R Z3118 u108 108),Z6738,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z720,Z4160,(R Z7543 u88 88),Z720⟩,⟨(R Z1653 u88 88),Z5189,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2538 113),Z6140,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3249 127),Z6861,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨Z141,Z3489,(R Z7050 u82 82),Z141⟩,⟨(R u20 Z985 20),Z4550,Z7812,(R u20 Z985 20)⟩,⟨(R Z1945 u40 40),(R Z5719 u102 102),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u86 Z2792 86),(R Z6388 u88 88),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R Z379 u40 40),Z3697,(R Z7225 u82 82),(R Z379 u40 40)⟩,⟨(R u90 Z1267 90),Z4765,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2188 u108 108),Z5823,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2992,Z6616,Z2992,Z2992⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z3874,Z7359,(R (R u76 Z615 76) u108 108)⟩,⟨Z1494,Z5101,Z1494,Z1494⟩,⟨Z2386,Z6015,Z2386,Z2386⟩,⟨(R u127 Z3154 127),(R Z6763 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4326,Z7595,(R u79 Z747 79)⟩,⟨(R (R Z1734 u36 36) u42 42),(R Z5475 u102 102),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u113 Z2572 113),(R (R Z6180 u82 82) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3266 63),(R Z6905 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3317,(R Z6957 u88 88),(R u65 Z24 65)⟩,⟨(R u79 Z788 79),(R Z4436 u102 102),Z7665,(R u79 Z788 79)⟩,⟨Z1808,Z5506,Z1808,Z1808⟩,⟨Z2652,(R Z6220 u82 82),Z2652,Z2652⟩⟩,⟨⟨(R u65 Z237 65),Z3561,Z7115,(R u65 Z237 65)⟩,⟨Z1075,Z4628,Z1075,Z1075⟩,⟨(R u104 Z2065 104),Z5740,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z2852 127),Z6448,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3749,(R Z7254 u82 82),(R u65 Z449 65)⟩,⟨Z1341,(R Z4850 u102 102),Z1341,Z1341⟩,⟨(R u44 (R (R (R Z2268 u12 12) u36 36) u42 42) 44),(R Z5848 u42 42),(R u44 (R (R (R Z2268 u12 12) u36 36) u42 42) 44),(R u44 (R (R (R Z2268 u12 12) u36 36) u42 42) 44)⟩,⟨(R u63 Z3024 63),Z6695,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z679,Z4007,Z7458,Z679⟩,⟨Z1536,(R (R Z5158 u42 42) u102 102),Z1536,Z1536⟩,⟨(R Z2478 u40 40),Z6068,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3203,Z6806,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3372,Z6993,(R u1 Z42 1)⟩,⟨(R u20 Z922 20),Z4492,Z7709,(R u20 Z922 20)⟩,⟨Z1875,(R Z5635 u42 42),Z1875,Z1875⟩,⟨(R u49 Z2712 49),Z6280,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z284,Z3619,(R Z7177 u82 82),Z284⟩,⟨Z1154,Z4676,Z1154,Z1154⟩,⟨Z2110,(R Z5794 u102 102),Z2110,Z2110⟩,⟨(R u104 Z2897 104),Z6536,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z3797,(R Z7290 u82 82),(R u90 (R u76 Z497 76) 90)⟩,⟨Z1389,(R Z4876 u42 42),Z1389,Z1389⟩,⟨Z2331,Z5868,Z2331,Z2331⟩,⟨(R u44 Z3079 44),Z6722,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z706,Z4044,(R Z7512 u88 88),Z706⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5174 u42 42),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2526 113),(R Z6114 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3227,Z6829,Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3420,Z7032,(R u1 Z103 1)⟩,⟨(R u20 Z973 20),Z4530,Z7746,(R u20 Z973 20)⟩,⟨(R Z1922 u102 102),(R Z5677 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2756,(R Z6362 u88 88),Z2756,Z2756⟩⟩,⟨⟨(R u79 Z343 79),Z3666,(R (R Z7207 u82 82) u88 88),(R u79 Z343 79)⟩,⟨(R u20 Z1200 20),Z4721,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2170,(R Z5811 u102 102),Z2170,Z2170⟩,⟨(R u113 Z2955 113),Z6572,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z556 79),Z3843,(R Z7319 u88 88),(R u79 Z556 79)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z4898,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2364,(R Z5975 u88 88),Z2364,Z2364⟩,⟨(R Z3122 u108 108),(R Z6748 u82 82),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z726 15),Z4172,(R Z7561 u88 88),(R u15 Z726 15)⟩,⟨(R Z1657 u88 88),Z5443,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2543 49),Z6156,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3253 127),Z6878,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3496,Z7065,(R u76 Z172 76)⟩,⟨(R u20 Z989 20),(R (R Z4596 u42 42) u102 102),Z7849,(R u20 Z989 20)⟩,⟨Z1989,(R Z5723 u102 102),Z1989,Z1989⟩,⟨Z2806,(R Z6394 u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u104 Z394 104),Z3704,(R Z7230 u82 82),(R u104 Z394 104)⟩,⟨(R u90 Z1315 90),(R Z4804 u102 102),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u44 Z2193 44),Z5827,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u90 Z2998 90),Z6623,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u15 Z621 15),Z3880,Z7373,(R u15 Z621 15)⟩,⟨Z1499,Z5127,Z1499,Z1499⟩,⟨(R Z2395 u102 102),Z6020,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3165 127),Z6769,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4336 u102 102),Z7604,(R u79 Z751 79)⟩,⟨(R u100 Z1752 100),(R Z5479 u102 102),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2594,(R Z6186 u82 82),Z2594,Z2594⟩,⟨(R u63 Z3270 63),(R Z6911 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36151 ok36151)
