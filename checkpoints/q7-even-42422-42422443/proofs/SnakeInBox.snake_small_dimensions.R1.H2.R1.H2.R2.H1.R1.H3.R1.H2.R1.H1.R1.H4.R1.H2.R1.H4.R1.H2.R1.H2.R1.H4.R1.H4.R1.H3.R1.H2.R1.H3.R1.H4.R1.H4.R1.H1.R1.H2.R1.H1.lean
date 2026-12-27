import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s36119 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178857) (lf 13288128548) (lf 57349)) (node (lf 221207) (lf 1117005970372755534) (lf 221207) (lf 221207)) (node (lf 8634058123378647646346) (lf 1117004865827602478) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8121147495) (lf 15838576735) (lf 8121147495) (lf 8121147495))) (node (node (lf 40133852209157) (lf 107214597963792) (lf 972888581595545642) (lf 40133852209157)) (node (lf 58827831894059) (lf 1116992771199516688) (lf 58827831894059) (lf 58827831894059)) (node (lf 135804116164807) (lf 9298077849736501100602) (lf 135804116164807) (lf 135804116164807)) (node (lf 14020102025499227553852) (lf 8560136001704948105224) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 1204243) (lf 1008913529384468508) (lf 7453367414664683094076) (lf 1204243)) (node (lf 35737953558553) (lf 8264961083723387158552) (lf 35737953558553) (lf 35737953558553)) (node (lf 1990891) (lf 105015306608690) (lf 1990891) (lf 1990891)) (node (lf 3408145) (lf 8707691942095406694412) (lf 3408145) (lf 3408145))) (node (node (lf 10330428900450345598984) (lf 107214866546746) (lf 115462277578826) (lf 10330428900450345598984)) (node (lf 96718788228421268288241696) (lf 927827290380304412) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15772246187) (lf 12819152934) (lf 15772246187) (lf 15772246187)) (node (lf 3350935) (lf 107762072190996) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335431) (lf 3539313) (lf 1062977062656868388) (lf 1335431)) (node (lf 1318945) (lf 1117015865977405536) (lf 1318945) (lf 1318945)) (node (lf 130305886822541) (lf 1135030259721961518) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577650871) (lf 8559919828922833928200) (lf 16577650871) (lf 16577650871))) (node (node (lf 2885902347) (lf 10939662352) (lf 8707746006181656166450) (lf 2885902347)) (node (lf 61026049810471) (lf 112155286896656) (lf 61026049810471) (lf 61026049810471)) (node (lf 1117015867454570648) (lf 981896874993221696) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 115457138689183988937637950) (lf 111059801817096) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12013756563) (lf 13086752814) (lf 14497054780) (lf 12013756563)) (node (lf 16711622809) (lf 1116976278525181976) (lf 16711622809) (lf 16711622809)) (node (lf 6778560549) (lf 945860934235734024) (lf 6778560549) (lf 6778560549)) (node (lf 3490077) (lf 972886380558991372) (lf 3490077) (lf 3490077))) (node (node (lf 7969822190145161576596) (lf 112161125400640) (lf 15839461484) (lf 7969822190145161576596)) (node (lf 6778626117) (lf 963856089681149980) (lf 6778626117) (lf 6778626117)) (node (lf 15906676941) (lf 891817741928415288) (lf 15906676941) (lf 15906676941)) (node (lf 3342663) (lf 1062968269248233492) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483200005) (lf 3506557) (lf 882796794214907942) (lf 2483200005)) (node (lf 303139) (lf 918817891967762448) (lf 303139) (lf 303139)) (node (lf 1687756) (lf 918834384642572342) (lf 1687756) (lf 1687756)) (node (lf 1153058410315186392) (lf 9127100424) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 42333143965709) (lf 107212584779800) (lf 7453331383668640809016) (lf 42333143965709)) (node (lf 16308953267) (lf 1135030259721961488) (lf 16308953267) (lf 16308953267)) (node (lf 778331) (lf 138546787516480) (lf 778331) (lf 778331)) (node (lf 8658067553) (lf 1062924286635638792) (lf 8658067553) (lf 8658067553))) (node (node (lf 10537345173) (lf 123156241842222) (lf 111063828348996) (lf 10537345173)) (node (lf 9224227824150620029082) (lf 9298140881439586730008) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16040911015) (lf 12818939916) (lf 16040911015) (lf 16040911015)) (node (lf 3227943) (lf 9396191244) (lf 3227943) (lf 3227943))) (node (node (lf 12550627475) (lf 136352529055808) (lf 12550627475) (lf 12550627475)) (node (lf 127008023109831) (lf 1135007169977434158) (lf 127008023109831) (lf 127008023109831)) (node (lf 70926084186217) (lf 105015977869372) (lf 70926084186217) (lf 70926084186217)) (node (lf 3457359) (lf 882798990016725028) (lf 3457359) (lf 3457359)))) (node (node (node (lf 9597689991) (lf 117660831105059) (lf 11141021734) (lf 9597689991)) (node (lf 10847144907794593103878) (lf 100059182383120) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5570600981) (lf 9298276005921082507318) (lf 5570600981) (lf 5570600981)) (node (lf 16980599003) (lf 7231925392399170682888) (lf 16980599003) (lf 16980599003))) (node (node (lf 1140973575) (lf 1134996726496591896) (lf 8560181064089500958776) (lf 1140973575)) (node (lf 31339772698647) (lf 83567715926040) (lf 31339772698647) (lf 31339772698647)) (node (lf 876645) (lf 136347495825480) (lf 876645) (lf 876645)) (node (lf 3219847) (lf 8707610877302113878028) (lf 3219847) (lf 3219847))) (node (node (lf 14429659287) (lf 100066497396790) (lf 111063962566726) (lf 14429659287)) (node (lf 16980091067) (lf 85769423536156) (lf 16980091067) (lf 16980091067)) (node (lf 136355080093924) (lf 1062954525352886292) (lf 136355080093924) (lf 136355080093924)) (node (lf 3195187) (lf 747678909788897300) (lf 3195187) (lf 3195187))) (node (node (lf 10478020865789331144716) (lf 138546787188803) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 50033081294923) (lf 7516717102) (lf 50033081294923) (lf 50033081294923)) (node (lf 7718199347) (lf 1044946177043005514) (lf 7718199347) (lf 7718199347)) (node (lf 3473755) (lf 882808885621522468) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 155655) (lf 3342697) (lf 13556596772) (lf 155655)) (node (lf 86441664369572614215221262) (lf 1008923977362178134) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 42336231399437) (lf 1117005965339246638) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986896951) (lf 127551134302271) (lf 7986896951) (lf 7986896951))) (node (node (lf 9740205143286557491204) (lf 13086752784) (lf 115460130095146) (lf 9740205143286557491204)) (node (lf 15772115115) (lf 918836583665713168) (lf 15772115115) (lf 15772115115)) (node (lf 8191327264458147414166) (lf 1116994970223247418) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153060609606910140) (lf 7748515291257270468616) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 5570207763) (lf 1134996726765027356) (lf 8560172059089269456956) (lf 5570207763)) (node (lf 1405158271937331224) (lf 837753097870065688) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1990819) (lf 1564767) (lf 1990819) (lf 1990819)) (node (lf 3522833) (lf 972880883000770572) (lf 3522833) (lf 3522833))) (node (node (lf 119307280507017) (lf 981891933633462330) (lf 127556905664586) (lf 119307280507017)) (node (lf 565315) (lf 1116978477548437532) (lf 565315) (lf 565315)) (node (lf 62129722712141) (lf 12819185706) (lf 62129722712141) (lf 62129722712141)) (node (lf 3473729) (lf 972886381095862292) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597579) (lf 3408249) (lf 7305676356389798494246) (lf 1597579)) (node (lf 6509830173) (lf 136352529055856) (lf 6509830173) (lf 6509830173)) (node (lf 12322920488879339945998) (lf 837769590544482358) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 66528440295481) (lf 7305577260705321746440) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 13624254603) (lf 138549404860432) (lf 7748542335944778924082) (lf 13624254603)) (node (lf 11142328850567594819598) (lf 138546787188752) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12765696389844703002650) (lf 1135019264605519936) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2105535) (lf 115457848393736) (lf 2105535) (lf 2105535))) (node (node (lf 1220629) (lf 13086818350) (lf 127555966140476) (lf 1220629)) (node (lf 33539064422427) (lf 83570400493592) (lf 33539064422427) (lf 33539064422427)) (node (lf 129757943210180) (lf 1062954524547579912) (lf 129757943210180) (lf 129757943210180)) (node (lf 3440927) (lf 891789699818504204) (lf 3440927) (lf 3440927))) (node (node (lf 1269787) (lf 117658683621440) (lf 129756868542572) (lf 1269787)) (node (lf 112163408068740) (lf 1116978477548830748) (lf 112163408068740) (lf 112163408068740)) (node (lf 7584211051) (lf 12348547128) (lf 7584211051) (lf 7584211051)) (node (lf 3457353) (lf 9933062164) (lf 3457353) (lf 3457353)))) (node (node (node (lf 10000343173) (lf 3408255) (lf 8707755006783841157158) (lf 10000343173)) (node (lf 1368227) (lf 1008889885857349648) (lf 1368227) (lf 1368227)) (node (lf 6107619411) (lf 1116992771199664182) (lf 6107619411) (lf 6107619411)) (node (lf 9445854497302006923448) (lf 7231871349203642138632) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 9887797112474236461066) (lf 918817891968114712) (lf 8707709980683172020280) (lf 9887797112474236461066)) (node (lf 8929061901273685835922) (lf 702645107840745496) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1827035) (lf 112157702848584) (lf 1827035) (lf 1827035)) (node (lf 8658034753) (lf 81373255860236) (lf 8658034753) (lf 8658034753))) (node (node (lf 1237015) (lf 10939662382) (lf 8707809066472044118084) (lf 1237015)) (node (lf 35738222026781) (lf 1116976278525575192) (lf 35738222026781) (lf 35738222026781)) (node (lf 9076870068535266164902) (lf 1062954524816015372) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162411) (lf 882786895388770324) (lf 3162411) (lf 3162411))) (node (node (lf 14698373275) (lf 112161125400648) (lf 14698373275) (lf 14698373275)) (node (lf 963883583311200390) (lf 927843783054671918) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1657395039200723052) (lf 13154115652) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3391829) (lf 846774590507466788) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11208351879) (lf 136352529055779) (lf 6936804527508742930474) (lf 11208351879)) (node (lf 15503515783) (lf 112155286683664) (lf 15503515783) (lf 15503515783)) (node (lf 186924762021908) (lf 1008908577555349562) (lf 186924762021908) (lf 186924762021908)) (node (lf 16846250203) (lf 6936804508817045258248) (lf 16846250203) (lf 16846250203))) (node (node (lf 5301723147) (lf 878301993364799516) (lf 115461069619256) (lf 5301723147)) (node (lf 65424633258007) (lf 981868287690653720) (lf 65424633258007) (lf 65424633258007)) (node (lf 942187) (lf 1135019264605814860) (lf 942187) (lf 942187)) (node (lf 3293443) (lf 7231925394598193938444) (lf 3293443) (lf 3293443))) (node (node (lf 14429642887) (lf 927841589735833654) (lf 8560235114981610897478) (lf 14429642887)) (node (lf 16980091037) (lf 819740898920677404) (lf 16980091037) (lf 16980091037)) (node (lf 7315742795) (lf 105015708942372) (lf 7315742795) (lf 7315742795)) (node (lf 3359031) (lf 93468420816916) (lf 3359031) (lf 3359031))) (node (node (lf 88521223348365) (lf 981896882039767116) (lf 88521223348365) (lf 88521223348365)) (node (lf 99739700883462732043010058) (lf 113254932742190) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16846315699) (lf 14093639762) (lf 16846315699) (lf 16846315699)) (node (lf 3375457) (lf 1044938474622779428) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342701) (lf 115456506216484) (lf 77978150488493595035746308)) (node (lf 1564833) (lf 1135024766928781398) (lf 1564833) (lf 1564833)) (node (lf 1495237412451287052) (lf 1117010363385823278) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16712130803) (lf 5460866824533992112136) (lf 16712130803) (lf 16712130803))) (node (node (lf 10268778629) (lf 113260637044752) (lf 127554758180906) (lf 10268778629)) (node (lf 1400973) (lf 4832362512) (lf 1400973) (lf 1400973)) (node (lf 136904298930391) (lf 113254932742208) (lf 136904298930391) (lf 136904298930391)) (node (lf 140754468831420) (lf 8707745983091911983112) (lf 140754468831420) (lf 140754468831420))) (node (node (lf 5570453523) (lf 107214597963822) (lf 972886383780216892) (lf 5570453523)) (node (lf 1515703) (lf 9150422813661565763608) (lf 1515703) (lf 1515703)) (node (lf 7852597349) (lf 105012487553032) (lf 7852597349) (lf 7852597349)) (node (lf 3375385) (lf 846753703544717324) (lf 3375385) (lf 3375385))) (node (node (lf 119307817394325) (lf 1116994973108994106) (lf 14497235026) (lf 119307817394325)) (node (lf 1614019) (lf 85769423749148) (lf 1614019) (lf 1614019)) (node (lf 13429788193594314408036) (lf 105014769909802) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3178821) (lf 972888580119150612) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1089541) (lf 3539321) (lf 7231970444888118886438) (lf 1089541)) (node (lf 4362346513) (lf 1135043456478969976) (lf 4362346513) (lf 4362346513)) (node (lf 16040714443) (lf 100060390490166) (lf 16040714443) (lf 16040714443)) (node (lf 13872528070710259515448) (lf 81372987424776) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 13624369291) (lf 107212584632344) (lf 14496972850) (lf 13624369291)) (node (lf 63225610002451) (lf 1117004865827602448) (lf 63225610002451) (lf 63225610002451)) (node (lf 138003407855771) (lf 117655261069376) (lf 138003407855771) (lf 138003407855771)) (node (lf 2023663) (lf 1044953869933412360) (lf 2023663) (lf 2023663))) (node (node (lf 15944596496389) (lf 112163272884270) (lf 7453376426261984362564) (lf 15944596496389)) (node (lf 94905178124558541550665754) (lf 8043699234030272217112) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047274535) (lf 860280996711710732) (lf 7047274535) (lf 7047274535)) (node (lf 3178789) (lf 115458116829196) (lf 3178789) (lf 3178789))) (node (node (lf 6107144219) (lf 123156241842240) (lf 1062977063193772136) (lf 6107144219)) (node (lf 1630279) (lf 100059853537326) (lf 1630279) (lf 1630279)) (node (lf 7449960527) (lf 1062954527768805432) (lf 7449960527) (lf 7449960527)) (node (lf 3342667) (lf 846767993437601828) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13221666949) (lf 3539327) (lf 8560199068592405823526) (lf 13221666949)) (node (lf 160535408844834) (lf 85764994203664) (lf 160535408844834) (lf 160535408844834)) (node (lf 102158438020456222074355730) (lf 918834387058524214) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8389615723) (lf 6936741458422261956616) (lf 8389615723) (lf 8389615723))) (node (node (lf 112710479093899) (lf 963877532842246168) (lf 972885284000137272) (lf 112710479093899)) (node (lf 12685090965) (lf 702645109585575960) (lf 12685090965) (lf 12685090965)) (node (lf 193522637217886) (lf 1135020364117164104) (lf 193522637217886) (lf 193522637217886)) (node (lf 116061638501487749844697152) (lf 909804095509135372) (lf 116061638501487749844697152) (lf 116061638501487749844697152))) (node (node (lf 5838675991) (lf 136347495456814) (lf 118760410087492) (lf 5838675991)) (node (lf 1423172670715281436) (lf 837755296490569756) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 66528037642341) (lf 860285395295158292) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309867) (lf 1044916484390027284) (lf 3309867) (lf 3309867))) (node (node (lf 33537051025429) (lf 119859854393416) (lf 33537051025429) (lf 33537051025429)) (node (lf 40136939708425) (lf 1116994970222805038) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986913395) (lf 107764958265412) (lf 7986913395) (lf 7986913395)) (node (lf 3408215) (lf 846777889042399268) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13356032135) (lf 83567380201488) (lf 7305793452179133595690) (lf 13356032135)) (node (lf 1908903) (lf 123151745138704) (lf 1908903) (lf 1908903)) (node (lf 12617996332616565440534) (lf 918836583665827898) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2072701) (lf 8560117987306438590472) (lf 2072701) (lf 2072701))) (node (node (lf 113259295359110) (lf 89620667236380) (lf 1044953873154637880) (lf 113259295359110)) (node (lf 100617327796375) (lf 1134990677302951960) (lf 100617327796375) (lf 100617327796375)) (node (lf 1925349) (lf 1135024762163953750) (lf 1925349) (lf 1925349)) (node (lf 3178761) (lf 8707664920497642422284) (lf 3178761) (lf 3178761))) (node (node (lf 13745439023113) (lf 1008913531129298998) (lf 1062968272603676742) (lf 13745439023113)) (node (lf 516155) (lf 837755296893321244) (lf 516155) (lf 516155)) (node (lf 7181262891) (lf 111063492804644) (lf 7181262891) (lf 7181262891)) (node (lf 3277113) (lf 8707664924895688933396) (lf 3277113) (lf 3277113))) (node (node (lf 720662262378037388) (lf 1117004868713644108) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 120410416455883) (lf 7516782638) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121131123) (lf 1769663) (lf 8121131123) (lf 8121131123)) (node (lf 3490145) (lf 909834881834975268) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1335429) (lf 3441009) (lf 14496464932) (lf 1335429)) (node (lf 1826971) (lf 1117012567442522202) (lf 1826971) (lf 1826971)) (node (lf 13758980237) (lf 1117012562409111598) (lf 13758980237) (lf 13758980237)) (node (lf 16577880279) (lf 7305541231908302716936) (lf 16577880279) (lf 16577880279))) (node (node (lf 1812045835) (lf 119857706909712) (lf 103366038880306) (lf 1812045835)) (node (lf 1941693) (lf 123151745286160) (lf 1941693) (lf 1941693)) (node (lf 136354476007638) (lf 7516782656) (lf 136354476007638) (lf 136354476007638)) (node (lf 1007735) (lf 108860778528776) (lf 1007735) (lf 1007735))) (node (node (lf 12013707411) (lf 107214866432046) (lf 8707773033276978577468) (lf 12013707411)) (node (lf 16711622839) (lf 927825091357048856) (lf 16711622839) (lf 16711622839)) (node (lf 7315693637) (lf 860290892048072712) (lf 7315693637) (lf 7315693637)) (node (lf 3490073) (lf 107761535320076) (lf 3490073) (lf 3490073))) (node (node (lf 119307817394313) (lf 4832362531) (lf 129756465823826) (lf 119307817394313)) (node (lf 1613893) (lf 918820093407363100) (lf 1613893) (lf 1613893)) (node (lf 13429788193594314358860) (lf 12819251250) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3342661) (lf 115458653700116) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630585349) (lf 3391869) (lf 972885282792177702) (lf 4630585349)) (node (lf 15100813469) (lf 819738698689216528) (lf 15100813469) (lf 15100813469)) (node (lf 16040714383) (lf 1008906378532094006) (lf 16040714383) (lf 16040714383)) (node (lf 136905775456473) (lf 882780298319003656) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 15944059559947) (lf 878304192119652376) (lf 11946328114) (lf 15944059559947)) (node (lf 11289920815357025861650) (lf 1008926169741606928) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1126021967331868826) (lf 123152819290176) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 9445859000902036996286) (lf 129751499767816) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 86321931657363) (lf 117660831105070) (lf 8560181070686570725444) (lf 86321931657363)) (node (lf 102816351084699) (lf 9298077831044803428376) (lf 102816351084699) (lf 102816351084699)) (node (lf 16577798375) (lf 891817738975625228) (lf 16577798375) (lf 16577798375)) (node (lf 3309861) (lf 1062968268711362572) (lf 3309861) (lf 3309861))) (node (node (lf 10537361555) (lf 13087146048) (lf 10537361555) (lf 10537361555)) (node (lf 98530627489893313900199942) (lf 981884780365135918) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040943823) (lf 909832140706365500) (lf 16040943823) (lf 16040943823)) (node (lf 3490125) (lf 11140382756) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1543577607) (lf 107212584542232) (lf 1062968270456193062) (lf 1543577607)) (node (lf 1368103) (lf 918820090991050768) (lf 1368103) (lf 1368103)) (node (lf 1089988771729391762) (lf 9298140897932261146678) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8255266875) (lf 972870987127537672) (lf 8255266875) (lf 8255266875))) (node (node (lf 13758603405) (lf 89620399128600) (lf 882806689819557944) (lf 13758603405)) (node (lf 12617924756) (lf 9297861658262689251352) (lf 12617924756) (lf 12617924756)) (node (lf 1585337444088922144) (lf 1135026961187029064) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 141304157634784) (lf 1062926485121433612) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 5838921751) (lf 138546787147822) (lf 8707908145663846449220) (lf 5838921751)) (node (lf 1548475) (lf 927827290380156956) (lf 1548475) (lf 1548475)) (node (lf 13282160193960349040712) (lf 945860935041040404) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3457327) (lf 7748380189865518874644) (lf 3457327) (lf 3457327))) (node (node (lf 85835946946058649289785356) (lf 10939662408) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1477220814650114056) (lf 113254932676654) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 7986896979) (lf 1062958376529264710) (lf 7986896979) (lf 7986896979)) (node (lf 3539287) (lf 12348489764) (lf 3539287) (lf 3539287)))) (node (node (node (lf 40133315338247) (lf 10939121680) (lf 7748524317148222898218) (lf 40133315338247)) (node (lf 1908873) (lf 100059853537296) (lf 1908873) (lf 1908873)) (node (lf 135804250415315) (lf 1135009369000837178) (lf 135804250415315) (lf 135804250415315)) (node (lf 70926889492541) (lf 7305757404690416893960) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1224988445433233416) (lf 927831143905607708) (lf 8707908139066776682552) (lf 1224988445433233416)) (node (lf 9076653869361651925142) (lf 7527091320773662916632) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925351) (lf 1135030259722092640) (lf 1925351) (lf 1925351)) (node (lf 3244301) (lf 7748461250260765179916) (lf 3244301) (lf 3244301))) (node (node (lf 31338296188937) (lf 1135007172595253302) (lf 13288505414) (lf 31338296188937)) (node (lf 1564855) (lf 837755300114546716) (lf 1564855) (lf 1564855)) (node (lf 16040943819) (lf 127556167467044) (lf 16040943819) (lf 16040943819)) (node (lf 3473723) (lf 828743703081713684) (lf 3473723) (lf 3473723))) (node (node (lf 846764701413179532) (lf 963883583041880142) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 120410282221707) (lf 963882476215304238) (lf 120410282221707) (lf 120410282221707)) (node (lf 8389566565) (lf 14497079412) (lf 8389566565) (lf 8389566565)) (node (lf 3195235) (lf 1044942872669356068) (lf 3195235) (lf 3195235)))))) (node (node (node (node (node (lf 90117) (lf 3211625) (lf 1044943972181000228) (lf 90117)) (node (lf 221199) (lf 1135020366734786638) (lf 221199) (lf 221199)) (node (lf 8634058124478159274122) (lf 1135019264605519918) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8121147479) (lf 1564788) (lf 8121147479) (lf 8121147479))) (node (node (lf 40133852274697) (lf 102265520603152) (lf 111062083518506) (lf 40133852274697)) (node (lf 10994736874783047434250) (lf 1135007169977434128) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 118211661586583) (lf 927843785336537146) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020088513050675347516) (lf 846751504521461768) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1543675923) (lf 89620667564060) (lf 7748515319844572790844) (lf 1543675923)) (node (lf 66524816023607) (lf 819738702581776408) (lf 66524816023607) (lf 66524816023607)) (node (lf 1925315) (lf 108864469721158) (lf 1925315) (lf 1925315)) (node (lf 3440913) (lf 828739305035202572) (lf 3440913) (lf 3440913))) (node (node (lf 10330428900450345582600) (lf 918841538850160698) (lf 945866980207509578) (lf 10330428900450345582600)) (node (lf 11806492703664705601568) (lf 963856087936139292) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 9224444023324234301610) (lf 860285396771553322) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3375425) (lf 8560172037099036901396) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597575) (lf 3277173) (lf 127551134302244) (lf 1597575)) (node (lf 2214830105) (lf 1135030262339436640) (lf 2214830105) (lf 2214830105)) (node (lf 1062962225558880396) (lf 136347495825454) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9150697582724241866934) (lf 8707493781512778776584) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5033517067) (lf 13087146000) (lf 7748524321546269409330) (lf 5033517067)) (node (lf 11142112669538808283150) (lf 113254932742160) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 136354476007576) (lf 1008918473160097856) (lf 136354476007576) (lf 136354476007576)) (node (lf 2105595) (lf 8707773004689676255240) (lf 2105595) (lf 2105595))) (node (node (lf 14161240211) (lf 4832215075) (lf 1044953873423073340) (lf 14161240211)) (node (lf 16711622809) (lf 1134990677303099416) (lf 16711622809) (lf 16711622809)) (node (lf 15906709733) (lf 12818907144) (lf 15906709733) (lf 15906709733)) (node (lf 3522845) (lf 108861046964236) (lf 3522845) (lf 3522845))) (node (node (lf 7969822186296669536392) (lf 112163272884288) (lf 1769588) (lf 7969822186296669536392)) (node (lf 97926681079912863791333380) (lf 9298122869240100470812) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16980484301) (lf 909832140437930040) (lf 16980484301) (lf 16980484301)) (node (lf 3375433) (lf 118757188861972) (lf 3375433) (lf 3375433)))) (node (node (node (lf 4630683653) (lf 3539325) (lf 7748524314949199642662) (lf 4630683653)) (node (lf 319523) (lf 927825091356721168) (lf 319523) (lf 319523)) (node (lf 1835214) (lf 963870381587365942) (lf 1835214) (lf 1835214)) (node (lf 1153058410315186360) (lf 1044909887320260616) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 9887580933094851559428) (lf 107212584845336) (lf 7748479288848530505784) (lf 9887580933094851559428)) (node (lf 12550824083) (lf 136347495825424) (lf 12550824083) (lf 12550824083)) (node (lf 778327) (lf 1135043453861691456) (lf 778327) (lf 778327)) (node (lf 8658067521) (lf 666609713080860684) (lf 8658067521) (lf 8658067521))) (node (node (lf 10268876933) (lf 123151745310766) (lf 972892981386952772) (lf 10268876933)) (node (lf 9224227824150619963546) (lf 1008889886931681304) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16577781959) (lf 9396019212) (lf 16577781959) (lf 16577781959)) (node (lf 3260711) (lf 8707908114877520871436) (lf 3260711) (lf 3260711))) (node (node (lf 14698111123) (lf 138549404860480) (lf 14698111123) (lf 14698111123)) (node (lf 118211393151111) (lf 102258876825646) (lf 118211393151111) (lf 118211393151111)) (node (lf 13577380161132323242088) (lf 891820491177246788) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3490127) (lf 909820588183601188) (lf 3490127) (lf 3490127)))) (node (node (node (lf 10134560903) (lf 119859854393379) (lf 1044926380800540710) (lf 10134560903)) (node (lf 10847144912192639614982) (lf 102258474074128) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7852417045) (lf 102259413745722) (lf 7852417045) (lf 7852417045)) (node (lf 16980598971) (lf 7453286321284087955464) (lf 16980598971) (lf 16980598971))) (node (node (lf 3154255887) (lf 1135014318682636312) (lf 8707755016679445807160) (lf 3154255887)) (node (lf 65424767508519) (lf 918817891967942680) (lf 65424767508519) (lf 65424767508519)) (node (lf 942181) (lf 138546787516488) (lf 942181) (lf 942181)) (node (lf 3227907) (lf 972870987395973132) (lf 3227907) (lf 3227907))) (node (node (lf 12282159251) (lf 107214598045750) (lf 909835984165224518) (lf 12282159251)) (node (lf 139100906021021) (lf 1116978477548290076) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925227) (lf 105013293514772) (lf 1925227) (lf 1925227)) (node (lf 3227955) (lf 7231889370199221420052) (lf 3227955) (lf 3227955))) (node (node (lf 10478020867438799912972) (lf 138551552344136) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 58829174317131) (lf 136347495432238) (lf 58829174317131) (lf 58829174317131)) (node (lf 16577880275) (lf 1062960575552520266) (lf 16577880275) (lf 16577880275)) (node (lf 3490139) (lf 909830483788398628) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 155659) (lf 3178861) (lf 1062960569982205988) (lf 155659)) (node (lf 1319067) (lf 117658683834454) (lf 1319067) (lf 1319067)) (node (lf 59928551710733) (lf 1135020364117164078) (lf 59928551710733) (lf 59928551710733)) (node (lf 7986798679) (lf 127556167565416) (lf 7986798679) (lf 7986798679))) (node (node (lf 9740205143287027277830) (lf 13086818320) (lf 14496907306) (lf 9740205143287027277830)) (node (lf 15771984011) (lf 1008908577555300368) (lf 15771984011) (lf 15771984011)) (node (lf 9076798002144061571222) (lf 1135009369001164858) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140754468946108) (lf 972885280778911752) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 3422740499) (lf 1135014318951071772) (lf 8707746011679214305340) (lf 3422740499)) (node (lf 1405189058732695606) (lf 837753098406936600) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 8929278100447367282850) (lf 12818743391) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391763) (lf 103363488743436) (lf 3391763) (lf 3391763))) (node (node (lf 119309428007063) (lf 1008913531397734458) (lf 129755928952906) (lf 119309428007063)) (node (lf 581699) (lf 1134992876326354972) (lf 581699) (lf 581699)) (node (lf 68727060930661) (lf 11409285162) (lf 68727060930661) (lf 68727060930661)) (node (lf 3506497) (lf 108861583835156) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1335443) (lf 3424633) (lf 97867675353126) (lf 1335443)) (node (lf 2214797329) (lf 138549404860528) (lf 2214797329) (lf 2214797329)) (node (lf 12322920488879339913230) (lf 837769591081353270) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 70926621122665) (lf 7453151213295266594824) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 11476787339) (lf 138551552344080) (lf 111062620389426) (lf 11476787339)) (node (lf 1466419) (lf 963882476215304208) (lf 1466419) (lf 1466419)) (node (lf 12765696389844702937114) (lf 113257214492736) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2056439) (lf 8707809033486695284744) (lf 2056439) (lf 2056439))) (node (node (lf 15944596496403) (lf 112155286683683) (lf 129754989428796) (lf 15944596496403)) (node (lf 67624059232283) (lf 1116976278525247512) (lf 67624059232283) (lf 67624059232283)) (node (lf 1892455) (lf 105012488208392) (lf 1892455) (lf 1892455)) (node (lf 3473695) (lf 972888579582279692) (lf 3473695) (lf 3473695))) (node (node (lf 1946378259) (lf 117660831105088) (lf 129757942218856) (lf 1946378259)) (node (lf 1026932878448541828) (lf 1134992876326748188) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7584211047) (lf 12819300408) (lf 7584211047) (lf 7584211047)) (node (lf 3490121) (lf 8707908119275567382548) (lf 3490121) (lf 3490121)))) (node (node (node (lf 13221568645) (lf 3441023) (lf 891803993469665318) (lf 13221568645)) (node (lf 1400995) (lf 83570400100368) (lf 1400995) (lf 1400995)) (node (lf 5839151123) (lf 1135007169977581622) (lf 5839151123) (lf 5839151123)) (node (lf 1153058409375531192) (lf 7748380183268449107976) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 9887797112474035109892) (lf 918841536568459288) (lf 846777892800528440) (lf 9887797112474035109892)) (node (lf 12685090995) (lf 6715317487938654404632) (lf 12685090995) (lf 12685090995)) (node (lf 1827031) (lf 1117004865827602504) (lf 1827031) (lf 1827031)) (node (lf 8657969249) (lf 8707529812508821061644) (lf 8657969249) (lf 8657969249))) (node (node (lf 1677910035) (lf 7516741678) (lf 14497120324) (lf 1677910035)) (node (lf 68723839311931) (lf 1134990677303492632) (lf 68723839311931) (lf 68723839311931)) (node (lf 1908841) (lf 105012756643852) (lf 1908841) (lf 1908841)) (node (lf 3195179) (lf 945837291111481364) (lf 3195179) (lf 3195179))) (node (node (lf 8043618171440365453450) (lf 112163272884296) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1035941177349128326) (lf 963872580610506798) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1657395039200723048) (lf 1044942878508122180) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3424597) (lf 945853783786012708) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13355835527) (lf 138549404860483) (lf 7231952432688632627242) (lf 13355835527)) (node (lf 1035927981061849222) (lf 113254932529168) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 186924761907220) (lf 102262098100282) (lf 186924761907220) (lf 186924761907220)) (node (lf 16846250171) (lf 7231952413996934955016) (lf 16846250171) (lf 16846250171))) (node (node (lf 5301985295) (lf 878304192388087836) (lf 8707809059874974351416) (lf 5301985295)) (node (lf 65424633159703) (lf 1008889885857529880) (lf 65424633159703) (lf 65424633159703)) (node (lf 876611) (lf 9298276018015710412876) (lf 876611) (lf 876611)) (node (lf 3318163) (lf 7305712370893166362636) (lf 3318163) (lf 3318163))) (node (node (lf 14429905047) (lf 927848737836482614) (lf 8707809067571555745862) (lf 14429905047)) (node (lf 16980091037) (lf 7527091322972686172188) (lf 16980091037) (lf 16980091037)) (node (lf 7315742763) (lf 105015977410596) (lf 7315742763) (lf 7315742763)) (node (lf 3424567) (lf 8707628896098669903892) (lf 3424567) (lf 3424567))) (node (node (lf 103914654638229) (lf 1008918479804039244) (lf 103914654638229) (lf 103914654638229)) (node (lf 99740291179273090748661770) (lf 117653516124206) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16309182643) (lf 1044950575089516626) (lf 16309182643) (lf 16309182643)) (node (lf 3408225) (lf 1062952873400696868) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 1769508) (lf 1106053)) (node (lf 1269911) (lf 1008926176385433690) (lf 1269911) (lf 1269911)) (node (lf 1495254455082844172) (lf 1135024762163740718) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 16712130791) (lf 630578717038575624) (lf 16712130791) (lf 16712130791))) (node (node (lf 83572078723204) (lf 113262784528400) (lf 11409457194) (lf 83572078723204)) (node (lf 1941675) (lf 112155286831120) (lf 1941675) (lf 1941675)) (node (lf 123709622509721) (lf 117653516124224) (lf 123709622509721) (lf 123709622509721)) (node (lf 1056891) (lf 882780301540491272) (lf 1056891) (lf 1056891))) (node (node (lf 82814444134824463330082835) (lf 102258474074147) (lf 108864268189756) (lf 82814444134824463330082835)) (node (lf 12416639129) (lf 9297996766251510611992) (lf 12416639129) (lf 12416639129)) (node (lf 7047258181) (lf 860280996443275272) (lf 7047258181) (lf 7047258181)) (node (lf 3408153) (lf 7305793435686459179020) (lf 3408153) (lf 3408153))) (node (node (lf 101715094446217) (lf 1116999922454822970) (lf 1062968273408983122) (lf 101715094446217)) (node (lf 1630403) (lf 1116978477548503068) (lf 1630403) (lf 1630403)) (node (lf 13429734148749317144652) (lf 882810542271004722) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3195205) (lf 111060607123476) (lf 3195205) (lf 3195205)))) (node (node (node (lf 872488965) (lf 3187075) (lf 7305793449980110340134) (lf 872488965)) (node (lf 6509830161) (lf 1135043458626453624) (lf 6509830161) (lf 6509830161)) (node (lf 13893197967) (lf 918834384642506806) (lf 13893197967) (lf 13893197967)) (node (lf 13872496543863466164280) (lf 8559955857719852957704) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 13624500363) (lf 819744752580083736) (lf 1062968271261499442) (lf 13624500363)) (node (lf 11289668611578869858322) (lf 1135019264605519888) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 138003407790235) (lf 1117010363385823296) (lf 138003407790235) (lf 138003407790235)) (node (lf 2023615) (lf 1062968268442927112) (lf 2023615) (lf 2023615))) (node (node (lf 1946361877) (lf 113254932529187) (lf 7748524331441874059332) (lf 1946361877)) (node (lf 94905178124558541550600218) (lf 8265060162915189489688) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7986798631) (lf 860285394758287372) (lf 7986798631) (lf 7986798631)) (node (lf 3195173) (lf 945832895347048460) (lf 3195173) (lf 3195173))) (node (node (lf 3959644179) (lf 123158389325888) (lf 3959644179) (lf 3959644179)) (node (lf 47834058006599) (lf 100060390408238) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449960495) (lf 105015709433912) (lf 7449960495) (lf 7449960495)) (node (lf 3375437) (lf 882796790993436708) (lf 3375437) (lf 3375437)))) (node (node (node (lf 882786900221427845) (lf 3244417) (lf 945847188998209574) (lf 882786900221427845)) (node (lf 1315106069256880132) (lf 837755296490422288) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 133605361377491) (lf 9150503894947532996662) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389615707) (lf 7231889363602151653384) (lf 8389615707) (lf 8389615707))) (node (node (lf 13758472331) (lf 981891931351760920) (lf 107764488110136) (lf 13758472331)) (node (lf 103366442500244) (lf 7526974227183351070744) (lf 103366442500244) (lf 103366442500244)) (node (lf 193520556818464) (lf 117655261069384) (lf 193520556818464) (lf 193520556818464)) (node (lf 17249050873) (lf 118756651335692) (lf 17249050873) (lf 17249050873))) (node (node (lf 3691175955) (lf 136352529055790) (lf 127556503011396) (lf 3691175955)) (node (lf 1423205656265465914) (lf 85766202310684) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 62129454227529) (lf 882810540257738772) (lf 62129454227529) (lf 62129454227529)) (node (lf 3326251) (lf 1062930883167944724) (lf 3326251) (lf 3326251))) (node (node (lf 33537051025421) (lf 123156241842248) (lf 33537051025421) (lf 33537051025421)) (node (lf 57729259986953) (lf 1135009369000722478) (lf 57729259986953) (lf 57729259986953)) (node (lf 8255348851) (lf 945864786217418822) (lf 8255348851) (lf 8255348851)) (node (lf 3424599) (lf 882806686598234148) (lf 3424599) (lf 3424599)))) (node (node (node (lf 7305658333200028598407) (lf 107212584452112) (lf 107763548586026) (lf 7305658333200028598407)) (node (lf 12416508041) (lf 7516569616) (lf 12416508041) (lf 12416508041)) (node (lf 12618104422856248672278) (lf 1008908577555415098) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727732084845) (lf 8707691939896383438856) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 9346855575561) (lf 107212853280796) (lf 127555697705016) (lf 9346855575561)) (node (lf 135801968418983) (lf 6863008534118911098904) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990885) (lf 1135026961187209306) (lf 1990885) (lf 1990885)) (node (lf 3211529) (lf 6936804511016068513804) (lf 3211529) (lf 3211529))) (node (node (lf 31337759301641) (lf 100066497790006) (lf 118760544305222) (lf 31337759301641)) (node (lf 516151) (lf 837755297430192156) (lf 516151) (lf 516151)) (node (lf 16040960235) (lf 115461539381284) (lf 16040960235) (lf 16040960235)) (node (lf 3326265) (lf 7231952420594004721684) (lf 3326265) (lf 3326265))) (node (node (lf 846764701413228692) (lf 1117004870861127756) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 129206509478091) (lf 136347495497774) (lf 129206509478091) (lf 129206509478091)) (node (lf 8389566579) (lf 1769567) (lf 8389566579) (lf 8389566579)) (node (lf 3514795) (lf 945863679390810148) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3457393) (lf 15570108452) (lf 1597573)) (node (lf 1237135) (lf 1135026965952036954) (lf 1237135) (lf 1237135)) (node (lf 130305886871693) (lf 1135026961187029038) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577880247) (lf 7453115184498247565320) (lf 16577880247) (lf 16577880247))) (node (node (lf 2885787659) (lf 119859854393360) (lf 8560136024794692288562) (lf 2885787659)) (node (lf 1941645) (lf 7516717072) (lf 1941645) (lf 1941645)) (node (lf 123159866687640) (lf 136347495497792) (lf 123159866687640) (lf 123159866687640)) (node (lf 1007727) (lf 8707754990291166740488) (lf 1007727) (lf 1007727))) (node (node (lf 14161191059) (lf 4295344163) (lf 972892980850081852) (lf 14161191059)) (node (lf 136901614297241) (lf 981868287690801176) (lf 136901614297241) (lf 136901614297241)) (node (lf 7315693605) (lf 882810539452432392) (lf 7315693605) (lf 7315693605)) (node (lf 3375389) (lf 8560172032700990390284) (lf 3375389) (lf 3375389))) (node (node (lf 119309428072601) (lf 10939334720) (lf 14093811794) (lf 119309428072601)) (node (lf 5167980613) (lf 9150503880653881835548) (lf 5167980613) (lf 5167980613)) (node (lf 16980484331) (lf 1044940128856637490) (lf 16980484331) (lf 16980484331)) (node (lf 3162439) (lf 8560235087493820203028) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1409392645) (lf 3416479) (lf 107763280150566) (lf 1409392645)) (node (lf 15100813465) (lf 837753097467133968) (lf 15100813465) (lf 15100813465)) (node (lf 131405532717255) (lf 100063074844726) (lf 131405532717255) (lf 131405532717255)) (node (lf 136905775325369) (lf 891787497707962376) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 42332338626571) (lf 83567178965016) (lf 8707908135768241799218) (lf 42332338626571)) (node (lf 92487031319406406267060242) (lf 1117012562409111568) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1126021967331803290) (lf 1117015860944044096) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2105473) (lf 9127755784) (lf 2105473) (lf 2105473))) (node (node (lf 10268876947) (lf 119857706909742) (lf 8707755023276515573828) (lf 10268876947)) (node (lf 138001260109995) (lf 927825093638864920) (lf 138001260109995) (lf 138001260109995)) (node (lf 15638257863) (lf 909832137485139980) (lf 15638257863) (lf 15638257863)) (node (lf 3326245) (lf 118756651991052) (lf 3326245) (lf 3326245))) (node (node (lf 10537361547) (lf 136347495432227) (lf 10537361547) (lf 10537361547)) (node (lf 98531217785703672605851654) (lf 1008906378532012078) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911055) (lf 12819333180) (lf 16040911055) (lf 16040911055)) (node (lf 3359055) (lf 1062940778772611108) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2617319431) (lf 13086818339) (lf 118758396821542) (lf 2617319431)) (node (lf 30239724199943) (lf 1008892084880637968) (lf 30239724199943) (lf 30239724199943)) (node (lf 1089990970752647314) (lf 9150593966940080570422) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8255135803) (lf 93467615510536) (lf 8255135803) (lf 8255135803))) (node (node (lf 918820095354028164) (lf 107212585173016) (lf 7748524324844804292664) (lf 918820095354028164)) (node (lf 12617973908) (lf 819738698689396760) (lf 12617973908) (lf 12617973908)) (node (lf 17248821465) (lf 123152819290184) (lf 17248821465) (lf 17248821465)) (node (lf 3162371) (lf 76973598867468) (lf 3162371) (lf 3162371))) (node (node (lf 10268893331) (lf 138551552344110) (lf 1044942873474957380) (lf 10268893331)) (node (lf 12685107357) (lf 963856087935991836) (lf 12685107357) (lf 12685107357)) (node (lf 13282196222757368004680) (lf 12819005460) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3506479) (lf 972868788909555732) (lf 3506479) (lf 3506479))) (node (node (lf 10477894764999764770828) (lf 7516782659) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1477237857281687560) (lf 117653516058670) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 7986896947) (lf 108864469893190) (lf 7986896947) (lf 7986896947)) (node (lf 3359067) (lf 1044936275599491108) (lf 3359067) (lf 3359067)))) (node (node (node (lf 40133852209159) (lf 4496670736) (lf 108863060230186) (lf 40133852209159)) (node (lf 127555698213000) (lf 100060390408208) (lf 127555698213000) (lf 127555698213000)) (node (lf 119311441748119) (lf 8265060181606887161914) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727329366077) (lf 7748479262460251439112) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1224996691971784716) (lf 927848736091652124) (lf 1044936276405190712) (lf 1224996691971784716)) (node (lf 9076653869361651826838) (lf 7600878297068635340824) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990887) (lf 1135043453861691504) (lf 1990887) (lf 1990887)) (node (lf 3293453) (lf 972878683977482252) (lf 3293453) (lf 3293453))) (node (node (lf 10330320810210796666888) (lf 1135014320695902262) (lf 8707908146763358076998) (lf 10330320810210796666888)) (node (lf 35738222010401) (lf 9150422815860589019164) (lf 35738222010401) (lf 35738222010401)) (node (lf 16040943787) (lf 129749620351012) (lf 16040943787) (lf 16040943787)) (node (lf 3506491) (lf 103364025614356) (lf 3506491) (lf 3506491))) (node (node (lf 270363) (lf 981897981551394894) (lf 270363) (lf 270363)) (node (lf 129207314800843) (lf 981896874993221678) (lf 129207314800843) (lf 129207314800843)) (node (lf 13724936103172250681444) (lf 15570821224) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3228003) (lf 1062957271447273508) (lf 3228003) (lf 3228003)))))) (node (node (node (node (node (lf 155653) (lf 3228009) (lf 108859436351524) (lf 155653)) (node (lf 778267) (lf 1135020368882270286) (lf 778267) (lf 778267)) (node (lf 1679437) (lf 1008919572671741998) (lf 1679437) (lf 1679437)) (node (lf 8121147447) (lf 950367) (lf 8121147447) (lf 8121147447))) (node (node (lf 9739988966106397196292) (lf 107214866432016) (lf 8560199070791429079082) (lf 9739988966106397196292)) (node (lf 10994736881380117200906) (lf 102258876825616) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 135804116066455) (lf 1008908578629353530) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020102025498824900668) (lf 7305793433487435923464) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 1812111379) (lf 107212853608476) (lf 972885284268572732) (lf 1812111379)) (node (lf 66524279136281) (lf 9150404799263056248856) (lf 66524279136281) (lf 66524279136281)) (node (lf 1925283) (lf 111063492976714) (lf 1925283) (lf 1925283)) (node (lf 3457297) (lf 7231970430594467725324) (lf 3457297) (lf 3457297))) (node (node (lf 84122774184073) (lf 927843788759089210) (lf 14497169482) (lf 84122774184073)) (node (lf 11806492703664705568800) (lf 1008892084880932892) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1941613) (lf 860288695306485802) (lf 1941613) (lf 1941613)) (node (lf 3408193) (lf 8707745989688981749780) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1204363) (lf 3252619) (lf 129750157590564) (lf 1204363)) (node (lf 2214830097) (lf 1135030264486920288) (lf 2214830097) (lf 2214830097)) (node (lf 1695823) (lf 138546787516462) (lf 1695823) (lf 1695823)) (node (lf 2039929) (lf 666607514057605128) (lf 2039929) (lf 2039929))) (node (node (lf 9597722763) (lf 136350381572112) (lf 108863597101106) (lf 9597722763)) (node (lf 11142328850567594852390) (lf 7516782608) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1794139) (lf 112157702848576) (lf 1794139) (lf 1794139)) (node (lf 2105591) (lf 909801899304763400) (lf 2105591) (lf 2105591))) (node (node (lf 14161436819) (lf 10939334702) (lf 1062968271932588092) (lf 14161436819)) (node (lf 1531963) (lf 918817891968155672) (lf 1531963) (lf 1531963)) (node (lf 15638241477) (lf 9127583752) (lf 15638241477) (lf 15638241477)) (node (lf 3359007) (lf 8560181039900245147660) (lf 3359007) (lf 3359007))) (node (node (lf 7969822190145161576584) (lf 113260637044800) (lf 1062977069904658536) (lf 7969822190145161576584)) (node (lf 125907840311429) (lf 9150593952646429409308) (lf 125907840311429) (lf 125907840311429)) (node (lf 1135037413930598604) (lf 945860937456959544) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3408201) (lf 127553281785876) (lf 3408201) (lf 3408201)))) (node (node (node (lf 4630814725) (lf 3359103) (lf 972886382303821862) (lf 4630814725)) (node (lf 352291) (lf 963853888912556048) (lf 352291) (lf 352291)) (node (lf 1835212) (lf 1008906378532159542) (lf 1835212) (lf 1835212)) (node (lf 1153058410315055288) (lf 1062924286098178056) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 81000833945388945089052676) (lf 918817891967852568) (lf 972880885953560632) (lf 81000833945388945089052676)) (node (lf 16308986035) (lf 138546787516432) (lf 16308986035) (lf 16308986035)) (node (lf 778319) (lf 963882476215304264) (lf 778319) (lf 778319)) (node (lf 8658034801) (lf 7231790286609372577804) (lf 8658034801) (lf 8658034801))) (node (node (lf 10537312389) (lf 123158389325870) (lf 115461874925636) (lf 10537312389)) (node (lf 9224227823600260169882) (lf 9150593950447406153752) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16577781927) (lf 1044940126306500620) (lf 16577781927) (lf 16577781927)) (node (lf 3309863) (lf 1044912087149379596) (lf 3309863) (lf 3309863))) (node (node (lf 12550627467) (lf 138546787147840) (lf 12550627467) (lf 12550627467)) (node (lf 127008023044231) (lf 102259413696558) (lf 127008023044231) (lf 127008023044231)) (node (lf 13577380161132323242088) (lf 945863686705791044) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3539279) (lf 118758664650788) (lf 3539279) (lf 3539279)))) (node (node (node (lf 11208302727) (lf 123158389325859) (lf 1062940779310055462) (lf 11208302727)) (node (lf 12282290311) (lf 4295344144) (lf 12282290311) (lf 12282290311)) (node (lf 7852302357) (lf 918836583665762362) (lf 7852302357) (lf 7852302357)) (node (lf 16846315739) (lf 97865662087176) (lf 16846315739) (lf 16846315739))) (node (node (lf 5301739535) (lf 89620667023388) (lf 891813889074315320) (lf 5301739535)) (node (lf 30239992635415) (lf 927825091356901400) (lf 30239992635415) (lf 30239992635415)) (node (lf 876647) (lf 1135043453861691464) (lf 876647) (lf 876647)) (node (lf 3260675) (lf 8707628891700623392780) (lf 3260675) (lf 3260675))) (node (node (lf 14429642899) (lf 107214598111286) (lf 972892981521170502) (lf 14429642899)) (node (lf 1548445) (lf 1134992876326207516) (lf 1548445) (lf 1548445)) (node (lf 7449976939) (lf 105014769303588) (lf 7449976939) (lf 7449976939)) (node (lf 3277107) (lf 7748398204264028389396) (lf 3277107) (lf 3277107))) (node (node (lf 86322065875085) (lf 927853686511222860) (lf 86322065875085) (lf 86322065875085)) (node (lf 43435877294091) (lf 138546787123246) (lf 43435877294091) (lf 43435877294091)) (node (lf 16577880243) (lf 111063493148746) (lf 16577880243) (lf 16577880243)) (node (lf 3539291) (lf 118759872757796) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 548875) (lf 3244397) (lf 118761349333028) (lf 548875)) (node (lf 1319063) (lf 117660831318102) (lf 1319063) (lf 1319063)) (node (lf 59928551661581) (lf 1008923970718318638) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986798647) (lf 127551134302303) (lf 7986798647) (lf 7986798647))) (node (node (lf 9740205143287027277828) (lf 112161125400592) (lf 1044953872215113770) (lf 9740205143287027277828)) (node (lf 1053944578863022218) (lf 102262098051088) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 9076798002144061472918) (lf 9298276008120105762874) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153060609606910140) (lf 107761266884616) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 3422773267) (lf 100059182383139) (lf 882808888842813500) (lf 3422773267)) (node (lf 1405189058262908952) (lf 7527109335172172431384) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1876069) (lf 860264503768612872) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 8560136003903971360780) (lf 3277077) (lf 3277077))) (node (node (lf 88520954912905) (lf 102265521045562) (lf 13556940874) (lf 88520954912905)) (node (lf 614467) (lf 918820090991411228) (lf 614467) (lf 614467)) (node (lf 62129722662989) (lf 1044940128319766570) (lf 62129722662989) (lf 62129722662989)) (node (lf 3522881) (lf 8560181044298291658772) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597587) (lf 3449251) (lf 8707664934791293583398) (lf 1597587)) (node (lf 4362346521) (lf 138546787516483) (lf 4362346521) (lf 4362346521)) (node (lf 100949364644899552838074382) (lf 7527109351664846848054) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 66528306077753) (lf 7748299118475156291592) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13624270987) (lf 878287699444989976) (lf 8560235103986494619698) (lf 13624270987)) (node (lf 32439284424723) (lf 981896874993221648) (lf 32439284424723) (lf 32439284424723)) (node (lf 138003407855819) (lf 1117005965339246656) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056431) (lf 945830696323792904) (lf 2056431) (lf 2056431))) (node (node (lf 1677893651) (lf 112161125400622) (lf 12617416764) (lf 1677893651)) (node (lf 32439015923739) (lf 1134990677303164952) (lf 32439015923739) (lf 32439015923739)) (node (lf 7986815079) (lf 860268902083624972) (lf 7986815079) (lf 7986815079)) (node (lf 3490079) (lf 111060070252556) (lf 3490079) (lf 3490079))) (node (node (lf 1946378251) (lf 119857706909760) (lf 15570206824) (lf 1946378251)) (node (lf 125357547602052) (lf 9298275991627431346204) (lf 125357547602052) (lf 125357547602052)) (node (lf 7584211023) (lf 12348809272) (lf 7584211023) (lf 7584211023)) (node (lf 3162443) (lf 1062930883705405460) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10000375941) (lf 3473791) (lf 972888581327110182) (lf 10000375941)) (node (lf 1466531) (lf 1116976278524854288) (lf 1466531) (lf 1466531)) (node (lf 7718264915) (lf 7896125297933001785398) (lf 7718264915) (lf 7718264915)) (node (lf 2056315) (lf 91268592222216) (lf 2056315) (lf 2056315))) (node (node (lf 9887797112474236461060) (lf 927848735823216664) (lf 7305793459875714990136) (lf 9887797112474236461060)) (node (lf 12416606357) (lf 6862891440528599253016) (lf 12416606357) (lf 12416606357)) (node (lf 1827023) (lf 1135019264605519944) (lf 1827023) (lf 1827023)) (node (lf 8657969217) (lf 828739301008506892) (lf 8657969217) (lf 8657969217))) (node (node (lf 1677910023) (lf 13087146030) (lf 1044953873959944260) (lf 1677910023)) (node (lf 68723570860061) (lf 9298275989428408090648) (lf 68723570860061) (lf 68723570860061)) (node (lf 66528037642343) (lf 105013292859412) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244331) (lf 118757188206612) (lf 3244331) (lf 3244331))) (node (node (lf 1286173) (lf 113262784528456) (lf 1286173) (lf 1286173)) (node (lf 1035945575395639430) (lf 1008908577555300398) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1657395039200706664) (lf 1062957271447273535) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3490133) (lf 118759201587236) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11208417415) (lf 83565232717840) (lf 101166478721066) (lf 11208417415)) (node (lf 1515687) (lf 117653515911184) (lf 1515687) (lf 1515687)) (node (lf 1761367) (lf 1116994970222854202) (lf 1761367) (lf 1761367)) (node (lf 16846119099) (lf 7305739390291907379208) (lf 16846119099) (lf 16846119099))) (node (node (lf 13892706443) (lf 89620667170844) (lf 945857084602859576) (lf 13892706443)) (node (lf 93696104730989123407855638) (lf 83570400280600) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 106994141370981130044981282) (lf 8265105228598277226574) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326211) (lf 972875385442549772) (lf 3326211) (lf 3326211))) (node (node (lf 7896026202252887867526) (lf 963877534855512118) (lf 14497136710) (lf 7896026202252887867526)) (node (lf 1564735) (lf 819740901605031964) (lf 1564735) (lf 1564735)) (node (lf 8255266891) (lf 107764957872164) (lf 8255266891) (lf 8255266891)) (node (lf 3473719) (lf 97866467393556) (lf 3473719) (lf 3473719))) (node (node (lf 103914386137229) (lf 112161125695564) (lf 103914386137229) (lf 103914386137229)) (node (lf 99740291233316286277107722) (lf 119852807815214) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1126035163082014898) (lf 1062964973599031378) (lf 1126035163082014898) (lf 1126035163082014898)) (node (lf 3440993) (lf 103361878130724) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1138821) (lf 3375473) (lf 127557845188644) (lf 1138821)) (node (lf 1269903) (lf 119857707090010) (lf 1269903) (lf 1269903)) (node (lf 13758980293) (lf 1008926169741606958) (lf 13758980293) (lf 13758980293)) (node (lf 16712130775) (lf 6567671468958578475016) (lf 16712130775) (lf 16712130775))) (node (node (lf 1138699) (lf 117658683621392) (lf 1044928579823796266) (lf 1138699)) (node (lf 15906201741) (lf 117653516058640) (lf 15906201741) (lf 15906201741)) (node (lf 136903762043033) (lf 119852807815232) (lf 136903762043033) (lf 136903762043033)) (node (lf 1056887) (lf 7748524298456525225992) (lf 1056887) (lf 1056887))) (node (node (lf 10134659219) (lf 102265520603182) (lf 8560181066288524214332) (lf 10134659219)) (node (lf 16711622839) (lf 83567716073496) (lf 16711622839) (lf 16711622839)) (node (lf 7047258149) (lf 860285394489851912) (lf 7047258149) (lf 7047258149)) (node (lf 3424537) (lf 7453367388276404027404) (lf 3424537) (lf 3424537))) (node (node (lf 119307280490633) (lf 1135009371618508858) (lf 118761349611602) (lf 119307280490633)) (node (lf 1663171) (lf 1134992876326420508) (lf 1663171) (lf 1663171)) (node (lf 13429788193594314408012) (lf 891817741525762098) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3227973) (lf 8707773011286746021908) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 7453367402570055188518) (lf 1409359877)) (node (lf 6510092321) (lf 702645106632753168) (lf 6510092321) (lf 6510092321)) (node (lf 16040714439) (lf 927841584031465526) (lf 16040714439) (lf 16040714439)) (node (lf 13872528070710259417144) (lf 828737101985251336) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 7453250302387237781643) (lf 878301993096364056) (lf 127555295051826) (lf 7453250302387237781643)) (node (lf 11289920815357227327522) (lf 1117005965339246608) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1126021967331868874) (lf 1135024762163740736) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1958111) (lf 118756383555592) (lf 1958111) (lf 1958111))) (node (node (lf 1677893637) (lf 113254932701230) (lf 972886384317087812) (lf 1677893637)) (node (lf 94905178124557991190806554) (lf 918817894384107544) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6912794663) (lf 860288693293219852) (lf 6912794663) (lf 6912794663)) (node (lf 3227941) (lf 14496661516) (lf 3227941) (lf 3227941))) (node (node (lf 3959644171) (lf 10939662400) (lf 3959644171) (lf 3959644171)) (node (lf 56630687899719) (lf 918834384642424878) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449927727) (lf 882810542942093372) (lf 7449927727) (lf 7449927727)) (node (lf 3391821) (lf 891803990382395428) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1105927) (lf 13086515216) (lf 14496874534) (lf 1105927)) (node (lf 1315106069256880132) (lf 85766202163216) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1089990970954113218) (lf 9150512902146787754038) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8389615675) (lf 7305676339897124077576) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537246853) (lf 1008895936929988632) (lf 8560172056890246201400) (lf 10537246853)) (node (lf 12617973938) (lf 702645112269930520) (lf 12617973938) (lf 12617973938)) (node (lf 1585337444088922144) (lf 1135024762163740744) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 17249050849) (lf 9395535884) (lf 17249050849) (lf 17249050849))) (node (node (lf 5838659603) (lf 138546786975779) (lf 129755526299716) (lf 5838659603)) (node (lf 1423205656064114716) (lf 85766739181596) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 66528037642313) (lf 891817739512496148) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359023) (lf 81371645378580) (lf 3359023) (lf 3359023))) (node (node (lf 18143888187405) (lf 123158389325896) (lf 18143888187405) (lf 18143888187405)) (node (lf 57729259970569) (lf 4832362542) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852679251) (lf 13289119814) (lf 7852679251) (lf 7852679251)) (node (lf 3473751) (lf 891813885987192868) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1122313) (lf 89620666875920) (lf 8560172049193664806954) (lf 1122313)) (node (lf 1515657) (lf 136347495284752) (lf 1515657) (lf 1515657)) (node (lf 12618104422856248573974) (lf 102262098165818) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727732019261) (lf 828737106011947016) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 18143082815497) (lf 918823944650850332) (lf 129754720993336) (lf 18143082815497)) (node (lf 7010591510958326464662) (lf 819738699360550936) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1876163) (lf 9298276025712291807322) (lf 1876163) (lf 1876163)) (node (lf 3293449) (lf 7231952416195958210572) (lf 3293449) (lf 3293449))) (node (node (lf 18143619751945) (lf 107214598438966) (lf 127556637229126) (lf 18143619751945)) (node (lf 516143) (lf 7527109337371195686940) (lf 516143) (lf 516143)) (node (lf 16846266603) (lf 1564708) (lf 16846266603) (lf 16846266603)) (node (lf 3359035) (lf 7748461254658811691028) (lf 3359035) (lf 3359035))) (node (node (lf 846764701413228684) (lf 1135019267223158860) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 113813212455051) (lf 138546787188782) (lf 113813212455051) (lf 113813212455051)) (node (lf 8389599349) (lf 127557845901416) (lf 8389599349) (lf 8389599349)) (node (lf 3539297) (lf 118760409694244) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 15838576676) (lf 1138823)) (node (lf 1564823) (lf 123156241973344) (lf 1564823) (lf 1564823)) (node (lf 15906480325) (lf 123152819290158) (lf 15906480325) (lf 15906480325)) (node (lf 16577781975) (lf 972854494452875272) (lf 16577781975) (lf 16577781975))) (node (node (lf 5033271307) (lf 123156241842192) (lf 107764085456946) (lf 5033271307)) (node (lf 129754989936780) (lf 136347495432208) (lf 129754989936780) (lf 129754989936780)) (node (lf 1117015867454570648) (lf 138546787188800) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 974959) (lf 891787500795248648) (lf 974959) (lf 974959))) (node (node (lf 12013723795) (lf 10939269166) (lf 115461338054716) (lf 12013723795)) (node (lf 1515673) (lf 1008889885857677336) (lf 1515673) (lf 1515673)) (node (lf 7852564549) (lf 891817738707189768) (lf 7852564549) (lf 7852564549)) (node (lf 3391773) (lf 8707745985290935238668) (lf 3391773) (lf 3391773))) (node (node (lf 119309428007049) (lf 4832387136) (lf 1044950570056351826) (lf 119309428007049)) (node (lf 6778593349) (lf 9298077833243826683932) (lf 6778593349) (lf 6778593349)) (node (lf 15906726093) (lf 1062954527366152242) (lf 15906726093) (lf 15906726093)) (node (lf 3211591) (lf 14496727060) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483134469) (lf 3441021) (lf 8560172046994641551398) (lf 2483134469)) (node (lf 123156108116120) (lf 83567178874896) (lf 123156108116120) (lf 123156108116120)) (node (lf 8781650092016033906830) (lf 1116992771199598646) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141303956185305) (lf 945830694041714696) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 15944059559941) (lf 89620398735384) (lf 7231970454783723536440) (lf 15944059559941)) (node (lf 12550856883) (lf 123152819290128) (lf 12550856883) (lf 12550856883)) (node (lf 9224371956382669815962) (lf 1135030259721961536) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067577) (lf 8707908112678497615880) (lf 8658067577) (lf 8658067577))) (node (node (lf 10537312403) (lf 119859854393390) (lf 891820486144081988) (lf 10537312403)) (node (lf 7010609527555859234970) (lf 9150512885654113337368) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15638257831) (lf 945860934504169484) (lf 15638257831) (lf 15638257831)) (node (lf 3162407) (lf 127552744914956) (lf 3162407) (lf 3162407))) (node (node (lf 12550643867) (lf 136350381572160) (lf 12550643867) (lf 12550643867)) (node (lf 98531217821732469624815622) (lf 100063074762798) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407344877774) (lf 12617244732) (lf 131407344877774) (lf 131407344877774)) (node (lf 3408207) (lf 828755793682972708) (lf 3408207) (lf 3408207)))) (node (node (node (lf 4764803079) (lf 112163272884259) (lf 127554489745446) (lf 4764803079)) (node (lf 56628540203047) (lf 1116978477548142608) (lf 56628540203047) (lf 56628540203047)) (node (lf 8929206034056095482002) (lf 9298167919530025418806) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980599027) (lf 8560054936911655288840) (lf 16980599027) (lf 16980599027))) (node (node (lf 1171471) (lf 1116982327987077144) (lf 972886383511781432) (lf 1171471)) (node (lf 1499191) (lf 837753097467314200) (lf 1499191) (lf 1499191)) (node (lf 15101272225) (lf 1117015860944044104) (lf 15101272225) (lf 15101272225)) (node (lf 3187075) (lf 972868788372684812) (lf 3187075) (lf 3187075))) (node (node (lf 10268893319) (lf 837769597188259894) (lf 1062957271984472132) (lf 10268893319)) (node (lf 16980091067) (lf 981870486713909276) (lf 16980091067) (lf 16980091067)) (node (lf 16712016103) (lf 9932890132) (lf 16712016103) (lf 16712016103)) (node (lf 3522863) (lf 91269397528596) (lf 3522863) (lf 3522863))) (node (node (lf 10478020867438799962132) (lf 13087146056) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1477237857281671176) (lf 119852807749678) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 8255332435) (lf 13557555274) (lf 8255332435) (lf 8255332435)) (node (lf 3391835) (lf 1062950674377408548) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13745036271621) (lf 13086605328) (lf 8560181056392919564330) (lf 13745036271621)) (node (lf 1400875) (lf 918834384642424848) (lf 1400875) (lf 1400875)) (node (lf 135804250415303) (lf 918836586081779770) (lf 135804250415303) (lf 135804250415303)) (node (lf 14020102025499227619436) (lf 972880882732335112) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1224996691971784712) (lf 963877533110681628) (lf 1062950674914705464) (lf 1224996691971784712)) (node (lf 9076653868811560468630) (lf 7896026202248525037592) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892547) (lf 105012488036360) (lf 1892547) (lf 1892547)) (node (lf 3326221) (lf 101164465455116) (lf 3326221) (lf 3326221))) (node (node (lf 10330428900450345598996) (lf 102265520652346) (lf 1044943972986585158) (lf 10330428900450345598996)) (node (lf 11806208975238779568160) (lf 85766739329052) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16846250187) (lf 129755190755364) (lf 16846250187) (lf 16846250187)) (node (lf 3522875) (lf 7305793440084505690132) (lf 3522875) (lf 3522875))) (node (node (lf 270359) (lf 113260637323342) (lf 270359) (lf 270359)) (node (lf 129206509461643) (lf 1008918473160097838) (lf 129206509461643) (lf 129206509461643)) (node (lf 2023543) (lf 15570108511) (lf 2023543) (lf 2023543)) (node (lf 3309923) (lf 107759924707364) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 90119) (lf 3309929) (lf 118760812396580) (lf 90119)) (node (lf 188431) (lf 981902379597906006) (lf 188431) (lf 188431)) (node (lf 59928551710789) (lf 113257214492718) (lf 59928551710789) (lf 59928551710789)) (node (lf 7986896983) (lf 1062977068226936936) (lf 7986896983) (lf 7986896983))) (node (node (lf 9740205138888510980100) (lf 10939269136) (lf 8707773023381373927466) (lf 9740205138888510980100)) (node (lf 12550758539) (lf 102259413696528) (lf 12550758539) (lf 12550758539)) (node (lf 9076798002144061571270) (lf 9298167921729048674362) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140754468946156) (lf 7453367386077380771848) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 3422724115) (lf 1116999920441557020) (lf 107764756545596) (lf 3422724115)) (node (lf 66524816023577) (lf 9297978751853001097240) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990851) (lf 115461539487826) (lf 1990851) (lf 1990851)) (node (lf 3490065) (lf 7453331359479384997900) (lf 3490065) (lf 3490065))) (node (node (lf 119307280507029) (lf 963877535123947578) (lf 1062968272872112202) (lf 119307280507029)) (node (lf 1597507) (lf 85769423683612) (lf 1597507) (lf 1597507)) (node (lf 68727060930667) (lf 891817740988891178) (lf 68727060930667) (lf 68727060930667)) (node (lf 3440961) (lf 7453376399873705295892) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335435) (lf 3375481) (lf 7231889380094826070054) (lf 1335435)) (node (lf 4362346525) (lf 136350381572208) (lf 4362346525) (lf 4362346525)) (node (lf 61028197556295) (lf 1135043453861691438) (lf 61028197556295) (lf 61028197556295)) (node (lf 66528440393833) (lf 7231790284410349322248) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10403029131) (lf 136352529055760) (lf 8707755013380910923826) (lf 10403029131)) (node (lf 11142328850567594852366) (lf 136347495497744) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 67626072694859) (lf 1117004865827602496) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105583) (lf 972892977360420872) (lf 2105583) (lf 2105583))) (node (node (lf 7748434236364146507923) (lf 4832387118) (lf 118759873216572) (lf 7748434236364146507923)) (node (lf 33539064487979) (lf 963853888912949272) (lf 33539064487979) (lf 33539064487979)) (node (lf 15906676933) (lf 1044940126038065160) (lf 15906676933) (lf 15906676933)) (node (lf 3408159) (lf 8707754992490189996044) (lf 3408159) (lf 3408159))) (node (node (lf 7969822190145161560200) (lf 113262784528448) (lf 127557845287016) (lf 7969822190145161560200)) (node (lf 125358017388738) (lf 9298167905236374257692) (lf 125358017388738) (lf 125358017388738)) (node (lf 1957999) (lf 118760075100216) (lf 1957999) (lf 1957999)) (node (lf 3424585) (lf 129752305074196) (lf 3424585) (lf 3424585)))) (node (node (node (lf 9463472261) (lf 3383707) (lf 108862791794726) (lf 9463472261)) (node (lf 417827) (lf 981868287690473488) (lf 417827) (lf 417827)) (node (lf 1728595) (lf 100063074910262) (lf 1728595) (lf 1728595)) (node (lf 1121531562716496056) (lf 74774575611912) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 9887797105876965343236) (lf 918823944382414872) (lf 103366441533496) (lf 9887797105876965343236)) (node (lf 133602945163411) (lf 1135043453861691408) (lf 133602945163411) (lf 133602945163411)) (node (lf 1843423) (lf 1008918473160097864) (lf 1843423) (lf 1843423)) (node (lf 8658034785) (lf 972858892767887372) (lf 8658034785) (lf 8658034785))) (node (node (lf 702645114753925252) (lf 7516569635) (lf 8560235113882099269700) (lf 702645114753925252)) (node (lf 1548349) (lf 9298167903037351002136) (lf 1548349) (lf 1548349)) (node (lf 15503777959) (lf 1062926485121654796) (lf 15503777959) (lf 15503777959)) (node (lf 3326247) (lf 1062926485658894348) (lf 3326247) (lf 3326247))) (node (node (lf 14698111115) (lf 138551552344128) (lf 14698111115) (lf 14698111115)) (node (lf 1035945575865442498) (lf 918836583665713198) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1657386792662171752) (lf 13154902084) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3162451) (lf 93466273333284) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13355786375) (lf 10939662403) (lf 7231925411090868355114) (lf 13355786375)) (node (lf 15503646887) (lf 4832215056) (lf 15503646887) (lf 15503646887)) (node (lf 186922480205844) (lf 927843783054721082) (lf 186922480205844) (lf 186922480205844)) (node (lf 16846315707) (lf 8707664918298619166728) (lf 16846315707) (lf 16846315707))) (node (node (lf 3154239499) (lf 107212853067804) (lf 111063023042616) (lf 3154239499)) (node (lf 65424633258023) (lf 963853888912736280) (lf 65424633258023) (lf 65424633258023)) (node (lf 942183) (lf 1117004865827897420) (lf 942183) (lf 942183)) (node (lf 3285391) (lf 765688910251900940) (lf 3285391) (lf 3285391))) (node (node (lf 12282159239) (lf 918841538581725238) (lf 115462009143366) (lf 12282159239)) (node (lf 2072765) (lf 819740898383806492) (lf 2072765) (lf 2072765)) (node (lf 8255283307) (lf 105015306240036) (lf 8255283307) (lf 8255283307)) (node (lf 3326259) (lf 972870987932844052) (lf 3326259) (lf 3326259))) (node (node (lf 103914386186389) (lf 963882483530252364) (lf 103914386186389) (lf 103914386186389)) (node (lf 99740291233317385855918146) (lf 112155286896686) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16846315731) (lf 14094426194) (lf 16846315731) (lf 16846315731)) (node (lf 3318163) (lf 12616957988) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548883) (lf 3260781) (lf 14093533220) (lf 548883)) (node (lf 1319055) (lf 1117010368419266646) (lf 1319055) (lf 1319055)) (node (lf 1495254455082893380) (lf 117655261069358) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 7986667575) (lf 129755190820972) (lf 7986667575) (lf 7986667575))) (node (node (lf 10268778631) (lf 112163272884240) (lf 1062968270724628522) (lf 10268778631)) (node (lf 1548459) (lf 1135009369000722448) (lf 1548459) (lf 1548459)) (node (lf 9076798001593970114710) (lf 112155286896704) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105000063164) (lf 8560172030501967134728) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 5570256915) (lf 100060054863918) (lf 7748524327043827548220) (lf 5570256915)) (node (lf 1405189058732695576) (lf 837753101091291160) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 7315726437) (lf 860268901815189512) (lf 7315726437) (lf 7315726437)) (node (lf 3293461) (lf 8707709956493916209164) (lf 3293461) (lf 3293461))) (node (node (lf 101715631349909) (lf 107214866874426) (lf 1044946172009840714) (lf 101715631349909)) (node (lf 680003) (lf 1008892084880998428) (lf 680003) (lf 680003)) (node (lf 68727060930637) (lf 1062954526829281322) (lf 68727060930637) (lf 68727060930637)) (node (lf 3547567) (lf 8707754996888236507156) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3506553) (lf 101166210285606) (lf 7158066364012550996100)) (node (lf 6509830169) (lf 138551552344176) (lf 6509830169) (lf 6509830169)) (node (lf 13893198023) (lf 9150422830154240180278) (lf 13893198023) (lf 13893198023)) (node (lf 13872528070710259515496) (lf 972858892499451912) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 11476885643) (lf 89620398587928) (lf 8707809056576439468082) (lf 11476885643)) (node (lf 63225878470707) (lf 112157702848528) (lf 63225878470707) (lf 63225878470707)) (node (lf 120410684874907) (lf 1135020364117164096) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056383) (lf 14496628744) (lf 2056383) (lf 2056383))) (node (node (lf 1946329107) (lf 112155286855726) (lf 1044938475428446268) (lf 1946329107)) (node (lf 67623924949035) (lf 7896125281440327368728) (lf 67623924949035) (lf 67623924949035)) (node (lf 7047274567) (lf 105012755988492) (lf 7047274567) (lf 7047274567)) (node (lf 3522847) (lf 972892977628856332) (lf 3522847) (lf 3522847))) (node (node (lf 3959660571) (lf 119859854393408) (lf 15838642284) (lf 3959660571)) (node (lf 1026932878448541828) (lf 837769590141796398) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7584210991) (lf 1044940129259290680) (lf 7584210991) (lf 7584210991)) (node (lf 3293515) (lf 828753594659684388) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13221601413) (lf 3506559) (lf 111061815083046) (lf 13221601413)) (node (lf 160531180961796) (lf 1134990677302771728) (lf 160531180961796) (lf 160531180961796)) (node (lf 63227757748243) (lf 8265060179407863906358) (lf 63227757748243) (lf 63227757748243)) (node (lf 8389615731) (lf 747672312719130632) (lf 8389615731) (lf 8389615731))) (node (node (lf 10537246859) (lf 963859940656201752) (lf 7748515317645549535288) (lf 10537246859)) (node (lf 12685041813) (lf 702645109048705048) (lf 12685041813) (lf 12685041813)) (node (lf 1843297) (lf 113257214492744) (lf 1843297) (lf 1843297)) (node (lf 8657838145) (lf 882782497342259212) (lf 8657838145) (lf 8657838145))) (node (node (lf 3691192343) (lf 136347495284771) (lf 1062968272469459012) (lf 3691192343)) (node (lf 68723839311901) (lf 819740897712652316) (lf 68723839311901) (lf 68723839311901)) (node (lf 62129454243913) (lf 860280997248581652) (lf 62129454243913) (lf 62129454243913)) (node (lf 3260715) (lf 9932406804) (lf 3260715) (lf 3260715))) (node (node (lf 15944730714125) (lf 117660831105096) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729259987013) (lf 102262098051118) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990771) (lf 1062957277017636932) (lf 1990771) (lf 1990771)) (node (lf 3359063) (lf 11945787428) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13355901063) (lf 89620398407696) (lf 828755797709619242) (lf 13355901063)) (node (lf 1368201) (lf 119852807602192) (lf 1368201) (lf 1368201)) (node (lf 65426780905495) (lf 1135009369000771642) (lf 65426780905495) (lf 65426780905495)) (node (lf 9298289549712696230074) (lf 101164197019656) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 13892706439) (lf 107212853215260) (lf 14497022008) (lf 13892706439)) (node (lf 93696104730989123407757334) (lf 1116976278525034520) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1892581) (lf 1117005965339525198) (lf 1892581) (lf 1892581)) (node (lf 3350935) (lf 97865930522636) (lf 3350935) (lf 3350935))) (node (node (lf 1253401) (lf 981891933365026870) (lf 1044953874094161990) (lf 1253401)) (node (lf 532543) (lf 9150404801462079504412) (lf 532543) (lf 532543)) (node (lf 8255266859) (lf 108864469516324) (lf 8255266859) (lf 8255266859)) (node (lf 3211577) (lf 8560090972305744085012) (lf 3211577) (lf 3211577))) (node (node (lf 6936696433977169445004) (lf 112163273179212) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 99740291233317385788735498) (lf 123151745351726) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727597867123) (lf 115461539659858) (lf 68727597867123) (lf 68727597867123)) (node (lf 3473761) (lf 891820483057057828) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1204357) (lf 3408241) (lf 129756868476964) (lf 1204357)) (node (lf 1564827) (lf 119859854573658) (lf 1564827) (lf 1564827)) (node (lf 15906480331) (lf 119854284357678) (lf 15906480331) (lf 15906480331)) (node (lf 16712130743) (lf 7231754255613330292744) (lf 16712130743) (lf 16712130743))) (node (node (lf 1006739467) (lf 117660831105040) (lf 1062942978333311018) (lf 1006739467)) (node (lf 1548429) (lf 119852807749648) (lf 1548429) (lf 1548429)) (node (lf 136904298930329) (lf 123151745351744) (lf 136904298930329) (lf 136904298930329)) (node (lf 1056879) (lf 972886380290555912) (lf 1056879) (lf 1056879))) (node (node (lf 10403094675) (lf 102259078152238) (lf 111063291478076) (lf 10403094675)) (node (lf 12416639129) (lf 918817891968090136) (lf 12416639129) (lf 12416639129)) (node (lf 7852630117) (lf 860288693024784392) (lf 7852630117) (lf 7852630117)) (node (lf 3473689) (lf 972885281047347212) (lf 3473689) (lf 3473689))) (node (node (lf 119309428007061) (lf 1135014320964337722) (lf 127557442535506) (lf 119309428007061)) (node (lf 1728707) (lf 8265060165114212745244) (lf 1728707) (lf 1728707)) (node (lf 13429788191944845590604) (lf 945860937054306354) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3293509) (lf 972892978165727252) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2483101701) (lf 3375485) (lf 7748515307749944885286) (lf 2483101701)) (node (lf 10805813401) (lf 83565970915344) (lf 10805813401) (lf 10805813401)) (node (lf 13893165199) (lf 981884780365217846) (lf 13893165199) (lf 13893165199)) (node (lf 13872528070710125199416) (lf 846751500763168776) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1155085) (lf 837759151089598488) (lf 129754318340146) (lf 1155085)) (node (lf 11289920813158002606098) (lf 1008923970718318608) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 999919527894007962) (lf 1117012562409111616) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1958079) (lf 127552476479496) (lf 1958079) (lf 1958079))) (node (node (lf 10182728842672787832836) (lf 113262784528430) (lf 108864805060676) (lf 10182728842672787832836)) (node (lf 138001394393259) (lf 9150503878454858579992) (lf 138001394393259) (lf 138001394393259)) (node (lf 16040927463) (lf 882810539720867852) (lf 16040927463) (lf 16040927463)) (node (lf 3260709) (lf 1044953870201847820) (lf 3260709) (lf 3260709))) (node (node (lf 6107389979) (lf 7516741696) (lf 6107389979) (lf 6107389979)) (node (lf 47833655336967) (lf 963870381587218478) (lf 47833655336967) (lf 47833655336967)) (node (lf 7449731119) (lf 891817742196850748) (lf 7449731119) (lf 7449731119)) (node (lf 3440973) (lf 118758396182564) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1006706695) (lf 10939293712) (lf 1044953871946678310) (lf 1006706695)) (node (lf 1315106069256880132) (lf 85766739034128) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 981902380672499858) (lf 9150566945342316298294) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8255332411) (lf 7453250292487068925960) (lf 8255332411) (lf 8255332411))) (node (node (lf 112710479093893) (lf 1008913529116033048) (lf 8707746009480191049784) (lf 112710479093893)) (node (lf 12349489300) (lf 9150287705672744402968) (lf 12349489300) (lf 12349489300)) (node (lf 1585337444088922144) (lf 119854284357704) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 17249018081) (lf 1044912086343516172) (lf 17249018081) (lf 17249018081))) (node (node (lf 3691175943) (lf 138549404860462) (lf 13154287684) (lf 3691175943)) (node (lf 1423205656265465884) (lf 918820090991198236) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 13282196226605860044900) (lf 909832138022010900) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3408175) (lf 7231871355800711905300) (lf 3408175) (lf 3408175))) (node (node (lf 33537050976269) (lf 7516782627) (lf 33537050976269) (lf 33537050976269)) (node (lf 1477237857281687620) (lf 112155286831150) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 7852679219) (lf 13288333382) (lf 7852679219) (lf 7852679219)) (node (lf 3490135) (lf 118759604289572) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13745036271623) (lf 107212852920336) (lf 882798993238163498) (lf 13745036271623)) (node (lf 1908921) (lf 138546786975760) (lf 1908921) (lf 1908921)) (node (lf 119311441748167) (lf 1116994970222919738) (lf 119311441748167) (lf 119311441748167)) (node (lf 70926889558125) (lf 7231970428395444469768) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10035172900632860393480) (lf 918841536836894748) (lf 12348981304) (lf 10035172900632860393480)) (node (lf 9076653869361651925158) (lf 819738699897421848) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1876131) (lf 1117015860944175200) (lf 1876131) (lf 1876131)) (node (lf 3178765) (lf 7305739392490930634764) (lf 3178765) (lf 3178765))) (node (node (lf 31337759285257) (lf 1116999922186387510) (lf 129755660517446) (lf 31337759285257)) (node (lf 1564859) (lf 8264979100320919928860) (lf 1564859) (lf 1564859)) (node (lf 15906726091) (lf 778276) (lf 15906726091) (lf 15906726091)) (node (lf 3391803) (lf 101165002326036) (lf 3391803) (lf 3391803))) (node (node (lf 846763051944411276) (lf 1135019269370642508) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 129207314784459) (lf 927853678659469358) (lf 129207314784459) (lf 129207314784459)) (node (lf 8121131109) (lf 129756868476991) (lf 8121131109) (lf 8121131109)) (node (lf 3162467) (lf 13153894436) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1204359) (lf 3506545) (lf 950308) (lf 1204359)) (node (lf 8191210140627507527822) (lf 123158389456992) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13758931085) (lf 1117015860944044078) (lf 13758931085) (lf 13758931085)) (node (lf 16577781943) (lf 76974940848136) (lf 16577781943) (lf 16577781943))) (node (node (lf 5033287691) (lf 123158389325840) (lf 8560172053591711318066) (lf 5033287691)) (node (lf 25841409253391) (lf 138546787123216) (lf 25841409253391) (lf 25841409253391)) (node (lf 136354006220952) (lf 963882476215304256) (lf 136354006220952) (lf 136354006220952)) (node (lf 909407) (lf 972888579313844232) (lf 909407) (lf 909407))) (node (node (lf 14161207443) (lf 4496818222) (lf 8560235109484052758588) (lf 14161207443)) (node (lf 2039993) (lf 83570400428056) (lf 2039993) (lf 2039993)) (node (lf 7852564517) (lf 909832137216704520) (lf 7852564517) (lf 7852564517)) (node (lf 3473693) (lf 882782500563746828) (lf 3473693) (lf 3473693))) (node (node (lf 6789122479188201341064) (lf 13086818368) (lf 15571026024) (lf 6789122479188201341064)) (node (lf 4899512325) (lf 927827292662120476) (lf 4899512325) (lf 4899512325)) (node (lf 16980484325) (lf 882810542673657912) (lf 16980484325) (lf 16980484325)) (node (lf 3293511) (lf 1044953870738718740) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630618117) (lf 3473789) (lf 8707745999584586399782) (lf 4630618117)) (node (lf 1335331) (lf 83567715745808) (lf 1335331) (lf 1335331)) (node (lf 15101190349) (lf 1135007169977516086) (lf 15101190349) (lf 15101190349)) (node (lf 141303956054201) (lf 118756382900232) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 42332338626565) (lf 83567380529176) (lf 7305757431078695960632) (lf 42332338626565)) (node (lf 12282388627) (lf 1117015860944044048) (lf 12282388627) (lf 12282388627)) (node (lf 794719) (lf 136347495825472) (lf 794719) (lf 794719)) (node (lf 8658067569) (lf 1044909888126124040) (lf 8658067569) (lf 8658067569))) (node (node (lf 86321931657349) (lf 123151745138723) (lf 972888583340376132) (lf 86321931657349)) (node (lf 9224227824150620029098) (lf 9150548914451132366872) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16040911047) (lf 118756651556876) (lf 16040911047) (lf 16040911047)) (node (lf 3211559) (lf 129751768203276) (lf 3211559) (lf 3211559))) (node (node (lf 14698127515) (lf 136347495456832) (lf 14698127515) (lf 14698127515)) (node (lf 98531217821735768159698950) (lf 1116992771199516718) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129856946281) (lf 1044940129527726140) (lf 62129856946281) (lf 62129856946281)) (node (lf 3440975) (lf 846770192460890148) (lf 3440975) (lf 3440975)))) (node (node (node (lf 4765048839) (lf 113260637044803) (lf 129753513033766) (lf 4765048839)) (node (lf 10846928735012479320070) (lf 1134992876326060048) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7852417093) (lf 1116992771199991862) (lf 7852417093) (lf 7852417093)) (node (lf 16980599019) (lf 6936777487219280986120) (lf 16980599019) (lf 16980599019))) (node (node (lf 1140973579) (lf 1116999920173121560) (lf 108863999754296) (lf 1140973579)) (node (lf 31339772796967) (lf 83567179055128) (lf 31339772796967) (lf 31339772796967)) (node (lf 1153045214564909216) (lf 1135030259721961544) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3195139) (lf 91268860657676) (lf 3195139) (lf 3195139))) (node (node (lf 12282175639) (lf 878304194132918326) (lf 7748542346939895201862) (lf 12282175639)) (node (lf 12685107357) (lf 1008892084880785436) (lf 12685107357) (lf 12685107357)) (node (lf 16712016101) (lf 1044940126843371540) (lf 16712016101) (lf 16712016101)) (node (lf 3162419) (lf 8707610881700160389140) (lf 3162419) (lf 3162419))) (node (node (lf 10478020867438799962124) (lf 136352529055816) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1663051) (lf 123151745286190) (lf 1663051) (lf 1663051)) (node (lf 8255332403) (lf 13556768842) (lf 8255332403) (lf 8255332403)) (node (lf 3440987) (lf 101162854842404) (lf 3440987) (lf 3440987)))) (node (node (node (lf 40133315338245) (lf 100066497314832) (lf 891806192492920874) (lf 40133315338245)) (node (lf 32438747488267) (lf 1008906378532012048) (lf 32438747488267) (lf 32438747488267)) (node (lf 119311441649815) (lf 9150503897146556252218) (lf 119311441649815) (lf 119311441649815)) (node (lf 14020102025499227619388) (lf 103363220307976) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1224996691971768328) (lf 1008895937198424092) (lf 7305793462074738245692) (lf 1224996691971768328)) (node (lf 1515577) (lf 8043600154838469885976) (lf 1515577) (lf 1515577)) (node (lf 1892515) (lf 105014769737770) (lf 1892515) (lf 1892515)) (node (lf 3375377) (lf 8560117989505461846028) (lf 3375377) (lf 3375377))) (node (node (lf 10330428896601853558792) (lf 107214866481210) (lf 1062958371496099910) (lf 10330428896601853558792)) (node (lf 11806492703664705601592) (lf 918820090991345692) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16846250155) (lf 12818743332) (lf 16846250155) (lf 16846250155)) (node (lf 3277117) (lf 972885281584218132) (lf 3277117) (lf 3277117))) (node (node (lf 270351) (lf 113262784806990) (lf 270351) (lf 270351)) (node (lf 8634004080183119200394) (lf 112157702848558) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8121147507) (lf 15839256684) (lf 8121147507) (lf 8121147507)) (node (lf 3342691) (lf 118760543928356) (lf 3342691) (lf 3342691)))))))
set_option maxRecDepth 524288 in
private def p36119 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x132c246448b8996122a17ac37905e90be61bc82f885930934164428d84960a321e5c39307950f1e1c983c687930e4c1e443ff872a0ffa200c3950801116e1cb845a890f132c24344898996122226fc4c709bd12f626484bc8973132425c44b7899212da25dc4c909754b0618d92c0a413132c904521586f248528f2c04f23c94b1e3f68715905a1c52962c71b03b91c9e39382089eb33d6482d47d78fe61f5a3b5c82d0ed53d867ab8f608a8b151429e8642a5870934331865d05914b061bc861702be0be295fc4bf0d9e13528dec1c52379494636781332556494495e514386924ad27cbcf9708c6117c7bf4f979f2e11948a150398cc21a2a22cc39708b13d6681c84651eb53d5e7ab8f5908ca40da7abc46308be3d5a95ec22706924aee0d781dca5731b1c26192b308921f6c3ee884710761fa43e884d503fa11ca95bd2ab04521fd40ee87238f1e1c8a95ac23525494ace0db865b089212a2958c663067d136625f84d8875b012c1d652af86f2057c17a52ad8fda20ae416882aa55712fc11484d4a55338c40eb8e1ea54f3ea48ab8461233511662f58458a0a706ec06781ee9ec33d848298461208111660928458a54b12fc36784d524720e0a951c3950b02142a1a0c37706814a861058213033d4a7e2b5809b09da0a0c3ff87538f021d4a94ed299046e084c0f9529b8236116a2a0c5450a821ae215bc247056d4a6611b819ea52f0e5c08d8458a52b198c1a05293994e2e6c1a48c7ea5230e5c22c48078a5e01742ad8089100e1bd63f386f4a51f0e4c29d83caa3ef172c3aad1f70ea94a3607182a8a51714cc2ed82e709da098c37787fe86870ddc1a1528986ee198c1a15287837a07d2942c5130ab54a0e122809b05094a06940914d07a644d2940c3d507a245ba93fcefb02ee3b1a93ecf2d1e32101c79f527b8d561a8c32452798d7e19fa93bc161091547be1c6857123de49ca93ac40922a949ce12280a305091e5e3f38796a4e3082c10981a48e1f1f9c387526f9d523aec22f8e8ca4db3aa42318eba8cdf13e427d866e8e9b13c4279866e8e0b130c3dd87c1108e207437f87d501f607f423a460984661b2c25f85af06ea038c19287e90fde211c40e87250eaa2114382881b24d60aa407d80fd0b92172c13e853100b6026c019856b0a1e0a143a8874d0fce209437487fb0e820044276826302a6182410486a1035219341a1526b8b5e0dd407182a6a4d31afc329858f0d021724933c8391076205a932c6c30701135e25f86cb09ad1a4606c80cf0d2201a401752638a2e00dc8df52278a2e489a930c51b0ad6091404d922105061d24398525fa4921b4c35c525d81460a0a3afc8330ebd069e0d3851f0a3645720d3cffb0a2e3ff20d1c1a3041a069a92dc12508b90bb61b982eca4b31bcc3c9523786de48da92bc03907450b1e01791d3058e0be292ac8470ea9494e25f84d703b649463f5871d90761c72927c161034949362e5924ba3ee1eea924c65f0cba142a923c5790b79491605483fea487080c07d52418cc21a3291fc5af0b9548f60548400a4770dac34752398f161fc63f987f0a46f08d41c241f98cb606dc19841f783ee082c0fc522389da488c2cb42558a2a095291ac53500be0ef2919d1bf2463021c917c7330de720d4379464b884a1102323c64b0d4a191a916c4e12457203439a52298dba1e42913c67b0b2d489627a84ef0795488e40588330fed09461208250a443090401e8256a43f15a42c9521d8ad6164a90dc3a30b2e1e563ca880d904a2032375c7970dd6486639c91bea42f013406d52158c4205ac17c520f814e483a909c731237d1eb63d688330f2148463d688330e61094e01f82450a42094a907c01d002a0294049920d831a061410f520b8a3e095a904c62102d6122a903c229240b082426a8725108e1fa2386c8130e19480e31a92018e321fcc41751ff8cc212e28fec5610b3318e431e86b88b2b0e548fe44e18b3213842ca51fd8b0202cc1ff51f589ca15628f8c117022a087a39ec55b23ea1cf2709c41d0751200e018880323e200e401b8ff68d2307940f480cf043e0454709468f8d1e1a8c3484e138492036c01781e503d2384a3a3c15f0626067a377c6ef0e8d47ee3a2879f8fce1e7a8fcc6a10b9621148fbc84710291e6e41987ac875f0e441d746dd8dba1e6a8fac833100147ce14d90169f8715ac2b48fc287530e441d4474990661d22401c03700663b523b9c30d0dde1dca3b2c52f07751b8637088028dcf1b9c3b2479d8dc21e728f8c39123e11d8621f84a28e7f1cfc41a8760a3e3107c1d451ef87d647b63d78750a3d7165c3d68833101547a635f85caa3cf20d439f51e58a4a0eae1c8841f07551ebe37587aea3c71b1431851e19e923f4c1688fe0a3bf0e441d651dd90661cf23b1c76323b720943a651d98fde475e40e8704a3ab05940b4802ea3a7059c0b1802ea3a305740ad802ea39f19840df84b8a39b038c07e438386de0e0a8e5c0ab05194726106821303e9471e869840921cd44062069100a38b092401184fd04d5470e107821503e94706895840d1e153a5e1e783d51d2d46fe1208252a37b1aa43518287068546ee22489e6a3731aa435181bd068146de0348e1380da087a708ce131c2200cc01b8ec29c23384c712803d1c21384e01a803b0082384a8dad1a1081a3cd28d9c2350701) (ReplayFast.packedGroup 6 0x1e629cdc28500b64e663748750a72f156c3c9c6e10f254e56335828906854d9e1bb9366a7270124929802ea723012c1d4538f8e2a1e1c1c2538d8a860f329c5c15f03414e260df81f4a70f07241a052d7a5ae10a29c2c7dd0fd54e0e1c181df27031c843c546e58b1e4d620a6c14d02960adc37386e4a69b06bc9a6537f837206ec017534d869a4d329bec14f03014dee8eb8728a6f320542e453778b461a3a9bac1bd25114dce35286ab0d194dc6146829ca6df1b54331868ca6db186435c536b87c24da62db8428a6cf199c1a085e58bca1ae29b2c5b7054d4d8e2ad93618dc21cca9afc7af0e5515fe2bf828ca6bb19ac1a1535b8db6484a9acc0e30b5e482a987c34f261d4b5e96b80fa8c1b0d34306535781c603ea9aac6c109b14d4e1a79324a6a309f4935534f844a4a929a6c65506654d2e361934987064d1e340934590461e129a1c13f027200ba9a0c7d308e9493e249924ea67f020c07e5303837e4c0a99ec235068e4a9296ed2dd0b914cee2d7931aa673013c1d4531b8d9a4c6a99bc7150e054cd6101931ca667020c07f91d909b14cc692a86fea65f086c0cf532d8476137a995d1d305f54ca6075842aa64f481c07d5325844e4a928e6c66d0979202e307815908e9183632a81af06e21b0411484bf0fd21fac3ba871d10460ccc19881dd03be1a0433f91cd013615ac2eb81070182164c40587490ebe1cbc14182b70c1a16d43fc532382be0be2977c5ad25dd4c86072842b07a6172a98fc0e3263b0e0c97980faa6374bdc97385c8a6331a0498bc72310854ae60ef92b901f54c560db84aaa627057c17d5243a486077a988c527074d4c3e3618382a61b06fc25d530b8b5a10a2984c54707994c1e0d8865309554c163d58840a6070fc425d53018a364b3497fd22b0b2d4bf61fa80b4a5f70fc497cc1c90cda12ea34bc13303b91736358848c8b8f173434b85c6a5ef089c97ac6cd07054bce383878aa5e31fc43ad52ef81ca10a2976d1d701f94bae40d85caa5d316b41d9842aa5cf1e3441052e58e321e2a971c3b307b54b860d8865325bf112425452dd89b24b6e3f8881ea5b3481c07e52d78f761bfa96ac5b705514b4e07e92070b954b460ef80ff2573475c38f52b38ca612a294fc21b03494a3641187eaa5174b3c93ad1d901f949963cb872a8ea71d4c396525d82a205f292bc7f90fd1494e0308063043d48ce374872aa43708243fe520b81f61724903c709104147be07280fc8efb1df43fa51cd8cfe145c340460986ee1822348c04d0d2146ce28e921290a7091494f42c786f20b1a428c4bf240d213e1c4921a909b180c95c484b84864a2a403c3d3100d21261149252908f00dc91944d58d8e135241dc4c1256520e62059274906b028c8f7483386ea4a32416c36f24c920961c49256903b15c492e476587161d923f9c04124151f9e28f91be84ab090412a42b3848e0aca127c241049d0e161b78384854f0dd41534285848a0a12141c24505050fbe1c683ee8fc708c48e643bd87160ef2177c37305dd098e121826284c3090c130425f8486097a154c37505510a8e1ba82a287d70e341f542a586ea0a9215dc24705750ae612382b8856b091c15a478f86de46ca1c0c36f07010dfe1b7837e86fb0dbc1be43a387120e8a1dcc38b07710eee1c583ba877f0e2c1df4451871e1142255c4c1095510a626284288e4b1e3c392478d8f1e1e323bec78f0ef91d763c7875c8e131e3c38442098fe608223e6c7f30f991c863f987208f731fcc3dc47c38fe61f0a3d5c7f30fc51c1e3f987068f031fcc3d547198fe61c62008c78100211cee3c0873a8dfb1e0437e47678f021d9a374c7e70dd11bee3f386fa9037207440d47c1903a1f023d4c81d0f511d6640e87588f9720b43e547d3905a1f4a3d3c82d0f4d044e41d8112904720ec41c47dd90761f723e4c83b0f911ed641d87b48eef20ec3bb47f9908e1fe2376c8470dd91f6e42387da8f9f211c3e747bb908e1eea3bac8470ee91da642387689027204c411477f90261dfa3b8c8130ee11b4641286d08df3209437c476f906a1dba397c8330e5d1b6e41986da8f8f20cc3e346d190a61b42350c84d0d41211642886a08fff212435047fd909e1a823fdc84b0d411fe642286a089db1fec27647f78ff213b2397c7f709d91cb63ff84ec8e571ff427642098e5a0822394c72b04111c9639782088e171ca410446ed8e4a0822089c70b0225004637680108dd31ba400846e58dca0042371c6e300211b7e36f80108db71b6c00842578482145c12b433586e20cd2198c37106610cce1b88332895313042544473898611ca238c4c308e111d62618474885b1314216442b898a10aa1f4c38d07d10fb61c683ec87cf0e341f344d1897e1342269c4bf09a54afe11a92bea5630ddc95843ad87220eb28ffc4c923fd49de2659276a547092c951529586ee4a5294dc39725354b3e11984d6a46f1b3c91b52738ae249ca92dc5eb24b548f61ca923ca59b146c91041f986e207e2922c395248948d61c592348757013c1d552cb8a4a477a964c051075110f6266843c896b132425a43a787220e9a201c39508050bde1bc82f685f70de417d42fd86f20bf222ac39708a90d161bb8344867f0ddc19f433d86ee0cf2135c24904d5472e12591ca88bb0e5c22e4457872e115a1e6c3930799123e265848e891b)) (q (ReplayFast.packedGroup 6 0x367e1b385a49a3b521468e943d04da4b5a1f2cd812942367c1f291be9b3f1ccc3708d81290a52846e1852f06f2367c2ad83d31a3651e6032827304d613bc27c84fb0b4a0d9c16d94c105a9367e6cf8d80a8c31b842ab41559b025284a4294a91aea0554a3c880882ab0554a508dd087cb00dca5641559b0252146ed8d811aea01148df87390f2e0e8c39886dd07120904297943d0ab251840948461298a0bfc139815500ba34aa0aac6c507760ef42d6860324fa20bc3eb87c308e6081c0aa842907ca1ba2a62c6c51b0252842ef8585043a08441bc94c504d6015403283bb077a067c2d686030b92206440a87d324aa11cca04820702b20aa456d54c589de13e42d2836705b5530ea2d8de6a8c33604a5085df1aea50f42978045237e1ce437a87310dba1614a30826f1a5553061bb8379297f046416454bd8092065404954618d8a0174a55808707760ef40b7822b0b5a52dca5d830728c152ee0a8927d297348040be54b7a8661d5441954b59a9a11946bf54b388ca3532a1ec045287a46faa55c05d01114b5e695862d1a2d364e02081772845177e2ef94851b26370c6e58d6d0a5e09bc68d83d3006e46fc39986e10ab6367e316826d1b3d364e2ef92d71b2637faa1ec7330dc250f26c9cdfb1b2635d28d9c45f1ae5364e0228241079e14bc1c491bf23661ce439987970dc20e8ca1e85590be21d962c4872e8bbf52142ef8e0b0eca01946e88ddb1a5635fc707803929651d966c987651ba1374e02e817701111d961bb837904d613ec164811928b65214a5587651ba611846aa54ab9bda11846b0476586ee0de413584fb05920464a2d87651ae611846a64765808a09543b294aa9b2752146c98d951ace367402282550eca09bc68a54b38eca46faa54d4a91b860f4ca5654a9a90a0f3c1ea94a8a96311846af45df8bbe37eaa57c09b018d177e2ef94aaa95b09bc68d54ab84de348aa3dd47b0e5952a61378d1c8bbf52142ef46eb8dd60e8a96bd4851ba91d9601c83d30e721e5c412840d080e14bc1e9805d0e621ce439986dd0dea1b843b28089010e156411580e50b7e4b5aa21c3771a171604059828c8bbf0ddc1b68dd11bb6342c6bf8e0f071201141ea85df1b22529c412840d080e352c6f280a92885529e3cc94a58e7609522efc52f00ba091c2b591bf0e621ce439986dd0e5e1bd43708765077a17842ef85db011215642ad85ad28121b143eb87fca94700dc12a54a19b020e9c1bc84ef04d6004c1d4539fa73e156aa4fd3610ab152762b5872ea93709c46c054998ae20faaa4bcb37292352446295495863e1922a49c4f907fd52461808305194d4d8e28a936304a9523e26280eb041152363ce86dea91728e41818a3ca913147c70554878dd21ce2a42c3791beb151c038826a9b4f369c6fc862d1be9520e00e826aa47b15dc91e5481883e4b22a3fc09328fb007406d547b8e7646fa408c81128f31cec1285477844e0d3c9879475a7020772a39c09d28e31ce437d80caa8df019c1e6546d814615c41f6546b813a032aa34c017004a036aa33c71902f9519639b9463902617eaa30c37928bf2ec41828adea853019c049470d8e1a1cdca14545d8a4a0e9aa2dc37706f2516609285eb0591515e2bb85a4a8ab01449655453901a1642a28c24f288b5114063442188420ebaa27c003000a0a143b182b8a89b09dc16a4c3b997e0c1461d544b8136032aa24c327288f15ac94154458df21cd2a21c581051951061e9852f00ba0ef2a1fc6a90d66190aa1ec3cf0a5e4a12a1dc477252d50e623b94378a760f32a1ac525075950ce2d785c8a8630dc432a87f8a85f1b3498ec231263950b63c688448bcb17a42f2542b8caa1a02a14c041049d509e11d816109be1a9424654258c0618ba9b4c0eb26d1508e0449421a45e46faa0fc1c90cda12e29dfc6c1277d507636b8644a8371b5ca075419a5e60e12a0bc1af282b1954198541386c24a22a08c6d50b460d84346540f8472137aa06c6cf281708cc26c540982a2180c23954078e761cb2a02c2ab05b14c661a69318a807474c01782bf05f150061618340a7ff16b42e453fd90361c7a9fdc16b091d49f63018630907349f441c9141081a462a9fcc123023e087a8c3d1871e7210248a753f7835e0cca8dad1b522954fd60248146989b053c0a88c4ca7e706f41ad81eea7e30ddc0de821ea7df06f41a153ed837e0fdc25d537d81064df29f5c1bb25fb03b497e53b782b24eda9f4c33327cf1ddc3c25397a72e0e8a9bac36326e94c5632d9314a7cb08e494353e3846249ac36692550f060e129f0c2250d7e030437253798ff24de2921c2250e0e1c8492153df81ca08949eed35527b7476407d53d9a6f603ea902c4bf02a248129ebc05b04c54f560418180a7a708a49aa53ada75a07729e8c6ab0c36188494b84b8a79f012404953cd82c60bd29e5c7c10fdd4f2606c93c786be4a1a9e2c0d903dd4f0e0b5848ca783058424653bf89b24a36946867ea77b03940718c08a7770e5c1ca84b6a77306f40f953b78c1e0bb29a0c3f9038e12ea3dfd3410f7d4ed639287c4a7670564307921aa76301d407e53afa62e077a9d6c7210ef54eae3bb8756a75309644195319835e195498c81dea74f1c5438553a580b614c491953a3a62e19fa9d0c1b109514e7e37087f6a6bf10ac214852f26be0fb29cec0c70dfa) (q (ReplayFast.packedGroup 6 0x555e07193db259d555607285ad0855554e2d69514aaa347440cf554b8362552aaa7c83b270a134aaa6c22903b9552e11481de968b0c0c1808b44aa93175c15b55478f9e209a6e9c0351ba5527ea4f91beaa8b00dc02d9422a93b0914287949ca50b04442f087668f271e4c94255438066201aaa0c05b108d54fe3cd94f8aa7b0f5441245598a621562a9dc2350d9e54e61c29239257d4dee9bd80fc8dfb1bf41d153b5a76a10a2a9bc7c3085154d69d3817a899b131c2668442aa674b6c2e455318a2a4882a97c62f2a5b20ac3fd552b80be14d41dd4421809e149c21046fd8f321bf4065552989e6477aa93c05123bd5496280845c8b0302cc2c08402aa470be417d82c12a43099c285536581d64d92a8fd51309b1547608485d52465546e1b5868caa331b342d682312a2f543c1c255158d964b3ca89d2db0b95544637c86e2aa1f4bac3c4550ba68a19faa83c11b08ad496e1cb925aaa0b019c1e453838daa503a99ac0c1044a1afc1a7933527054d2633681c906854c261a7834d16114ab6361865326914866038930889ab12fc2fa84d5255a18c287dc35d2529418e18b82fa9e8b1374221426180be0982704c04b088e49b47044e0d8df64862704c051009638c23e3c661096919e62c084008bff0e9c0cdc04f009601440188015088e149c1d28525033649b41a8c0150062066c23183511e81114618f84a286a30054018819b08c6407c00a803103360d4423191ae86a30054018819b08c60d442868451006246fc398879b2a0a4632228c0310a1a46fc39886dd08c613c400a83ff084a5404a79917886a313c428684ef2362408c7a28ebf259a1cdc3bf87390e1e1cc4120810900620e3c228906300b6026436d809b012e42547068e09006200541468325051e44bc0eb8351026e0d54116817102ee19e4104878b0709114600992cd0e6e1dc439c870f0e621f1c120810900620e3c13582dd04da43ec0bb8309026e0c3411386c903ae073c1c187870f1620ac3d5862f0d32180c2ff860108a21cbc2b484aa8337066c7d24099871e043c04c86da8337541c718418b8336062c10f55078a1a3b24a8384f10a1a3d3ca858f92aa1b06fc25e550b87fe46fc39886dd084a54042178f8aaa13128c30a849aaa0f3e9c7a791bf0e621e6ca82c64b29f1540e298805b04c153e604e856929f1540629783d300ba0eea1f5c56907d553fe1e99170a9fb14c49eb46ef8dde1cb2a7dc52f07a6156aa7cc40b07d553de20683a2a9eb1a9434453fb8c424feaa79c4f109de10bc1e594f1803a0ffa8f5c09d0ad2102c8f583eaa9df0d8c9f254eb807a00dc70b544f850e071419e44e382220ae4a7591be8567513c27182510e621d243af82b2a89f0ad4a2786e70e6e093aa6dd1bf04c634de8f3873285670ad415984e900160a12696d4db1a5a34daa76c51f0bae46fc15b94eb8ebe1cc269bc2971a6d34b6a6d82971a5953a62038d48a9cf4c3c3768782a9cb089c9c154dd8a4201148df4d2da9ba34b2a71c4070ad2165aa70c15504860ddc12e825b0e5a1b6c2b194df812a0a32a6ec4651a95536e6a982d8a9b30b7c18654d780160ae291ec2310d9e4cca8d9c78d10611d9e15c87670e593746364863110621e341c24da18d920e126b6c29705a930b65b58c33069230b26a9cd531afe354c6b6945b2365358e6bf94b31ad9354e6a985210a3e37426a9cda11aa648f46b1547f86ca0b6a6e7c4fb09e615826e5c04728fd358ea2d8d629b6b148c2b04d539b4236d46a94dc580b605dc0424db5a8b637142318dd09b433684a6084fb0b9e13cc16794d71b9634dc1288737102636d46e8829b1b9e19ec2fd86250ac1535ea2d920aa9370c0c1838adaa417380c22f8de69bf3163c9054db382aa096413d4da780b602226d2cdb308be36926d0d45b0556055412185311b8e0e2402294cf2982173c28084f3059a0b3c12a87310e721cdc39991dd0e5e1e5c40986e11b4e36846fc805b07aa098ca4d82609b43055429886af0d5236841d18559080a162434585a51bfd37e6690845f1a55369e69e845f1a9536861e7854b053637e4a6b862d1b4e53546d054d782aa14c42ab85fb08be161c6f64df99bb637e4a6ac0672979533e6e3945b299e358e6ac845f1ac5534e12c94d180ea09eaa67cdc7247b119491e54cd802e007c049523da8b611846f7441b883648f2a4dc7330dc21ce437a80870112156c071822b029e0c1430280fb05da1dac3815485882a37726c0d22b0b2505566c094851baa36041378d231aea0554a4d8515237e1ccc37087390dea1cc436e852f07a60174a55855b077a05bc312846d1a37127c6f841559b0209bc6ba8037007a01140aa8d1b083e3432a65c09d07d5526ea4d8dfaa88715ac2b48d8d28863782a64d4c9007200cc69b54c99a3600fc68654c79a62510c69d54c58a5e15620aacd8104e20552a56cc31060a326aa54c501051935ce08381091ace516c6b954a18f3e1caaa3cc5710ea649ca0aad4a102aa177e2ef85150a2635b22efcdcb0a4235e20aad4a11b02177c0aa8dcb28f209b46c054799c16117c6f5945b287b0a6416a4dc3863e190a68ec4f90b490f961ea928482ab3604a508d750bbe05541f28045237e1ccc3708d1d04da370a96bc7c10fa9370ea428dc30a5e37526e1c3d5250a18b46d54d1d8bbe35d41bc94791a39) (ReplayFast.packedGroup 6 0x59ae7a6803d1d8d43c635e8cbca1bb437487883cf21a125de4e0830112ed513e1ac82bd289d59a616082d4aa371ab4353951aaccf0a1c05a427385f209cc17e5665829e25cab31c6c9070131a65c28c69069a32f25bac34b16e9598608d814696e70d2c5b9565f8b1e46ba65cc6c70d9232e262fc05d108d2c0e5818303163d30ee62f8c3aa46300dc918824eacbb017402d9044acb73264670830716515966a759402ac3b130cb0e5657a24644141ea8e7cacab15ec14656538a7e0f1ab20c4ef2c8159462c79318ac9f33045c3834d18d559368b6919f07a63aba621c151029e310a163d4eb058d18deb028636ac9714c482256498d921b34670564189e216f235bc5192afd1ad635b86ad0d6a1a9cb205647a2ae46b41e79178ac8b155475b80a7a2ea0f448a940a5814e029410f56438026005407856418a8209aab0fd1d12c3e00bab09c9a7135623bc4bf86bd0bea13143019612ac7f08dc0a0831d253a07cc048808f037206ec017824d05a558f6284845aa1f70af487d963b84260be2b1cc3d51c3958de0128146ac4f0c14b1356358c5a468ab19c24b049a26b4acb897cac630c1cad1562f82920bf2b16c397283e286ab15d57b0c6558a60998b7cac4f1af411181332c4b17d4a5c557d86b60b14abe562391820c144b15621876613649e59328ac3f04ec0cf55fd862657f2416c227069e20b48d99118ab4b13ec28085bcab4704cc116834f105a1e1c3c587150e425692a5cc14f0c0a52e29c3c2c5270d1c2ead1870aac3b180ca18561b848e4a12b0cc1bd06b6585e15e8340ac2b092412682f6ab4b56940be5613a86219541a69611906e19fab07c4c325c2194cb06c7dd0ffd582ea08834d035e4eb2aacc5370ac116ee2dd9558a58f0b141a051198d7a17d431844d38266134c885d2c702f53c3e88c8f0f2215582618f941c819315540645607809a051a6e1c6a70d62370ab02c3970726121ab01c24d072e17ac285560180ae021aaffc2c105f1032618180c8abfb0b049915003a0060f447fc47bf81ca1efa31bd1d5091918ce31b86950c6557b6af68be4abf71a9c35883210c8557e60df81f0abef0d2c32a95f58bea19faaf9c22914a957c607587bf82b21efaaf7c67f262f4c5c0ee55ed8bea2f8a3dfc3b30c1e1efaaf5c6bd0bea1a12af4c15102f5579e18895e0aa23544406554b9a97218c2af2c6c709b1578e012801f01e1578615e9214abbf05ac17e55dd82b211caaedc2c905ad576615e82d88f7f1efc21555d7889211ca62fc3070602317aaeac31105b53c1e1178f06aba70e6c1ee55d187363c62ae7c21305f91bce0a7956c8dbf1bcc36f55cd897612d40e19290ab970e6c20952818d96134274bd2811d2d3fbe1ea83d31fdd57262979362ab8f181418286349e0f1b2c78384d8ab8b4e9c0be55c38cf643daae0c6730ff1554627b84f52aa156fe0e481c108b5491620c9244ab7b00dca5183d300ba48c2900c181240218c2addc16b05f556e62488648ab6f14bc2ab55b587ba1e0440f4f439e86388c1e98f26ab670f4483e517b9d7a45641e8917a8dd701143755453a8a61cd207bd1d901ed098629a8260ab63089cad7c34f105956b63ee8784ab5717cc39755a9882a12ea8b8c03d1c1a52ba001c03d1c1a000a0fdceb3229e0f448b841e3a07e0f4482441e183c207ec0f155a78d5a1a9c34441838c6e20bc38c817f830607f40bf55a584020772ad1c76b2ad956865928c8f060e332aacfcc99188e0c04594559da04239141ea8ffaab37012c049559980c6123aacbc1c90689480e8d983809d631814901937c9d2f3ac474b8e8a9d7f3a7475f83cf1d255656037847f0799564e041926eab2318140a7921aab1f1b1cac6c22f09b1561e7e995871c69562e37a8750ab131d143cf9234aaf30054abc53c189264f02971ce3f1fea0f447ff47a387664b8c23a87cf0f45561e1e88fd4ab0b00d471c5583876611d2ac0c3d307aa44ea95fd2bf24721e3a428c1af10a1033631691a88193181431a4003819a000c064557f8072021c92cd259104955f60de8340aa5b54b431a557b90562062783c7ef1036170a782cf07080e3c12787c4091e1d55e600e8092a48b10c492255778bae041c15c45ef8bde1cbaabac1072a911a461248690a84300dca105285871e4a12271c5e109c551e61c69478a40b08bc902533384564cca163c507058d213e28c884e89ab1af426a54b78b5e52da9bec22b26f94c7e118931eaacb14dcab255578466555aa71c51929c5523e1ba948ea6d703ac9b5535784624d5aab9c2332549557e2909572a9d7059caaf506382be418aa13c04529d5505e2499426a8230d34a0b53898cc65042987c227261d493e11c9388a39f08ec927481d848a20723f9c2410fe51e3e367878e899313248e75573808a0e8aa9ec5132a7955c604d856b05054f0e31093c2aadf14dc29c86b8aadb1814176556b89b24f2c215556989fa13d42b044538cca114aab3c06f079112e6109820d03e1114e0df8453097155962b985230a15558e29f83caaac301ac10f555f84ca0bea216c0eb0b6e10b2aaec4651f4936be16682cb03e50ace0aa8daf1b1a366c19382df05655086a10808491a308b40be48cf919e2344285555b844e08c41168a34a22f441c2039116a64316b4072878b0f121c1c3e1881b264203f2aacc5b90a15)))) (q (q (ReplayFast.packedGroup 6 0x5d7626284c1014615c41f746418c2a1902badc01f028d5d6639d92ccaeaf15ac97f43e9898a13041f45755803e4a421f3c4c5098215a41f343e9813a0fa2ba9c11b005d5d4636e9440ae9f1d24050828503661b6aba6c5e1056d0fb62b483ecae971e8439d94a2ae031254045475381d65c02385c2450ea504160828103020e1c2aba4c3790c2e1ae233cc0b30cf15d160389744ae8f185432151b7a36e09aaad9c3d52b65400e838907507a6394a7f7cf171e420f3c79b4e3b9c763fbc80157458a8e0f2a71dce431c720f3c71d57438c3a12329d6c1af275a4d32ba0c5e70bc61ae2b9fc6190d72179c247573d88be403a8d9c2310d9246cc1c2573b8ca619f2946d28d09a14b5607592d4ad530d3cb5455398d9a54e2b9cc6130c22142ab9bc6cd0fc6481c91f5735870a081c3c3871527a95cce1188301271e4df2b98c5af10655a062cd9680a83308c4a0c557baaf6316a18dc61706365072969c23101ca1b342d692d2ae5f180c31a572d86364c4aa0cd41901f95cae0a886030d920e143c387150fa620ac468940908c618c29eac22b27a94b9697296a6ae531b4c34357278d8a502c3f687ef1056206c31797258d3a172ab91c307246d5c860138400811b120c03783cc811718542464001811a0004045571f86b64fbab8ec14501ae07dab8dc57708055c661e396532e2f150c35c5715aade1582872c5ad0b5e2fa273ace7521c95c4e36b849709bd5bc613696f0ae2308c4710562b8aaa58ac62d570f89de477ab86c5af18b55c2e1188382ae130364b83c3652e0d5bd62aa85af2dea5092b83c14103ed5c1611886cd26420e0a3aac5af05521d5462d57038b5e17243aa82a898b71b1462d57018b6e4da4b7382a8adff11248cd56fd90561c0a88fd41901f5440e0af819e9cf7440c88f83d51cf55bee13c8277033d5be62d68e20adef0394a1756f5aaf6172a3dfc5ad0f7d5bce2fa92a6a6ef0dac9bb54db8602536aa89c6c52a255bc6137819eaddf0c5c99156ed86ce1a3ab75c6c92a7308d4a9c56e9a6ca4da4b73c7c30eb5521e120805b2803521c1274c698166342ca00802e98cf2e04633834d195d2eae1a58baa96ef2ddc63456e58d961b0466056e399be325c1a78b8eadc3170cb6fd57b0c5d371601a8dc49eab0a1c7aa56cb8a425b2ab58c5852d6143c636390f0ad0f08acb434cb98d8a32e2affc61b2bfd1bce18286f2a70f19b49c353298b6e4ca2afec61b2bf955f6333957cab771884add52458af249129f6c66927d94ed626293b48ecf091c3b3414d829e0532accc0672b31558e21a9562adbb452c79a84092309442e117910aa8a300f4a2856db994a31f41a48b98adb328342248a16adaf44143758fe48a6f14dc2de56c78a4e0eb2a99c18125ca0df27aac1c52d093d2e7a596c71ea93d2e22f84651e954a063659533250131ee1a48c7a8b8b1714b5347538ae21d4c40e56c5ad8a5a9ab6ac4e90bf55b4e29f84350b79171697385c49c435b1497a4e199c320f3c710517d87aa0f448be56c5a5ce2e9aa4cc0a329313f8e00c96c49fc33f842048fe2ada3017c919522fa01e3d3c231901e9f6b48bc1274f798a3a408a7bac05b00ba3ed27b9cf731ef2117c7ba56cf85b65a8416a56cd8a2a46c2b65c5190a264082b64c5150a3614848ac50edad92119423090ecad93436423190cead8f11848084ff39fe63d242318ffcad8b00ac126814705b15b0e02d9420ad83128c24c8161091d5a661a49698aa3f1b2ca8f4afb86062beab5fcf4d02ee3f5a21dc43b248d3dfe7bf817721a15af68e881a4a327453c8d4845f23255aee02e805b20915ae62ea85faacfb17acb3e545181365142b5bc0411c4d5ad628d91bead6714848b856b18a32069aa53c039294e54f2a87c6cd2a1e4bdab57cce10606311ab4cc1af29c930d61828c34a9730c14a5c4acb95965a62b56c22d060e5a9ab55d3f908ad2b2e1838acaaa27135c2aa951298b715542e54b45846a08b446a4b01968a316c1838b0092ef588c4bb4f999f32117c7c056a983625532b53c6cd07091bae29086eaacdb0c0c1838af8ac4759b41839622ad4b4a0496dd2db0b8d5a8e116817aad4304640a3569f87a23c9296ec6cb25b9171636685c4ad3b1a9c3588642ad3714c49b15523a5ce4bd2a90c3112c2a548a643c3112c2a05acadd95ff2a412e9e36685c896ef2e9c1a5834f16ed2e9e6438349174d1a0632a81af0d014c5e32993a08d034c5c340569996de0c0456b477da7a61df49a64c5b968a316a646cb11060230ba4bbc97711bd2dee646834b069e2dea646cbad06923232aedd5db05b55a5e5a6830118c15a565298a9ead270f4478b56918bea4efab47c77728215a3602f826294a7294c52a834d15095a2e2c7942aa18342f48648407218143c636490f0a4fb1d643b64a5386960d3c52951b3a36649f2b44c49303415a1e116822314a95a161ac8342ad0708d426c56818b3e142ab3fc8230cf903de07b84d8acfb049422d4e759cea0f4486c567b82824a62b3cc12905ad576e1ac95daacef0d940a082daac770af4b1d8340aceb0d9416a548b82520b6a540c047012529e6540948b060e0c1453c4a81953a29341808a80ace70f0c039567197ae163c5f2547d802651f2b37c2c10bd92c261b2813d03dd2b2e567830315952bce584830315e559b6b1183031169) (ReplayFast.packedGroup 6 0x269c9dd820b2e2623040a3899f02660ecc7c547238ca606c426082251242038c2d786bf306e10141ba8393072a0e5c97084492c1e1f843ee87230e4e1d643e0834d08de49acaaa883522bd60de4d189b912424f8444458358736267ac19c49b2a12123ac18c391072a108c41c89a2b05f08cc96e582d87260e5c2498488b057234c8e688b8b0530e541cb8981239a2742c13c97127f62822c12d3fb12cd608e44093fb112d571e36384d0aaf7228c4458555112616b41c9839730420ecc44b93fb2af6505c221557b9102222c2aa86c510e655ecae35821872645d2c0fd81f14421b2c514581f8d8a1b1c50f581d84565642c0dc8e927f623f23e3c395072e1f1a306c60d27a521de43b88f28e470e441cb87e50fb61c8c41b869703ba49e446081290bea3e5c24b89c0b03303040ef581787260e5c302860312c64fec4d5581587220e4c8bb83d122a9604e15e82d4b023193425e580f84765c4ac06d2e91355581630a84912c09602e40f870701f160261a6942ab00f25fc32991cd135d60161c883973007434c874845f21ed60061e89166afff0e441cb97f6affb0e441cb97f92ff745142318f80aff30e4c1cb97f9079e459c2308f8aaff3465c2308fa4afef46448a5845f23455fd606c842290ef22b40118391003621dc04980832fea3a342308e30afeb0e5c75457f388924512bf8c1bf27755fbe1cd97ed87220e4cbf5d1532fd33a34bf3c3d3226d5f9688983d11cfd5f8e11b814103e55f869f381f8ac23194c97086bd0bea1f6cb0857df837204f40f957dda28a4c448cc57dba6724b240f855478c060c1ca0495470c615f662c792dcabf308dcafc569186965a42bebc6b9095a3db2bead7d305f5590e21b9642afa7150c310946eaccf0714b3357d19c0e10346a24ff1869650aa78ac40d0812378a768cf151da200fc7f84f15807a011478a57cf8162100abe6c5430c2a51ba851c41521455f2e1cd83d8af9315cc2ba86b8af8f16842ce850aac9f0d940fb4bab8d4617b25bcd64f17562de41a78c8a97570d245d557c5824a4822634cd0b06b231a2be1c6b10d4e1922b64d6c92d963fec2878ff8af8340543169018819b03348d257bf9f4211948d44f2f9e5e117c79d57bd8c2a122abdcc09d018d535e0679636a3db0c9ca6b8284903b52648f6881c8bff17fc1d4577782c2185424a848aabcb039497493cba7964b3a96bc2332bc910a630181510b5a039421492d708e5577e2eb97768f3b1884aef479387aa1e4ca9e472b80ba14bc1c780330a1e091404d856b0fee1cac3ce86e908965102ba5c54704da485413554f3885e559aa49c405088942b62179744833710340cd909c9edb5d0422d419b83363db4854c4052591428ea79842f075e004c00a949307950d4621783ca833710140cd80170751066ebde97b92e965ee420281290816161405b945d06a20e9c278840529e60ea400a819b07fe42b421290a286a301d485483a706a20ea2ba5c405252242c423b974b28ba42d2ba5d29108da3f3c852974b28815ef620284f3074d428e7e590a32f775d2ca8057b9880a4e4473257b7a25a1194883572d8c2e5cb2979d2f301f14d6611280c126b147de2d791f724d55ed61a492f6af670c04b6241df835e0d340ef57838a4616929b6d7832891132e265936caf6317941644df98d7e37e2ba9c4f30b495c9661d8b4881ff0124ba940f981f207fc07f46358d8a1e1c3c4882b10365c9431a57af84260d02bd6c4d908d61f243f5568b8d8606c4a7244ab89b24e1425553e986924bdc0d793e8a58f199c963536b8d7e5a2a96dd2db259d492e925936aaf5706fc920829b03e95ea640d923eaf4f185c32450ed8b5e54527b9d0ed1ee5232e4d189a1005d231e46588c7005d5e9624f827504de56eabd1d215093d05fe0bf938f845a4e3abd0c40507225e3441c574d82225d32bcfc51504a15e763168f28af3715dc20057998aba157c28557978d560d02bcac977134627cc4fb8967119608b435e9624af27092c14e579189fe13dc2b0578facfa0b52b1ec1232c7a4dfa7bcc5131ef145968b29134af1b140c27a85a4af1713e42788560af13185c17c4591857e0bd2061d37f03dd003e2b592cd0e621d241428735101a1cdc3b887390df61d7c930829f0542146c01e856b065a0cbc2eb82df056e003c004810b10961644061822704460c22061c0c304622d9a2c8c2090f161ff4bc38c3f25ea1642bc3c6c30d7a0c2abc2d4472f071d2439892ccaf0300ec0eb80caaeff146c6c092ccaefb0d34632577b845a08c452455f18b6e57c2bbcc56b0b2d5dde29882df0ab620048ee875f04c6002415b56d1848a026c36d539d84865b42909d39d104945ce28f9212a2cb45cc22f9164aeeb1454a51936129f548e696792392d4d5dce0df823903e5598e041817aa75f038c9ec46958d2a1a4c224847309521f463ee87d0986f14ec1e341c3838e070a58dd3af0cfd2bfe58d830706062bfa58dcb1b060a30da9a2c67f268a598a416c30310595dbe0e491cd08b25dbabb8c1c92edf19b41a0576d90865dae3c68382a7474e8c34b41c3838600ba758c3051d614d1e9a38380ae435c8428557698436123abb3c21509795d9633084bcaec714ec24751cd83924732bb0c6650cd2142ab1bc0152c6d5d7e29c86190a151eb636a868a87d300fc1f487ad0745)) (q (ReplayFast.packedGroup 6 0x18143fc85af259e1fb4415892901921c8a4a9d80724b21a8440d8c5b13a9241e2d685b71299237e1819236914f0e4c1cb86030c0a584a434cf191e62117c7a044d19402237c51084bf07260e5c514981f135613443f489df120e286432d899309a2237c5108a2910d2254c39192b5068e229c507c3870c1128061ba895289a3237c510981f09a1241e50097f1120d280646f8a210f8e28cc1cb8395239a264c32a8371145226acc0f84bf07264aac3f489df8ff217f4b6097fe91bf277cab488df14325fc44f9c02d0722006c1c983972c8e5ffcbfe8147032a49bcbf683d507a2608246fd56913be008c1c88393072e27cc5008a0f11be591cbff97fd297a564c45357f39d1a3a641e78eb6941f0e4c1cb93bb141e0ecc224916693e755a44ef80230722006c1cb843f13e60e6cbf7809327765fcc50758358f161c1c3f1583192ca020c44053db87260e541cb86ab0d5a4f6ac16c6310c661814c0a582b87a611d2c13c6c72555608e0498920b0370dc41ba8918b02f1b14b7a571387260e5c3019712b02b25942aa8974916b141c27a850309fa0e4c1cb86030c0a233c9fd88b4b01b0d6415e82d2ac4316dcb10580bb00e4f9c92c85552a5d59de18e9676b00f0e4c1cb86030c0a609a9dcc35b27715e861ca97a0af5f038c4a25769872a0e5cc1552bb869a4aea4b5c393072e25ac9fd89f8aecb0e4c1cb982291130e4c1cb8151029e2222b89c60511115a36b4688ad2cfe0c1c318568d869e56bc8a8830711a55a2e1c9839712224fec49c567f87260e5c30186053035597606c964eac27281c9fd896eac1f59fc3f5554d8dae137aa8dc34f2d150ae62f082b8a8f71b0ca0c53e786ea25129c2c3b326514d6e36685caa4b316bc4a25231a61e1c8a8f9d4752e1546560609556a30f16bc4ff5165844e06c40ee51518ca61b0c33f513fa7ce504210cc2190d713cbe7978f168ec7185c17b42b982220c9c15c876324e544d60de833ca1a344441e79122a19f00443d883ee9f47090401e809d26b53e5e120851b0ad251ea795c4051d4f00a400d80da92c7461c4b1913f08163c5a4d9c4250885258e203840d1e5524864b18391124226cc1e8914a93670e441cb8e8b1d4e117c75a4963872645b2490c39107260e5c4d9896305ba248480991650a4200e48df873123ba1bac02e88ef108e1c8c4ee89290d9a16bc41994b70eb61034383935693730af417b82f50d565eba4b1c9b312c6248671f89210dd5258e4d989651372258c74fc6eb2025258e1c982712cba152c01c89632462093c39189dd125208c439c86cd0b5e172c37a882101121e3418096a6937325944d989b9004613f44e3c26b04f526e617f831f063a277c39188c30c0a08b4364814f070a1e1c38a882b11a2119431849b387223a2c1c991351366434418f831d04ee3fd44ef87231186453401b822d04aa1cc436e972b288126ce39183911fea0bfc1c88e8b072644d402e80372462093c4ee89290e721bd4a558301060e25944ef97750c2e43b4a0e89d4935f273c2249828935716bc4a949a7a4b202224d1c6ab0d4619124cfc6d30c89258e1c883951fea401c204840723e63b4a490c391072a3a2c74f840708123acc14d8e1c91df14d4b4644619f2e45447d18461232922264bd93fb14211f861b9837512211c8e39189c712420dd444480e313721f8405b87c7135e130486789b313464e144778225036210fc07d93d9134e267c37f89630f7660324d1c99f00521f8400d80db0e46271c1b589a30f8e26bc1c88393072a0e5c1cd8441228a112414d89ab2a364dcc9edd76908794e1606c87e0a19f1f8405b89b91242555c44447e1a19e1c8c4e387e113661b544448393072a60c49c289a301820a644778441238610f49dfc6ad0d154e16c1887230b46271a867d8310e46271c1c88f190b4660d44d147e1937260c42c287e09eaf0e541cb97649383038c4bfc23301f5230611993db09b120d62d792dc8fc324842d7982f11111c8e39188ef124220d44bf97090fc223044dc86bf138216144449433103e1c1c99f899e93831c8c477897f01b260c241ac72311de20d44bfc9a30ce226e4bc6858f306202dc49089b91112267c35f9433302a602a41ad709118208ac44447238e460894444472392420dd439189c1302e1af48679837106a3d5c4d99385108a25fc0d787e10e4a4efc4b18325039a584a9dfcf57136610fcc1b5385898a10fc4d3497f9eae26cc9c28223118225fc4d593bb82c260b24bfc72313821af441a892106ea605c1cb839512fe4734b0789aea70b433c1cb839512fe47344d781b10e46270435e981712420dd441a84c1108a3d5c4d987e10e4a258cb0789aa92c705241c9839727f660b44b1814f1181433e1ca83970caa601a7abc8350e46270435e981712420dd41ca8397097e08a426c87e90fe21ff4a189806906b24842d789b88fc3248407188888e471c8c4d982290d82008c1c884fd072a0e5c3f091cd12fe06bc1a6865509b24efc3f487eb0eea1c74a0886972a9a0aac460812908c611949608321219e09ac4b182df1ead1f8639189b304520734016839100360e4c1cb89af0fba26ac9fd977712c623040a3814f02663e2c7c0899f07a2134a3eec2290d824b849c284d88e4760dc4dc960513561f744d7872311111f760e69605135600b400d8393087e) (q (ReplayFast.packedGroup 6 0xe441ca8397230245142048f3087431344362844d07220e5422488ad06e6181425390ab2282402476883a109c5129e26084a7097a2462456c393072e261c9fd895e909b441c22f911c8fbf1aac345478f8bea597a25ec5af26f11136226878f09a217d41c88395231a455c20484071e820a6c8d7444d89a21e3c1c98397097a5fc442689e90bea11349fd96ff13cd1136426878f0fbe12f4bf889e9089a13441c8839712ce18143e889e727765bcc0949794913708aca5c484d897a0e4c1cb87e527f65c24268878f0e4619541a59623109a08c41168872909b17d4421c6bd268912f63ef84d10f1e1af425e967f0e460d2c42188ad060e08b49019118908712f447384bd11e64eec47e878f09a217d435e96f512091f7e3ef84bd09a21e3c42689008fbf5fc442184d10f1e1af432a8507064a00b401485030bea1f7c164828d2172424c193928c909b21343914889920e461c49b484d8caa08d4b4848438f1e134432a8a130982287c2fa86bd301627523e8c6010fa220ea3efc393072e4fecb3b849d2ffd1e3e25e844d07260e5c485878f27f61f7c4fb87e5ae12264a3efc44d07260e5c3c793fb142213443f28a1b109a20ec2248a250fbe1f4ca04889b11c51e3e3c787e5889a12f4bf8890a8f1f11344bd84bd121613443f28a2514362804260878f2e260dc44ad88fb0ff21c44260878f2e260dc43fe87d70c0228449dd88e313c6222418293d511551f962268a1b098212f4485878f09a25c4c1b886c72b8e28643f4478f872a0e5c326865b2a1a286a25ec72309a2113442187e5144a08a436384d90fd21fd43c68a210c9a0e541cb865b143612f4109820b0fd61c741c9834924a21e3c95e830311c60bfc094897b03424fec24c4a218d8e12fcb89837114331fe447d895a940f0d241c148fb8b5e28ba3f2c4d1089a210c47d87e514031b1451748fb872a0e5c326865b096a286a3f2c44d0fca210c47d843f140923ee2268843145e113442188ab098a134422688432e260dc42d687fd0f8606bc11280e52436222447193bb14224ba44f1484389a223ec35e834d0caa17d433f88430f1a280417f95b10e4528061a685f50d7a195433f8837127b1dd4a0882ab05ad23ee32a84d10d7a0d342fa867f10821c8409492bd0e45226e9dd886313c51f96226889b0caa1f944fb489b889a13443f289f70d7a0d342fa867f10861e3491847e58fca1134bd047e5839a3a9a36fd117225511363e3844c89531b7c044444d889a226c25484d106e2196c47d81b70fca24f432d84c106e227744e786c50b5a180cb06883a927b23ecab481cd13e51f96ab481cd09821344016839100360e4c1cb93fb27761f940a38133127a5fe47c049e5810638c247dc4a9084a1344220956911f6264cb84890511e623f42aa83b33041264e011801b093e608a47dc44d06e2226c32d84a92ad206dc26084d107260e5c9fd93bb0fca23ec49e496b8d8a254e2aa8eb0927b277444589650d8a16b4072981c91f7008c00d8093084a0dc4abd80e5045622d44ba814f060a4e9c9be48b587220e4cb2248a787220e542d197f48fcb130426888db116a230c36285ad0aaa47e2254c4a91136196c260844d06e213441c983970fca23ec21f893113de272c2d786c50aaa229c8fc48fb89a223ec44989e52e124e0c24f88cd139a27fc23686c50aaa3ac44b547e589a2008c1c883930fca27fcab489cd0aaa59148cf9153297a5fe23f2c4a911361134268843f126227bc44780e30b5e24f439144a9889a12a4ab48029080a006c0e680db09a20e441ca88390b0a1f94011801b2fde218c9dd80928fcb2774494888b0d8a4d62254c72309a21b2444d81b70cb61134011801b07260e5c4a9938313261f944188a07107612a40a48a0127f64eecb118a190f0e1c540499569305a5fbc23188d11185286626886c90046006c50c499389a21b24011801b07260e5c3c687091326127c9fd96231433024cab483852fde08b44614a07889a226c36a8393072e1f9441d8a01091e1aac1b4868a9403218c4e749f9845a5a9a4efc44913f1264e1c88395072e4eec43189cf089224a44459181228a10249ab486389a20e441cb839b228a5b64ab4886292a7226c2268391072e21dc9dd88fd089245141cd88f290ef00b400d814710ed24f60db865b09820dc401680230052006c1c983970d92089c1a488d313ce4fec9dd89672b22231a469c6c910765dac3f248a78c061814c1289e69137134450b86c5089a0e4c1cb88a7087e226cab489d113f61554c1083b3140e4fec9dd896f1d62234a453c9e9142e13441c8956913a20e6c431c55522a52186358848e889b13441c98397088a113450f8a17109a28349fd89750e460c0c95f834926ee2412226c445080a607c338837109a20e1c22688631426229c25f893d113616bc11992cf21da1fa496e854d0aa21fe432b865924451136c0f837109a2130432d844d12a5180622495dc889b607c226865b09820dc4268884d2eca181425587f90fd2571a255c5af10f911360db865b06e208ccaa784d1259e1fa43ed82330982101433884ab095211344c988610c0218143fc85af1271180696787ef10361fa41c389ab0ff21724a8a86010ad215449114993a59e1fd43f4823307260e5c4c989ab0ff217f424781490e4a038cb4549ab8b5e5a2a4c9d2cf0fd2) (ReplayFast.packedGroup 6 0xa541c98395103e082406e84bd2d3a10f2393c27107220e4cad990028c630f5483e43b580fa09640b9817907260e5c22693fb073a606c4c0888b139e130c4ee80e30b5e0aa43ad8209022706dc0d789d12fe223ca03ec17302f205dc14a844d07260e5c9fd82dd00520e74281828d3036008c00d816f01260bfc3b182ab076a020c03b807d130224a442d89cf01c6130c13d87d913ba16bc31887e504fe044c39387228fb3038c42d82950c4a0e1c2a589dd0b5e18c447787450e861dc4185935b103e08240d981b50dd118c6016839100360e5c1548f610eb6051c10497f1036e27421dac39d052a0bfc2268763055605cc0bc817705ba00a4281828d3036008c00d816f01260e1c1c88397110a5d9442a888b10fa020403d827b0e46152c45187d90c620a0442e83d1076a40dc7d99041049e175428f940690bb0e441c98397208640cc22f904a8fb3130c1c3885d04fe0a7c43b81130e4f4f5c30584750fb21e34392832925e9044e26183870e8a1ba40d987270896044a43bc5af11de1d149ad86e9103e06cc104485d87221f9447783d123ba3f048b990768fcb0e441c9839720f241c422f907e8c630e441c98630889b11343914631a04e0f44814444d873a606c180895f30622204488844d0fc608b414a86ff23ae1fbca0689712c0a25b426181510dda06dc0d7896f2fe223a21cec723060218c44408911073a25c43679831281647643f1439d8e460c0431882952c0a25b4c188397072a47344b7802309fa09ac0b7839100360e4c4b280930892392c74a8e8900be14d41cf839d29b638f23f0c58f2e051f7e1ad98128f8f0964154463185fe13422b6c36f0362539a268c359302512f643e80eb1125113648880e31101109e30b82fa87c31a943ef43a186ba604a1b1c039134d0a5614a83e1074211342688387084e12f44c1885d13d6223c1b192d7126218244f744bd914e0f82213c427052a0f8422688eb0cc60e8447b8393072e5ffc2d196c106c253d224ec3670d15109e2138295089a13444c58981131e22144828918884f55a44f9829507c213444ea888b10b62774494982706ce283a14ac3e1089a00b4011801b084e4eec24e88b9052a051cab4809311865fe4bf6449d87c20e8422684bd093a272a25ec4272776008c00d809307c213440169569097a0a540a38877026622d44f288a2897b113426888b5131d0a5633186d50529109e1d084d1072e109c2b684bd13de55a431889ca897b13441cb843f097a27fcab486318aaa465a2b6c42707c21f1c2b6843f13be27ea213c3e10f8e109cb6c95690c6213442aa8391072660841d988970e464b4c03a96448c6311344d7456d874246ec47e44278742109c2b689ca852b0d8ca779375052a1a322b6c3e1089a12769c48980884f0f841d0844d084e0ecc4c3938913cd109e1cb839322cd0f8622684d107260e541cb8631084e265c8e68a1b07c228442248a2f2ad2278c2aa83b322d10f862138397072a11344cb91cd1436127448581b107c2289431884c509a20e4c9fd93bb12f6238c1b9814f060a088c09995c501ca22aa24ec427074227dc2688393072e1f94b8493fb11c628bc4bd88ab0d8a254c4f1442789a217d41d083910726455cab496470dd6407a1f0c4d10d8e24dcae387ed105623ec26787eb10460f843f082ff093a18bc391836f0fea1e343f492550fe218c422688ad04b2256c15e84c507220e4c1ca839722ae45e48cd918d2172144c2978427048e4a142b687fc92b74b5448c48ad89a21b1c11a82dd089a256c45689192c4226024adc395072e473415e89b9255e0d6cb4647e1aa761c8a24ec393072e4fec22684d10bfa180c4c397ff057a4c8c24e43e189a224dcae387ed105611343f083e112bd1f8626889372b8e1fb441587e107c318141f091188fc30e5c1ca91cd12de134436389372b8e194cbff87f1099e18c42628393072e1f8448885b70ffa17f4b6048fb89a217d449b463189a218c447d85f5126e289247dc631089a13441ca839711f6262c9f39807144a473435e8a1f13aa284c92c85550982194c8fc48fb91f624de268895b115628bc4f189058aaa43b247ec3a1089a0e541cb8983239a27a247dc4d12b8e1fb441586c70c625ffc2688393072e5b0424c85fd27f618bc88c83e13029218e30184490f1f11cc10092b28c6318c4268878f087e27fcab48a050aaa17d48d6478f8c620e842688391072627dc2fa95692c8d18c61d089cb097b10fc4e644a78c0a0c0c31843e186061c8a1d0d493072e0e5422683a1131e47341f0886313b90f861d0802300364eec4ee956901265fba1d0c40509a20e441ca83a12f1a20e43c78291052e0e4c1cb84bd089a265cb16844914224fec1ca84a7037a4fbc19e86ab27b6123c50297e3041a0f844bb8daf21cd129e1ca83911e5620e21d0c3a111f60a6414d88fd120a129a47ec6630e461f1c268868b0d4a1b5447e4907a38e3bf2482c3a10cc623ec14c82930e464dd42c284d108921eb41c98397120a4964504890127f6089c4b883032d892416a9d9281060626aa47eca132a760bfc18190fb12dd23ee1d0840507220e5441c802900360a449ba80da87431f1c2268391072a26241d08839052e1a3a25ec391072a0e5c8c09145080e46621d0c44d0a0e00b41c983970b0a0a6c25384490742261c9fd82c8894f))))) (q (q (q (ReplayFast.packedGroup 6 0x250436a93832072116c43c94bd24de020c49247e5923a1e7c472874306d654ec3ecc24d0f8f0bfc16a479f8e861a4c48a891d12921b34126822706920d9c16c82d502520bfc1c0c3810f161c8495e474392ae24743a188e5069e089c126879f2b5e1e2c39087c705b204a43ec8915068a459449d47d9a57a24723e3c9570e8623943cf8359122a1f1c3ec831d115d1f6648e82272b5e1e2c390834f035e1a5a3e3c91d044e56bc3c58721049a0b5c09492bc8f3f1d0c4728957049a0bfc16a82d706b224540d7812928ee24723a1c24d0e860bfcb3a474392ae1e7c48a8655123a0d2c4a486cd049a0d943a182d9028222bc11693468f3f0934125835f22691e4e2d180d92f251d0e12585850b1e0a7406c892c868b07241a24693849a092c1ae92b08d0b1b24a0c46838d0a1a4c34146e787661eec3e7842b0d3a560a2d8c14f0e2a1dac0be86f3025250121f1c26309ce0ad20bcc5d707a214d428e80390712016c12182df11de1d143a191e70f3e1bd43cb86e70fee54aca5580870746552415a85b107c603940bc817303664ed2391c4772431180605492168a0f48a41d14503afa64c4a264c6130a9112f6361950b06fd12ae29a939c889f08a4113822515310d16126824b0cda0d12226c227044a221a1cbc01b043603b407781a501fe06821cac6cd2a2d0e4e1c98e7707a644221c9c3d1079e3a021c8d3212d4d0e1e11692e511a10c6e24b9382852b0f4c866401b852a0c7c00d980480ff39b41e78e7080f70f441ea90e08047125c18d401b852a18941c8839300f6113439197ff0036125c0118a1f129a228ca0687ef23ae1f8c03a807f070e25d4b9682711c7612f412743878726008c22687232ffe0a5400d8497143e1b3c11a83972eee28344a6962113fe0e541c385a7087a086c10a869d114650343f791d70fc601d43f687d3254a0bfc3008a172cf647347ab8b78870f5ffc14a801b092e008c50f8723114650343f492550fda1f4c4a680e30d9e08d41cb9777141a130c1b7839510660964b96897502b2183c30086ed0ff2285c0d4981080471c8c3668023046a135c3f7881b089e22241c385ca889f008c391823509ae1fbc40d91d7254a0d1c366801b05fe0a542818393072a0e1c2e585c70b4e16bc2558585087a037407d80b7089e244430b92c1053a472c19d963a889f1c8c011823509ae1fbc40d86cd070e172c25591d707260e542d3843d01ba03f403a80fb04360a541cb801b2eee16bc49c87e9254a12fc1b782ff02b21bb4b3d81d311cd0e1e1c3844d0aa6152c03d82950c4a0e441c9826f238a38ec16e84c8870f152c0118723046a4a941a3801b2ffe0bfc13d8029832a0b6a011c0292ffe0a5400d849724b20e5cbbb8a090e461b344a2889f247e206440a80230fa64954509883304b25cb44b8802d8c1e1802014d7ff052a006c24b925910ca0e5cbbb8a090e461b342268625070e0e441c983950a96153c4a2889f04625ebc0148443088a1094202802d04b20aa4040875b00fe01e43c983d30e0e44cc89880fb0892112c04e90cf0ad252da016c2ff04f500a6bff82950036125c44f97af0e4608c44a283972eee282426192590d9a0dbc17f8507005a01d40ca826f01fa5cb437f91d712e249543c481590c1e49acb8587290ff209f41a382d303521934b4282c8804720843c697ff052a006c24b8a1f0e460e541cb91cd13165ed4bf889008037008c00d80930e4601ec46d86cd05fe22c443985af0052110c466844f0eb6207c96a84fd8b96096427ac54b04f500a603d887311621c8c46d86cd089a0a54283802d004613d40148503070e0e4427e801b072e10943e39605087e233c463839b2fde3a348a2854b04e201fc224844b23ee40ec7fb976904fe521a3e3c72300f621cc11888db116216bc3668859089a0a54312838707220e4c1ca88d7088a4a94b4190ed25ba10141a387ef0a9e154c30491d711721f8c9ab834b0f260f4c8f591308edf49d4a06444f81ca0a54b02844d0e4608c403d850709ea140c27e87070f8603f49748075089e233a393c43d08851bbe2d7924b174d132612884bd80fa0c32226c07b05fe230c39182952ffe125c4ea888b04664a941a384bd00ea0e5cbbb89cf089a278c1a788f302824a72226c88b04664a941a386cf09b20e5c37789d13052132422646ef911608cc42d83872a9e2604494860913b912f644582310d9e13643f791d70fc624a2227c497124111368a188f2876b5d1c24d8646873f16bc3e3439d8d46190a089c6d30c8501ee1ce8393072e606c22693fb00f60e7c4c0888b1252273c089822b01c6130c0a8937a873f01ec1c98397089a0b74014839d0a060a34011801b02de024c1c38391072a0ed4138839f1c923a247428e871ca638e4749824300be14d413185d50ae2147c377439f87260e7c74e8e471c9e23bc69b94dc873f14741c9839708be0e7c7258e951c7a017c29a94db0e450ed61c9816f052a113430b839727f60bfc011801b0126248414a86430dae126a040c7e3266220ca03ec76f0e6501ee03d887d010624a203dc07d089a008c00d816f01260ed40418029073a140c14688a30b5e0b74bb284c310aa221403d808102e605e4c0d82ff070e0e441c983970e4e0a0413f82711c761c8c366824f0e625d3c36d84bd0b962e9c1e983d50a9e52742279132897b) (ReplayFast.packedGroup 6 0x4e4a348c01b0d21230e00d925e9173006c92448b58036474a458c01b23a122be00d91d4805f006c017450b8036142a456c5552849170e2aa85c30d3a18ba42dc24d0492216c4b048a5855a1b6a449c24d04920c4c9574767820e175c3b34889845a54ca10cc21704311b9635f86e490ef08c41c2479f8d861e7a437c34f22a1219e3618ff090cb16bc9ad47d980e25d2a1f4c40907d1142611a9238858f14241634793807a1f9a34bc5211ef1164611a977a82c7058c2c846818d9e5b92308c3732b2113fe1a6868081ef08cc07b44d38446134a0a6c24702990cae1118696858f186c16340c98d92032218dc6c32bed0bbe1229478837306e458442058c2258220fcc3af03f222842d7888706560814449886f045a38842c2868e83f322941958877040a07e411887d909fe08e436a97ab142a13040db82ef10ce0c6c50588d3144d0bbe43b87d904620ebc071837511b20bbc0fb80b705362194b3293d885df236409482ef115a289a177c6c9060e0bbc0bf44ff86564ad450e41f989fe26d40fc822b112622f227fc8770f2608120fcc3af0b5e092c457829d0b0a222400d88b104960a742c289a1075e038c452832b10ee142427b850509fe08e492791c903ee07d44d69721259206a445c881f102a1c1c3ba80fb017e3f8445a81f891730ebca1986c5115a26f245ac3af0b5e038c1ba824d04924954376883305ca042c4b094ed11020bd44cd89bd05fe58aa458c877097e13044d8924f135922be1d780e3040a02dc14d80fb0dfe22c445784bf098226c444a89ac91630cac1269098915f0ebc2d79255106649ac07188a506ea0cb437682e510ca2582452c24b049a081495888a5016e0ebc44180e306562634a17897c914b093412582052562220c19583af053a16144c685af2e2225f2451d0a103363ba243ed2551065219e249938290cb0ebc071820506ea093412493732c5e4f62195c877049a092c10292b1075e0dd401082490032228c432897d110e26d407185af112622b419588bd137a08e436a822b0d8a5eac4d684c1036e196cac88961062222ba432c8a3075e0084124801910ce224c45688dd114a289c11585af10ca5a9c17f88ae90cf228c126889310fa219c437822d060e5a9c3c385b110fe0c4416a486790fa1f663ec8866915f024c13d48678462219c1d7487d91261b241d78249114223640718231060e0e143c385b10d0a25cc03a831104f5215e183953a865722b4449887d049a092c10292b1136225f444388bd137a215c453832b12c122b612688ab863e0b52453d58f060a16c43f6432b93620ebc07184bf0b5e0dd412682490f3a22044d492cf137a4814301832b0fd1228e126944c913f09d416a48958daa490243bc24d10ee3f8a433c5af10cd224e1268877863a0b52433c8652d4d216e95788bc90af1b3c36589b48e7f25f40d788ec8dc72034371469f8b5e388215dc22909ad08161d7889305fe08144e18a2b115216bc36682310e7d0816449885b040a08c4116831d10dd081642d86c311260bfc126824b070a0814326869b0caa0cfc4c6886511050816449831d10b61b0c44982ff070a1e0c1d7820505761a7c2d782ff0e7f21941c2469f862225ca15dc3af049a0924450887f0b5e1e7443b8881112a220cb0e88a4840b216c361889305fe0e1410287870f160aec34f886f063e16c4452469f870a21941d780e311b25064177c08313b10aee1d783750d3e16bc45088d901c6053c10442058f0e1dac42d889304ea0bfc1d7824d049608040d4833d040a1a742d7898d10ce0d2c0d981b5062225cc17782a11f7e22147284205849a092c0d4833d040a080c3c1925510b61b0c449827704ea0ebc1ba82a9054e1fe42998857113e183c3018607114e0aec39f832d1cbe4f5c69b88a28e7f257444089908577093471b8fc927ae1cfc15d48a786960c444ae42bb865a043415d48a3806e093a44fc89510ca282a42bc78324aa080c1d782a701420aa4126824b03520cf444f885711060d2c0d9832d1f92221472f489f849a09243ce878324aa080c1d782a906ea1b0c10287f90a66092c0d4833d10ca25cc4c688d90c0a0b9c1a58fc91cbe426c01b808326c521963c4881b0f161c1c1d7824b174e21949ab485b91260ebc126824b110e26d42d7889f114606a419e897d035e06dc47689ad10b60a7492785851111228e449889f136a1afc1d785af110e038c44b8375049a092445189610f3a220418b89a9137a22f4261860302a2486a451c893136a1afc443831d063e22f44de89531335227e443822b063a22f244bc64d0ca61954b194893849a0b52447c78324aa1e2c1ba80e3046220cc175820891171b0cb85930f10e9222696e89b090b71afc1d780b701b21b944d043338662216c1994885806e521a440c24d04920c643b1487d968a26c411788bc90f300fca254877849a0924125833f067a1aacae748738b0a0a72432c58510bb02dc14e485b8502212a195c32b0ff121660b0970090ab206c8eb82490b5a47bc2e5807509e90cbe19782e505ce486a410c23525b90e4611886cd07211fde11896a68fa31f4447c890911da163c3f2c2312df11f4606082250fa216b407296f71bf2270a3e8ca03266a26923cfc34b2e151d0e30787d0875f1424126802b004213dc00c87430f3e23941b5937705b2050445783af0fca)) (q (ReplayFast.packedGroup 6 0x109c17d85390ac1265628d851f1f59264ea0f8d0a931f00f4706898e9323325c1818c44931f00f4bdc498d8ad25dfa4c5c0b1015a231a007c09b001d26262be8402896312c410c43f787ee160a4c3c8f70975261604e888687f3070c1fc80b493070fe425b4981838a07040174485890a4e324bece7d07a244424b4c04d030a0634052896901b60794450497b816210024bcc301060e314a47ec1bf11f925de107932e92eb0de40af821e92e703b42214971a69259f24b7c3fb0cd25d9c21e496d86e6053ca9a49698042029402688cd01b5259e35284de92cb1ae4266956292c308ec0b09688806b01741e98177006a02224afd5bb08b125760f2821e92b73e647d44957815e087a46dc31111b52536b5f8e3e928b146c12844cd899a2512488c4cd1221245626697c892131334beb4903899a3db22ccc4cd0b31062e266818a91ff1334bd848f9899a5aaa47ac4cd2e7d23c62669714814b133405248ed899a5d02470c4cd2e31235626691b691971334ba448c7899a4832461c4cd2add179626685e4917b13349f848b7899a4fe2459c4cd118d22a62669366914313349294541899a1502348c4cd0d21227626688c2913313349074897899a47f2448c4cd23e11ae626686b8843f133410f488f8d7a57d2446c1af0caa2c6a1c0c22706920e0225cc23709720682320cfcd05be3eda002c00b000a031a2f1c6d709221902139c5e304e5222ea229530910f4b3401e9444910714d4397487f8e661b84a6248758baa5272435c40d0dd5217e01b8da690b719ec42748558e92511a3e8c2df11dd1dee16f974c8e7f549420142eb85d62e5232bc0590951191602093628b6f116c27ac65d0d15131e1bb84c70daa198c48843af87520e9c0099224868b1ac4353864485d72dcc5be423fa6122b341a58ace8057183caee402183f200840158367115100ae010823f03f20d941b3802b121228ac32b89f503f20d1c21f92b5144500ae0fc836713850086175834503f20d1c1d7802113da0d9448189b501821b0c98f4021875e16bc0fc83470056008401382490032253427a88f511962724112950f25ea152c2aa878b13e21c1c18f94d10fc513d61d785af03f20d1c9f0858f2e2223b21a2c1f9068e0ebc44688a10b5e1afc2c792690b92226440b834510464dac44142eb847e07e41a3843f05d6227495a888685d713d411887d105d513d627a8a1d03f20d1c2db44f5875e038c35f873f0fe21c1c07e84d900ea0ebc2d781f9068e09244e98365010623fc4d888d52a1e0c7427a473f83f20d1c3c592f5136207e41a3878b25ea0ebc07185af0eb60aa4935877b0d7e12fc1d780e306ea07e41b2835911da225c4be873f1116504419789608fa308acb8488bc8f3b1afc2c794328caf1b340fc8347075e030498f45058c2a1912226c38b07a60eea17ec19b2eae4b32175c233044a23fa174c6cb0b950abe071892c855b0894c0c423f855a141411f81f9068e253447c88ed2e0a23c2156c23f129a21d211fc3af0a0a16bc4ad823f1122220c4ab88a90d7e06bc1d780eb098a07e41a3824d0492113444383830f161e0ca4792552862052415485fd05d60bf443f423f83f20d9c282895b039a08fc4be89c3134a1cfc26286bf0caa08941d780e30b5e0dd415688bd063a215442d87790e521a841749410855b13141d780e30b5e0dd415689610c22053c4de8729063e2152156c4c5075e038c1ba824d04921e7418889a910aa0544394423f83f207342828347075e1f4407185af047e0924a8786cd2e2250bcb85854b0a1e02e405e878b0f061c1c92a87750fc649ac154807500b615ac298827b063e0c4418e865710d6217c4c2896928220ab4157923290d70ebc07185af0d9a07e41a3970b0f064954154878b0e0e1f8c02d926b0f8650bc05e80b92e22089411f84c52e0a4bbcaaa838d10d606bc0d59399288d21ae1d780e303f20d1cb85878324aa0aa43c58375041221ac45b888f116521ae0a781511229195e11283af01c608fc4ca8a0310d6488c518897911c206bc26286570c21256e1ac81f8911f223ca18488b875e0dd412682490f3a22044d489bd0c06495c96b45b7a56a26d2282c94d13fa255c5158903075e16dc2628505142a0d144c68655035e26d44508903044a0ebc2db84c503f20d1c1ba824d04921b0c445878b0f06523c3fc81490bfa223c17e89728a0b22844818225075e038c0fc834706ea13dc28281b10ca626d4361888b0ada1e0c0a487f90bfa223c471897292af0d9c0fc4953820e24824a6c36503f125261ef96e8928b01bcab049418182490a346c1c90cda0d64b0b4341839219b4a0f84590681106e20d84010afa1a3249dc237254207ba49cc0ef005d24de103818086270c4c9c5435d86ba24049b9493181aa033c457492d84664a2a1ddd4a1077524a65a98b67170257c45c149258ca61fe43f4935492430904a00491d8456020c48cd2d918b52456ac488ee922314fcb8b490b8892551a00dc01b18d1241600d97c69203006cb4048fd803658f207fc01b01fd23ee00d979891ef006cbb048f380365d7a0e1c01b0385030e00d80c291d7006c9bf48e980365ce2473c01b2655239600d96bc91c7006ca9048dd8036321a46dc01b2cb1236600d961e91af006cb1f45bb803616ea469c01b2ac9233e00d9402919b006c9a148c78036) (q (ReplayFast.packedGroup 6 0x1f6187807d237d46deba291b6a3a7084410e81a4a3a315acbbf51cd841e4a7a8e5c53b1689471e35c88c30b794716758821ea377284417d51b7ab760f1cab3854305f5463e30a83cc890b0bdc24282f49d674694a7f8eb2a30f4d7428549118d722444311517b80265d6a8b9c41f088945a64af9458a29f04741644cf79db2075c7a94cb9997233da801d00318da0d346614c81881a3b225cecc8119520d245ce514d98e60d2c66f4ff386b25762560cac106962a2a7a5cf4b1fe5452e28a8531293d44d648a9782a267147c8d8513188b2256a891c5af0b5a2d62801cb7b17113d861099002823b04747b0511d8dae5e9a758c4b11d6144662bc8400a223481c9ff457da222454a2bcc5790af934761bc8617122923d62778d1c8b9b173447a51179a6a10346d850c5808a431288ac6a708794446aae91aca2171a6c9a551018da627ba87dc6d30d1543a679a81d71f394386948846086730ce4867d4a90591432630b88ce9f3f45347cf8465234d395601f8e54a18b00f40208ec4a0ff41fc685509b8cf25dc468550998cf648b22f6c6b10d5a17b42dd507faee21602001c515000541f61a78c62a0f3092c0929459050e00ba74fce9f229541c6111813309fd412e6758ca7069e2e6a821cb9919d20d3c65250418a025d4a81bc1071f4540ce04e9080a05359ac01d8ed2a02b40247fb84091da9400e10681ee92171b244854397841e0e5a2b6c2270ad93f0635e8fc09f7f08b47df40c383f2030a7abc22d2e5509ce2f582729307146cbbc44a78d92129a456c6c51159237631088dc8ccf199c7ab496f8b7225ba0e3c1c713053fd6010802e8a8309642a04ff189864eca7f1c22523e53f8611193a29f9b00e49094fa3871a3e8a2b6c4c10ad93f0618296249f7f16bcbd94fb3848a5d3a082c373020920862d688208e170e343854fad869a4eb2467d615119d191629886449f33329c2fa8ca89f2f516414496029f1b0be4b0a88b49efb0bd417d824d1421239eb0a88e69ef33394596830719393db68ab8b07a2f20f4475d4b01860e0c0c5834a019602280262ecb47060231727b3c40721cd3d86090821e9eaf0b1419f4f379bfe10346a04f2b8816439a790c13b03413c46161833c9e1b1b0c9a34f05a7020782779ced30816401a35ad655003a1ad2774cd0b258e4a8a76dc34918f1261620589849da308bc58b4ea39d46386c2038e229d4710342048ea29d8702bc146495ba54e256cbfd4ec1915e11dc0394eb1916e240a755c6c12c1e1362753c2ab28213a761e790f28997132c35c4e95844e0e12744c13d028a00ba1bfc6c906fd3a060a1813b005d222e01e888a8a8305542a04e7d92222d1273cc38d1f2d39de0fc81f503ee01244754e73838612da738c213016a22d2736c2d91cd311642304889829e222272fc891028d397615e96ee91eb23d4ba1850a9cab010c7614e0d9c1a2392728cec108be3aaa727d5bb093d392e458802f11220682255c38b095538fe782840b220138f68648ef3081a42f271cc5390c4538de11f8ad89c6711dc22e4e2980e623aa624cc4916562bdc1818b148bd317a416a416d8c2a05b2624d4ad06020c1c6244979a92e25e4b368b1692f325e4a484e2794224c8a70ec0511c2538661f985829c1b01340d14df99cce429c1e890a08a3b147429096b1204936be1818bb29b4f3874b498f209a6f188446d4c878cce19ac47d4c69af8a4852629c6b3043a1232622d0d71ce60f448714c3fa12a52648c749cb939655e261dc5450c86185c1354c398cda565a5c1c61304d52e06476929096e73cdc3168f3a968b13341e6482d8c0a20b258dd5cd08a92c2618a8642946728cc70c83d52d3d2c0e27d929095fb3acc8a783d523492b3630b8315022528ce7898f1b07a6385a518cff708ca407a4adc95b08ca4a9a265c4cb0c3a142a517c4651e75278e4f18cc294570f54bf341fd83fa1b9a500cc39140232ea514c483043d289e1178a3c93bf277c7594a25a4fe3872511c49b0da65d1a510c8ed143f22dc948497992f20c146194a1da1a6119487b4a1b8c5a467a50cc4652295285e50b8f831c660f447c64a17942e0f541e78e28942f389c1e98f7c942b3e2c7c083d11c61284e7bb90f708c643a2508c61f0c36142a507c60515f915f62be86b8941b442cac64a0baf7e453a504c46522a928167e98fdb079e3f52501d0151fea0f3c7ff463f9c7e40541ea8ff48c7718ec31f86b894030c1458e49ff9cd242f41e890be890b01bc24249fda18a448c316912693f72efc1808aee93ef18b488649f59b8e34641ea8dbe93e708e425149f1a2f6560474883cf1d3518c680189f10c6239524f8c3cf07a239724f7c8e90c8527460c38191043d0e4e1c989d121fd27b679b96391e2d27ae31685112bbd27a634586ab0a9222e24f3c9d50d56044a4f2c6170c85278e61f8305164527264e48f0c93bf05dc7d049dd9cb205dc7b349d984b2055410f88b511a92756369868893a7085410781f2873b1aac1ce49d1a22a0f5473c489d91d222724e7c2c505a92736ad288d2939706240cc821e939318b478849c397aa2b841838bf2937b3b5c3168eda936b23ac10f49b1823200ba4c4c8f7131126be1bb82c3014a00ba4d6ca7b154e0c0c54849ab915e123a4d4c8f709692696a38824e934330ec5819724933732b41808c54932f) (ReplayFast.packedGroup 6 0x23ac0fa49f793ee442281cc6d5207148a64bd92292f3538a68e191c91c5207d2471ce7111c51a4612c81550d213f7e7ef86eb21b131ee3528c7aa6bb08ccaf9535b886224229a3c9712fed4d160af90cb9422238a861d0bd2196117c861534381822d4a997cf231e7a3b54bba8e1ea65729e40608acaa64709c4add4a8f80e610748c84a53ad2a294c547834914bd4646988807299e32d2c56a834f163d2e86678834f174144167ce91a308c64642868d0d1220932be5f29369195d4b9e0f581e711413fe626d86d88d2f4b9c34b8ffd0a223fe25b6cb6116da2e84af88b9ea38b11ec23c91c4a40318140a79200a64302bc05553098bae4b76a3282508d0b038c342488581360e2c0838884a5b3013418e8146a5af0d245e451f78d8a47da942d285005d4afe34d92dc914f08bc45352b18d8a1722953c23927914a2e1669770a48f08e4761c1f5250e3b0a8f5d4692c0d389601c80431c49453606780d5005d448e12c815523d541f690c92091be93b6e23b845883df085410781ee85d70bac76d907d064a0d3417550339932338c1a78b909d8316b42d78c6722460d3c6054eb1870a16c43c34ab9a1e21b043658cfa927303b449c4915922a5b4c35c4a298d4e4efa4f6c11d11fd23f60eb8f5090d348b40174793816a22ba271c51f28ca46fa25ec34b097912065908b4d069e2b5a19fc2d912e2118219ec0ed016901ce039827704ea0a6414d831f067a07dc09e8145067d114e2d18444867f0a6c14c91c903ee073414997f7067e08e49279383281e07d494d95070d4a06ec47e8501208212341e18403080a3a7c4f6863f284e4b9c8df87390df6512c81980ca867f0a6c14c91c903f211142218df10b4616842ce86d9067e17341e08453086a240a19ec31d06220c7c039827704ea0a4c14c829b05fe4a2c2c282d909020cf409497f70236138c2a4c6d51571138ebfb844722422de45bd92bf0aaa467a240c4450b461b64bfb848122422adc3c9914c890308f4bfb811b2cc2590c6f884e30d6212045c044e3922a5b4c5c08eb114510cfe0fb81f902362ae4a839297037e13ec27990410bce07d44c393030422491c958407385320a6c19f81f7032e470c8e4827704da09d40fc8293063e051416684a3093e08e492781f5037623ac03983c31d825c6c2208405254a509c97391bf0e721e5c937884d225a54f415c433f84ee09d414982990536161418f8311063a152417f928b05b204a496b92a5284e093c97387390f2e0cfc937912d25b20f54192909d09c6451219fd2a710d24b4c19f955b0d8619341c2878510461b0c426867d069e17d45c952d7893e111c55b92d6a5cf1a5c28f851522b54b66955912d16f215545bd4869a54e21a4aaf884d22ae17d45bd4869909a21a417580c114a54b5e23b92bf07262de4b228b7aa57f4a9c95f92d3962a2df464d962718614afeaad86c3070a1e1c3c287cb104611a443385f518ed4a9e64e8bf519c6312c7df8b2c8a930c7418f827704da0a640fc859f0b46114436a868b0d561ab445c92a70a91114618e8450867b0cfc19e86a30416137a958c8ed252d4aae73f910707aa44a215cd09d20e6451415c9140a54f127c1e084409db73b6c64e52a5a03e5cf47fb512da35a454c22f9196909b2134896529f9fce1bac8835187a30e5a9a8a6ce97229a325a265c16109161a942654793a116468ca9d90b10f260c9c2fa8c6c957340e42db47939e6a422c80991a32a7642c43c983270e6e1dfc1a94ab7a69259f419f833d0bce56fa545d7b71ef529fe5458a7f15721d0c55b4727882e1c9a265c6ab0d62132a945c2cd24bf25c44ad51fb86ea4eba8f9c0c101f1461e97385c6a2fb47ec4774c7b8d561ac435984ca92f715dc4bd497192e251623cacca318f62e5a2c9c7950b2544f692f893a9d7f3afc8be913d07a6456a4d3c03900b6269a4c8c99119b92da65b483031725114e9f684530a1522a645491f3230d4a06940928aa53b5164336967ca53322e434440ab899a087c055802ea51b3104647830319954a2e1b29274a50b22c403952818282497a93fca11262549d60a0893aa4bf035406788b12531255e0558956a30f22a48c352598c2a56e292bc3051851494e1e68b45003a072a556c9f114661034bf54295878e0f2427c94f080ff127cadd8c4880f70a5403d807e9557020c0bf4a7d951229f455587431559242623c8908a31f184c8c7524b810608cc93a958ca49310643005243ab8643d2920cc9d165a0c046254c5d98ba32f2916c1692459346668c8d2b0cf634a2407d463101d17a62f491f0a47356ec24d52378ad63602919c40d1d1938be71784651d6928be5178ec6a4632b0454c522d81de59ca50eca1d1eed2d9e5538307147d2b2e5658b67159e0c145c44295a1aa0a5473547958f2a0e8a738c21b1ce148a6056821ea44b434c90bcefd081a43d28e0d1c1220d3d9e87a8f6721a5484e1128a48a41f434c3758fd8a41b3d5419f82c3068600bc109821500e5481e06a80cf11cd481605280da9b03146c6c091bea40723b422a51278556582a88dd127220a117c88d51fd85125a128f9c2890a1547c616a94bf05b525f64be9104a3d704f434851d5a6624b52801c013079938de5af8bcd06922f7a589d453237d224685e86eb1fa103c60788890847f08fc71b8b2306922c4a5bdcb7b2005)))) (q (q (ReplayFast.packedGroup 6 0x166c54788e9133e111424b952115a554c6a988b75173a0d1c94c553196ea2e741a381f92dda1b4c2cf859b151e27baa90cb5716ea2e745bf83470b8a279e94c89e68b8b08b45ba8b9d068e07e42c2859f0b365b6c88085af0a9617141808c2d2cd223ea8c8c5af16ad2756616874325262a4c4b58c8e8e872dd45ce834703f21d0c3ca953113aa5b6c2c2859f0b3623a48c8854b25b62a4a8c8c31f02251d0e5ba8b9d068e1d0c94c8c6516ea2e741a3903919422b342f195208e872dd45ce834703f2167c2cd88e90e864644089474396ea2e743698743193e124418f85048e870d1c5ba8b9d18ca40e465081f9063e157494c82d512020b043a1553196ea2e7432e865f068e07e4347931100e6549647d839caa43327c3a1c7431859545e05b827d05392dd6a8b8b7516fd545e1a7977caa2b083c10d81a0aa1b146caa252058322061c90246b7881a1ada271c03d09c613a49804429a9f65314a809441085252aa44bc53b023650ec23b845709e6199461b8435112d542e20f939088e701240ca966081331f5c104809908e521fe28a94a307a621faa7fc51507a6017494553aba75620caa7ac3d329891f662a380710fb20f32a78d1232c0d518618a978893974b34bbf873309ca518237cc09b23b61be4406944701960d34bbc40b18162272aa77c74f0efe0d52979d2f30fed53a690391c905f5539e978926aa9b707e44988f60a943528491d529983f21b4c2ae855f253152b61b594ad0d1d53460178265059152fe2d7951e8b2316441c254b981b21112a56c5a30a921112a50c5a326210efe1df805d00be3922589c51b1625400e1d383a909de400a73eca9317ae329c652891d162d11f623e8e7c8a93152491d549f8d0e527ca5045498a920dac14d81f6a92f105496445818cf210fc2c05383927227422a4d49706d607e49c184dd02825f7c0a28549295a4724884923b0b36167ca5f94b900e20f84247849ea97f4e0c0338f0f093d52e62d1836b270613740fc94a9221152b614d923aa953127c91684409c5307e4714549786d60f84a5481f90daa1a3c34586430b36525aa54c36b26ee1a3c9648072a9430e74343549f8cbe525e32e88faa92346dc9fd5473807a51cc9105479927251e4473548fa5225fdaa43c14511b647c2a3cc6b12fa610f2a3bc14500a521d61c78874a8e3125c22252df83624b7a0b6c8cb02d951a631a87f693b3321c4ec52ed8fde081c976491d81c616bc48e54658456020c36483072e6a5062a31c0e523de1b9c37f545399b65136a9d8c98a88b0f5489651c78af2471a89fc56b05091bf601f86fc9cab431472a4f15a27e4c3a768d52310c9328e7688ca3045a2cca768c2351da139de1b28e769a773c54a748d3aa5bb147c96e4d699b8e34d46b496b31b0926ae30a89aaa84b0b7ca7648f3af225e2c2918db511e65d8aa11d43727592276291889d1b690d4629d8350a81b023c9384d1b8126566468d528b806e508a4d9c9b329f1257e4af8970a2df0b449454b27964e592c8b7540987821232093c215024d501e1b9836f186150160418888a64345ec1e5512fa4de28ac896510da7e211fc99041db844a03040ed4e839d0644341ea912ea1d34ca4b73936497571a945d5453fa1d2448221dc53f0875421e80d83d3200111ee23d8a1e9ccf487c8c64c43813a026c8434b278a5e14d482b4af798862c9c0ac8af69c2b38540cd8e66919b23340d04f2185160a72751c15b1e4139a673482d68d131b543444e179d46385a259d6111929086621880b109660862a01c3c9078e004cb8743ed813a0fb2922c9a911ee49142cc46338aaa18caa00c45905ad4fe620f93388a3b339464e83031895069e28e81a6a7e30924038802ea7df4c3c97b8cf8a7db32649f5d2b519b54f9e05883fea7b709640aa9103254223529e4c3df0ea54c6e2d6931a896712cc20053bfab764eeeb968498a76707e445c90fa971f2e3c95a8b7ca75f10749884f0f98f6123a71fce3f1e1d1cfe79e91ab081a454a257c67b13e1048e09180b1095e1cfa4e3c4fb09e615844e353ada43209ea9d3d0f31cde0f4c86f53a3a73a408428b9022a73b1454288850f204918d62aa8634a26746fcb5a9132a427087c08e80ae963b16fcae04a278b22289a54cc591163a08ac54c41278436049c49c4e918446484a58ec591144e2c72507c603141d3a1e2eb83ba9c2f3a44743840b1c2d094e39d8252a36717d48d953938b621e1a513c233144d244647689109633556c5674afb95f62c629c5d38b0f614e36a5b8bd6a7171cec1274ced897e130c2628ceca6ff086caff537d8a8209aa33ec6bd0cf94deea2c82672c054db636286bf175947fe8ff979a81e358dc0788146a5730144b675259813602748414c35a52e0b4a4cdc0bb00ee248219ccc35133502be0578338a1930c548644f57860e3d5a068c0d127d52ae62678ab8a3fb1b5c92c466b8cd647f24d8c24d1361003e9b6800e86671a64199432f86e20cba7f8c23713e516c618285b0924b089495c44c1898224921ddc38b07750bf628d82fc96131b142e1401b8496006a4ecc617161126be12689ae8d2709244ec441b8152106a1aec69306b928461b98ff091130c0444448e39422238a9bac0d92c0d30d61838c3493f727ec5f147938426086c3c953679d923d04798c4631e61269601e89a4a213) (q (ReplayFast.packedGroup 6 0x84410e96fb04ee0d1c2a5911723a20a3ca1251d18a42488439a880d0e721bec3988749071221e493c91d12ae2511c4c185af0d7e499c2e58465103e1c844cf92baa4f349e40aa51178a42055488b840d1a52358402d839b1b25499e29092210e6a203439c86fb0e621d241c4815510f2499c93ccd291ac2016c09796d0a4cf4744ab89447130616bc32a86bf0b96499c93c54259b8e353c2328d909c1f383c2328d609ad3371c88b8d68a81302dc4348d2c9d2b1b3474a535d8c5a53ea0ebc1d71f4d4d161b986052a594bc61c680a32749203e205921e89c314442e0862b101e1382895c477093d075e89581d71e7d004605c8077002148360eb91eca2eb45d478451ed9e7e19ec7a051759e7619ec79c4a199432468a8a9c7490ebe175c8f648838716220a88ed2f109ad3c462d782a8862b0c542134e9186ce0a72004d4ed0012098a412c31f0c8d092e04d8519071215ac0ea81cf0066213c12588251f9a1afc3c880f30e9255c42d785cb103e082408180592da1395647490a322e90ffe056893907fd23a68c4840b080e454c9fc8f3c87f305dc09b4027804e0fe2440c881223915ee0fc88e88a6f15ec29b489391264d1230dc61b2cdd25a64348968913321a444c46618daa1982263c5a3098d2a6602594288c3b1874a044a27873239520e0c1c11e2108a654c84cf144d04861148e90815f0484057495d83d221a44ae4c53846a4d72484c1f924190cbe196832e8b2724245c0424b8a32164a055c24b015522a60fc88a887f300741fc45cd98a61732260c6c1098144260fc9108a613147c984517da2fa54aaa09c1c90cda5a1277acecd0dd63bd298ac40b26294f0e18891b727851986330868693cf0c7c1b389e6a23b185c46d4b838dae192488e8b8281ef02dc07b540b86be0d02117c22f26a950161b986bd0c0a1a829e2c6c50d7e33924cfc223044a089c51e45bda18e3bf40eb8f76898f52b46478cc915421b342c284c72e161e2440d943317cd131e149836703f2167c4cf866728264d24480821512f611042dd843d098e11122b9c5730b79150e24584890a860f2a66eccdd0d8e1b2464b4cdd99ba1b3c64d538d86020e1a674d38d0d9a1b0c674538d994a1afc6545383a32253e2981cca519ce0c0c628529385b64a2674093cea17b0f5428990bca4870a6416d5191a94a1ec244dc3d31135440620283a8a17b55fc0038fcca0a70e2cb68489b80ba00dc94591bf108e5dd443f822b0e621b14a5d975087cb515cbcd90390889021e298805b006e095439891dd04c61ccc37087390dea14541ea83e5010e1564aa286c51135022e248808a9e8b0174a4694409d63102c7c84defa13e456cabb8f8298ab3154a028b3c9b771054a2e4da5915e3c3a6cbd1551d720f448bb4c71a0f6396c1e89072985b17b421e489f82ce0bd2434cd7510d2365c0cb8df090d30a5c61680b72902354c0aa82590d5208440268c7109be0364067889f10d211026cbc297016e52046a982d490d307e416a813d063e21a424f4c71809a31c406dd4d701b531c614b80b72902354c6e3804d080a1bacb30814705aa533413b944524dd04060aa9661028e0b446d2810118e242e43bd8dee98e301140aa845f284a365a616d4810d5e1aa414d82970d0e524c6e380b71aea537439c87970a4201146a983770746111406c8dbb14a62ddc16a868126660c7411f4b9d9c1619ec70344f7a486431a032c195009253340a38365032a0124049806100c653340a3957928524e441d684f709e6515403284a309361144616839d135622f45ce845a80cb0eb42798195299a01240a3809300c60184032957909ee08e445e8275290e47c430b8e4e985b54242289486973b4c0c7a2473d8e7a53f25bac36706ca2e2a555c26724fd2a060ca94cd1502128cb03806300c208e44ae4a898a1e201a09cc237028204e419181a113ef08dc010835f27e6414c06a88b0827351c40de8377004227dc09c8237037a0d7c9e249f7892e110a09cc139027e4e0a4eac9f72179070e0e1845a91d326049444795859e0bda3a1d1010b4917168c885c50f2a0d2458b831d2db617148c8879506922c5c3a1929316ea2e741a38bd711d22a4c07185af044a323c5558918933f0d1c0fc8b75173a46443ca83490b8a2c5cb6d8a8f0e864a4c36289d5133e1b5422249d59526166c2cf858524fe09649c6499f868e2dd45ce8a8f0bd21a2a474cdcf13aa47c23cac5c516ea2e741a381f9161a30b494986d306425bb42cf859b0f2a152c4f74795adb617145868a89068e2dd45ce8c2d25260c8463286cd03f216142cf859b0b8e23a440f899f0fe2125ca058794985b31c463285c5161a5b6c5ba8b9d068e534c7588c2ca9a75b6c5448c65060651a2758c31d0c4a2a244ea8bc70aaa038cb9b8aaba9a61d524eac15f03f25e2c865852326e609c483145c58b8a0bfc4ea919104460c7c9499521062230b41a38eb093ab171418889d52db517160b785c5155639f673e8c8eaa431b14b6d4aab868e0b6c09485c5252646441a486c9060e31c45558a888b8b46443a183492a4217145e3552196ea2e741a389e6a32329645ba8b9d068e4644347542d8d9a0dbc1818605285a1fda8c8cb7f2db65484949919104622dd45ce834703f216142cf859b2d8a0c0c1838c2d268a2b4aa90cb75173a0d1c0fc95310b3e) (ReplayFast.packedGroup 6 0x3ea46b08d510a62175c73c83cf1aad0bf60048a8f00a200c400a82b302aa090c1bb82fd1abe35646a68fa91ac226542988255071e1754398872f293a158c1468d4e85fb0024028922f0012012c19c8031151e105417e83ef051e0c9a1f7c00900a2013c00b801506ee0de416c90cf05390ce618e8df1063e127c23680090bfe1104212833908ee379a19cc37706f2005c00483a709e60b2400a84f1051a1434988805100960acc0aa82430672357c6878d551f52353c6a88d610a62016c1e9856b1d0d0ce6004837706f2005c1d384f305920ce400a84f1051a012c0188d2305660fe41f78dfa87f305546c88ddb1afe221485c43ef9b32002498881550486041c2eb83ef1bb2363c1c5809b1e890fbe0aa853100b600241d3850d048636246ea856b08990ce6004804f1a810c9e1598155048637ec7018de71bba362428a85d5021215c497842fd8012382469042b384ee35d4193851b05fa002415992cd0e721c3c37d833928ba10141e783ef1ab6146c17e81551a46377402d812f1f450fbe01e80cb28e6002c6d18d5707f2347a1e7c41500110ace1598d408673515400443279bfe002420e945c85fb50d400442b3a3ca002210ec33915f62cf2080c99f2d0e2c62039c08f012200ba008c521007e46fc39c840d0e6a203437d87310e9245c468688788013087400480111a5a21a46a24011843a01cc00485df1af2371c05b803f0022537439887390e6a1d2437d880d02025f44703828f1b1a45c4686944a8023371c004821d08ca382a004c00904ea0acc0088dc71a1e119469542b380120b440394009801236aa080c29900e500260398299001204042da8dc71be20654a5a81010b6a371c01f8073052e0c9c6f88195051e0acc0b782550dd61cc439c87370aaa1d2437d87711c1e533c0aa94d91b060bf404d913f28963c5418743279e6e371a159c03f02aa14c428982b30aae18b46bf82550e6a20346c4921d1bfd0ace40488050e762034a6e8d7d243a3592080c0730532371c10e8009007e055412c827b0a620c9c0808d7f0c5a0acc27394b28203371c10e8009007e055412c827b04aa1cc43af8dc700e60d9408094cf05ad04061678049020100260aa85311b8e354c6ba8d2d008a095443487311a9634cc8ee82df00110c9e05b8f368567144c9cb40119b8e01cc10e81550022354c69688691a8a352c69983d513d60b4469a40119b8e08742ef8073056601d42da815507aa016c01c838904860a3c14c83271afa359420686b7013654f41b186fd0f32004409582d11a990c9e1ea80b71e6e1baa159c0b702aa016c01c83891af20acc07a828f053248846c697d11c0e1cc439c873501361d24b6886fb101a032c0978d14856702dc14782991b1a5f448b84073843a055412c82b300ea09ec03983ee85670fbc14982b300e636aa159c21d05fe177c6e383cf1b7e349c6bc8045237e1cc43af82b3287e0874a2d82ff1b8e1acc427945b1bd62174a5842b39b1a0bfc0aa8d9b05660b7c19384e905690f3e17f85b5079e216c42ec1951be1216e17f82da879f0bfc10e943f10b60bfc2da8dc702aa0ddc1bc82d318924f3c4d083cf00ce15546db8d951b0e0b7c1938c2e90b70bfc2da821d0d66516ca1f884f85b6012468d45b5843a36ca273c3cf1be253546b743ef843a371c0aa83ef1aa635d4696804510d235146998d491a960a7429885d704fa39e4a6343ef843a371c1bb80b710ba342c69d83ef09ce381c6be94a71a51139e6e380b71a7600fc2738dc7016e34eca6e86eb0e721cd44fa86fb101a16d46f083d51a3d16d60aa809d0ad2538cbc09227173a021c68c44e79af235c46b58d7f1a220f542b4885a87df21746ff82751b8e02dc1bb8d0b1a7608741f794431af2382c6df867b26010fbe16d8dc7007e0ddc6858df102aa14c4024819509ce0fbc6b58dc11b7217cc73c44e786ee08746e380b71a1634ecb6583ef0cf635fc6f29473039a5b3a1f7cdc7016e0ddc6858d3b007e0fbc375884f0ad235c21f7cdc7016e0ddc6858d3b079e0ddc049957900ce0a346b785632601087613b821d05aa516c9058dc6843b371c6ba8521008a087413b8279237e1cd440687390df61cc43a483ef059e04a41a394090a960a3c67e8d41081a16d42738d1310f252bc686c2251a29139e6e38521008a46fc39c886b081a1cd440686fb0e621d7c8ee87490b0a139c6c28d6901ea34522dac40d0a4201148df87390df6360c6b18879044a52ba273c15500b60de416f93d704be139427385b52efe0adc0058005134a020ca878af499fb371c2908045237e1cdc3b887310ebe0b3c094854b02aa05bc8e9836506ce33f46868d331a6a1decaa283d129b234f469c86251b9e50ea67ec521008a46fc39a880d0e6e1dc439c86fb0e6247743a48155081a36c467e80f51ac634546c28d9129b20b7c2fa93d709ca165a68ac40d243a55c4a2388792ef21afc95d93fd247d33f60aa836d06f2344c67e8d171a2a003c6954db182aa5b0c8b88d129ac7148402291bf0e72103437d87310e92360c17e94472c1621e21f7cdc7281208746ba8d630a4201148df87310f361d7c8ee82cf053205546ce8d291b620f4416f8df11bb24f5cba684e509ce37b415b811b08ee115c0058c37094a109421783ef1bc5358e37582991e6d08766b182991b8e34b4a0482792992))) (q (ReplayFast.packedGroup 6 0x141624886d70a092c662328d5c95f719b4986425384a61e82566d2112eb92a0601f851929ed287e26284c300ba0f441dc43e7880e0f9a058c0ad01612336a7c97590f610f8e16f83e287c3020c273933702f5044e1f0811280db01b413288c68e1f3f4c2068fdc8cdf39ac3758e34889b11349fc9706889b08dcb8480470926136c22684b90282256a25cc747110a10e4220444d828257e414b9772878f27b41e3870f037a19ba09fcebb203e53fc8bc40ed8462447a023ca1f011e287cb84823708822a040768021027e068425c815b008e033c017413f804204fc0c2844c81db08dc010821b00c203b44664a8184ea287a510c0210122023c2264a1f82820c740d149f5927211024f6c4cd079127ae10384e693a31c0438e81da936f23ec93d435dabfa0d7472e49b58d7e4c624cfc51b25fe46fa4cac2751c21262e2d1866084ab095489949658b465bb2198c1af0661255e9368e3092a7188c32c48fd9dae23f47f440038006453a49ec0031cbd24560018a809223000c4c548978006225a481c003240923fe00192e68163000c05848f98006255a23ec00308f923c600191c6913b000c44e48ed80064432470c003248911ee001847a91ab000c48848c78006484a078c00301e1230e0019228916f000c8e248b380064d6a265c0030995229600189ec8b27000c2c948a180062452442c003240521e600192528157000c0554869800644d242ec0031701216e00191ca909f000c88c411d8006047241bc003143d15e600185789013000c725480580062d123fdc00313a118ee001863a8f33000c4b244cd800613323b6c0031205166600185988317000c0c54769800623fa3a3c00311f11cf600188f0814b000c052470f8006238235cc00311a91ade00188c68d67000c46145e580061792357c003116d1aa600188b28d0f000c450465980061ae210fc003043d189e0018a208c232bdc6648c8f18824e3459245ef8006079474481e90999177e955929e8ba74554375901c8b6b01741b145b38006569447645578006255c14644e784564cfa257cebf095e0e4a268c6632e5112ae112822715251136001823713690fe611d8746879f3fcca278e8087230c7c2684379976a579c5fc4295885e0a521bbc0e501c62d6496b8c6686db1afc9754339a66203ea193c3d118bd0bf60fc86d3159a4a6468e88fa8567023c0cf42818caa1b0c14082ff1e190a06a1584ff106e04a449e427f84564b949ea421786c24dba108d7c11fad0556298873c809f409c9399034801f023c0488980801318b47d440038012356c0018e0305ae118ca6140098566000c00481550d5e0ddc354836d06f221a4a9392c91c3a50fc28684f3080a1a1ca60804f1aea36ac6fd8d411a12380c6cc8dff0c5a138c00782df0ce6272c6178c3d27d22dba027c8690422085c1b281f4801b02742b493a48007380c00182b31bf5000e13a8d23067235d417e804f006e0f3c006800302aa14c48df87310e6e1ccc40986e10aae09fc00486af042e477c1d484f3082a12ec6ad929b1bcd09fe004815504860e3c2ea96b90e5e161c7098dfe82eb549c279943a80070f4c6f8803702aa016c29882fd29461cc439c873323ba1e6c37a86e12a06118c2ab8175010a05bc140827f0266000a140c0091a7234f423b83a9093610fca01427fa20200220bac5af05fe020c18e827f0fee08c4b62878b0e0e05d49ab427f863e2c820bac00902ea11142218415084a53e46ee4175951e04a417f86af06ee1aa4108821706f207c4343823f064e10fc18f8b2107223152006c339079e0f4c6ba815500b60bf402785550c560034a5194210e624774a8182ff063a002458f96eb10ee2d0c3c587c326522cec21f83a8801b18ac19c83cf0aaa35d401b815505fa013c17f8083237e1cc48ee94fd029e003454d80c5a71e2342006c155006e46fc39891dd2a0653f43af873b0c56016c298817507f2175c083957705020e3400680c5053e0a8413f40c5a37e1ce437d94c7001204cc1d4840501890a060aa82430e5e1b6ca7085b3050219640da80e719fe18421fcc17502aa00dc8df873123ba53f4a8186270c56016c29886f30eda1da43b587590f060e144db83f90be20554121872f0b660a9c073812d0db50fe60aa824306ee0a841fc872f050231aa1fcc36d0ba617543fd8d0728b634021e7cd75006e055402d853105fa0bfc1218377237e211cb4d95450e621ccc315822b23ba1b84a7e95030ab22a3c1e783f90de61db43b487590f0649ac4fc827d18c6267474882810bde32721fcc12902aa4774a8185af01c653f43af805b04860aac2eb81072aee0b64147836504fe4f8c698899d16fa0fbe05c86da84ff00240aa824304fe0a0419792f10956340c8518d04879f053c115815504860ddc1c3817d18c6267438892550ed249acab6827f11490ce69fc8008864f0ea400442fd85661454a44404f80120144025804f00620acc0aa824306722a3c17e945b079e0c9c6978d111a9a35f46b88d7f1af24e8c6b98d67071a02742b485d727490c9e1e7945b0012012c027803102aa0c9c1fc83ef1a56352c6f290b900b60e3404e895287f30024025804f056605546a48e071a5236746f1939d00b640da1f7c2b307f20fbc6fd43f9a8b6175c6cc43ef82aa14c400480311cf25212193c00900a200c415981551abe) (q (ReplayFast.packedGroup 6 0x4a949c58c710ba652647968011228134ce1b393b28a6f0b5414e90cf0a6e0b142dd461b9a4e34cc138855d0abe0bfcadd876308b2265caca821b0c7a185c00c80150882261c21e86ad0c3616ea699c61705fe34ae69586429a630a3c9234d2f962e2a4c64f8c8f0456038c0a883e09a5b163ca5b4d2b8dae1112694c55f0c8d349e17f8051002e11142828205291d34961f984449a47318c58583011855340e0d78fe293cb1b5c4f24babacd22402193c521064d0be635582cf05f1261e218898681ff4dc416780ff1755289e4888e8080c70614031499584ea09e4b4e47918f22010401e8ec88f23340c76a45e3932a287c2f18a270f223844a1a839d272210541d684f3092a348a681c03b1e9d178e7088a270f2226549c88415075a50d41ce969d09e6340c2f18d2396364d9c01e922e8bc7178c2214d0399fe566a50fd66b008240a2473c0210886340c2224791a18a3b3c01d8f488b67185c47344a1894243ba22dc5b308b5144eaf186ae86c70d9416c403980b600e428983890486027420486fd1f9a54f41b1822301e61e448ee86db29fa054c09581ab143d22be1c6800c90c31b0cbb69150805f22bc01789390786218421e44ff8d7e163c27f4d218a6239e24e5c51b139533fe0338cfe9a3f110c22283f50879340e49c8d029a1f343c153400d8066143c0064d1d8c5a572268dc53b2b293466106821b239224f268bc4a321dd2e16629844f1709345630492ce83cf079c0f5821e9a271244a0d4d11808a3892021c04300825612643c5b3252d1cf62cc873c855b30046138a7516c60ab45e84c398d921b0c67d4c2981824f8459e81af18dd2d265f18a6517c22f945eb8b5317861b1406096508e1b2d246708083158504de01d870d026e02e449043ef807604bc1f74b3f91d246aa58ec6b904f50ebe02d8fa2813f4c441d7809f0bfe46621d7c4772005027e9c885ff074e13bc1d48013079a11dc80793390bfe51741d78425074e13bc1d48013079a11dc04f92c91c22428c9b3918129f21ec439d91910fe63e6a04fd011233a3ccc75694a321461cc4a9f918280af015c04f8920960b090c9d24af3a1464022507caf31871145e28f8517203926166438598890f0dcc1b78371185105a6245848702d24a3a2e8ca0f160a183c59f41d583aa542c77e41d584de50d4b63807521ee3f649c88405082a43d47bb803b0fe61ce437d81d528d6439a0eacf770fe61cd440687310f36147c01d81d521e636a481790e70a6215a44c28e7929f2487c98085d123de170458e86fe9a1f1d743fc4aab804213bc27c8aaa99433c149874c8db06a0e0a579caf3060e495a61ccc8d18d92e6e1a592b497332cc40168b2e971b0544aeb4b7f84ca227a4fdc9fb2936517a5b5c1510456020ca314b57836206bc6508c65057a30e252cca5916fe343c0404a5996fe0bfc040830316d62e345cc8a5901022d5c2aa823101c61d547688259068e26e42e24b97990e49ea040c08115a7133c222418182a208b4180860f13f21e1c38a87d330560602040cb9717362e6452c8b8d301e2b4c0418b7f045a1b34b998b6b06322d5c2d787e30102475c12c87890ec64bd415e85c49a1f2e6452c9469171934364d18f549a131fec49e4d07a2f64f3a682c569071a46fc4cf95ab0e61340e20a843c91972ffc5ab950f17ad18ee465863b26fa09ea680c359058a0b6267fc061087933f6376878299db005400e89110125261e32c88f7109d12fe4b484bf1b951db601b96b68963164c42e876d130e11e4258406d80d201b2663c04d04ca05ac90a80a51361319e02681190d225a824bac23b12e9317e46e8893093d174e6cb85d298ab533413d4c2f886a594a5fcc4dd04792e76510967a97034764967403f807e50125b7c03f2689092e01f824a968b00fca164099807e026258ec03f16392cf601f91fa92db00fc4b6432f807e0cba58cc03f24352b3601f9378943f00fcae248d7807e47e2422c03f2a5d041601f81048fff00fca1847fd807e4f62394c03f0e51082601f82088ddb00fc3764725807e1c92350c03f0d411fe601f88448fcf00fc3ff46d3807e1ff229ec03f0ff10da61b488d68a0f26c47c644e3a6f6257a266c6d3293d018e03193ce898b152425144c394323e7225fc4bf279d11ce29e856087d323e414e43e7ae8a4fea1e4d7cd0c9107c60df823903e100fe01f8d4327f237241f487e71c0a117c6f98e011bd235dc93187310dba1e6c50f83e71bae0f246ef43e99b9238141f4845f163237cc6928de9297a11cc25fc06300c225721f4cd43007f37cc25f84c51c0a2b3428b8dc91632103422f8de9007e349413c82751bfa35dc6d683a38c5a138a01fc40d0a0e00fc1f483a31bbe1e441e486dd143e375a25fc4c51c0a2b3428b80b70fce130c25f867b0bea372458c8dbd007e103422f8de9099a03fc6928507198a331c2488cca8a0f0f441ea8dd7112e37f2266cdc908460f246eb80ff1a4a0f442838a1e81ff008423981952af223fc07f44c5959a13146bb92cd0e621b743cd94f91bbe10548518dbb2722375c6fe95011a490f2623b842f079233b409184dd09992b363f38e00852b11dc14a47e785363814566829b1c0a2cf414987e6967b38149888441088a10c46e4845f163237a46f9811b09b6164a566c293082e1f9e6bb8d43007a377c6c58acd0fcd) (ReplayFast.packedGroup 6 0x49549a8829c8f8f0a6cae8473d8b1e187e8858e2086bb187c1ae46f188c621ba13fc08328f6081c13f45eda61e0d3c9c0832a84b7096c59c8b170bda0d2c5868ae3068e0e7c6518b33166a231446484d70c1229022f6c39f14822c5cab98b32873f2c941cf82ff162e29041188b3504b62ce435f8ae30b5e17b476885cb2e6e0d1c1a5834f103e205403a8b0d14b21c1c92a81bd26ae20cc9359395016e096413e827b2f060a722f6ca4115c6038c1cf82ff162e08c459a854b0aaa2cdc8fe873d01fa1c0c37f91d70fa649543c4926b25ea17b413e83470de24d245cc8af88e7b152c1cf82ff166a155459b91fd165e2b8c2d78a4100ea0f4c39e8af910161f5413d875927511cf6571839f05fe2cd45208b1703c21bc612d8b3906960e44586439f966a290458b825b16721afc3fb878b0f121c1c40d8ae30fc65c3491f83d5166e0c7c1cf90d28c371554317869d18b5096e30d836704b61a264f3859f02261574699425b9482186ca568b350d121bc42e283a104b62b8a378c6f106ce1a2426394ad14b2225459881b114822cd458b86cd25ee53943c180b724aa0a7413e926b15c51a2659b94ad14b22c5c59a873d161a1a24bda473d966a290459b861b162e0e844bc94688de32ccc1b38a41295a2c5c59a88c511924ad42e28d1515c51a263c4881b166a5c34571461b962e2cd417f861b0a92296474a878b0e0e290434480b726ae2b8a344c36714822a3c17f8b17166a0a7413e93e315c5186e58b82ff2a762cca2f6cb17161a17143cf94ad167116962fa886089fb56b4987425b8b5e038c58b823106de2cdc36488c5119225e457c87f727c650640768b450f161e0c04d856f00664954419825b011212a437881531f66082225cc05112790e9e0d194350c8d0e7e22283a9002e0e9c279945d0dae190c30b92c92bb50bde2c789b4855b038c040d0ed259e152c04087e883c3038c11886cd2e163b443c1854b010349541cf827a806316bc37f870724aa207c27e8f1080330124028804d28ee00c40948019002a004c25c8e81020202044bc8a7913f62b2c9958a0f01c603ec0d789d08103020416085a481030bfc04082712b76004c00c80151d0212e4018812905ee17f42f682d50202152c1a38367055a07843f0861b19f62b0c0608ca083c307845f0461b8fc20c1c61c8a4b1a062c3a156c367068e0404156861b060e3b4451b8ac9266a2bc230dc34706ce0ab4362810116920dd42d7861b16ea2dc42fa865510890ab608082ad1692186c5c442ad930e1e2c3908ed1055917b613882ff05ee17f4080854b14b217143e3828f06ce33a42f689870f0e1e0c415873d0d12339a39ec3070c5e17d459c4689980233ac63f85af0ffd169600b82ff010209c4add9291002a12e4018804d059e1a2417d8213006202040098019002a3a0425c8051009a005439e85c50b4a21cebc593708b4b148cbc5849f0b4a47fcb6e473d893e4482344c61f0a6e5e2c14644b986b20204138854b0062013425c814305fe04044dc8a7913f6268499580e301f61bfc3839255103e49ac2e385df84fa21ca29bcdb5053912e6040827100620bfc00c801500263a044dc89788103050c04041dd89b6595a040c013003200540ee8e890a6e012402880810b8a177a040c1dd0062020417f95e1093e5784009804900a212e20eec1430a6e0bfc024827b0102099c028801903ba2eac29488b90d1211120eec53701020bfc024827b04b200c4028804d28ee077227fc8c30cf20a720eec2ff3026040409481dd16f6294c11f8b790d8a0c1c5a485af296e20cc2c7875b18de2e2c39081af03b50776080812903ba2d240f084ff171629549b68d2c89ff13fc6618a9f018227220f0ccc109fe2e1a0eec9870f161e0c390925503ba1f840f092bd01822a320eec1dd111a2b641838bac83bb07840ee92bd0182080c7888a628a6f020417f804904f609640188129003200540098347051e0d9c7408e8906b20b3c08092150a6e1cf446589870f161e0c390925503c2077495e80c10406298c7888a8c930f0e0c97a8c3891971f844468ad9175a3d5c5d1488d8d860e0c3c287891046206c9b5879d16a11f865d4830715a91cf60808b490c362e2c52a8b89170e038c35e87e08c3713fc5918cc1196a2a7c0a88c2889ff13fc54d8cbf18d6030435e85f5111913fe27f93e1150914de6748a590a6e17b67cc8b1718ca32a45ab86551fc114de1c1878b0f061c8492a81dd257a080c63e8f11178d12e674f94232c990ce61c192f519710aa653c89fb12f2268456591951401020622282ff009209ec009826b09f60964018804d0032005404091f1068e006400a80131d023a2453c89fb12f2268456585af01c60aa44a0875a810309ac19c835901010ce636a866326f9020627c84ef0b4a0a7413e8e811d1229e44fd89791342040493580e326560ce2018c2ff0092004c30d803104f609ac3098d2a8063111469386390c7a157c2ae854b0c4a014402681290032005c00a8013092e124422089871d1234cc0808869107233a4040803113524be447b84bb096217140d485a7119634bc7688fe3155d00c669380130032005402680510c3618f431c8497088215742af898705fe34cc434883902521244308842509ba50dc0248031002e12e439e8537059e17b239ec63d0abe152c39e89850afe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x545252ac51f14a92c6e1ce8b1a985306bc1044bab992e30c464d88a716292ea66318c77060630aa5d1c6050da521768b58f8f08c645fa23cc6a508f221725cece2f1d152e66add8459279a4a425c9cc33256a313a5c6d2bf1d55086610c93e6970f096c0998a5896eb548c2e34b71869e187a5abca8f24852d264b980b4964b407476a840d1fed2c4e1808bc0961715743234b03a8ba02c256ccc49150b27a424f4a178c2e5072483cd012bb5149e041852691b3061c0c888f900da236244ec50f23ea2c4a41bd7771a325ef2239c52508e520262b59152866f0cec19b82d48f4314cc46b452d8a5a2c623a1c09b273255c2359c62500f91a169e592ee8aef019c9e78a8500ce53349e785768b7b1afc4f14577887e0f2c27d91b72bb50f9616b82f12bb5094e98291508163489420289070aee0a4c2208425085e02c4bc184450daa10c4010889d0d66198c29183e5002a09c414c94ad05b617a416a927f2d4102c605887a11dfa437c879906d1fb239bc1299500816310142208907085e09e486980b11d3a437a058d2250532241c91284050d0a15dc22280b10802493c26e82790866008403a829326921d0c56c85bc8e871d0c248904105d620dc8614685880a489448382790aee111421790dd0532191c03a85bd009233b44048401003e023c92781468b7b07dc2de8a5716fa2e4c3428b54901320249e747a1920e101473590d50882285c3d0873b29463f4a50bc425085e540486640998132207a1f2c29907c9244616186631eaa01ca2bdc3670af520260c68049032606540108911086620222bdc68f0532167c2d1859b05260124047857b032609bc0108185237617a43d68444941b26b40608b6916f9267e22c82d4930b0fcc21e493b8d9a2c92387c70f1d990e561ca8b2c90ef163c96d485f86ca0a7242ac0e310ee03b458187828e9f00dc7da885e8e8b20548f447418ad2267a381c5ad249a4c2a021c0431e91072e3fd813b0395197e2d786c50b9519760108e0c8c1738248ef44c3a91e5fdc08d84c28b1b48ac8df41d981e607622bed11123dd149e119958d25da2832275c367022511d68b4895a8843020c44341d18842149c0e8447197aa54ec5f74395962a3c54585436b8afa3afc50b84652fd10ca61ad8984850b46b475d83d322f10746a9381f6821f043c547923a821f0084087836b21f5043e32f865d2a49030e0a08237056624ec04880c281431b341ca8301021e1e24b85815104620dbc071872906520282087c0e30d9a475c3ac881b09ce1f8c788943310ca16340aa40a1872a215408787cf0e060282087c3950d9a1c543e980a123ae1c1c3c4881f03a25c2a050c36f0462038c0a888550dda028492a8f110f76091418084e726ae1f8c05f807708ea4f5c3a2874123b60a1493984eb25de1ba48be810f08e111d6305853508e907461b7823101c605441ca88550dda028492a8f1106021b34a19879d10ca44fc3a7874b0efe479c1aa94fd03a205ea42ac6cd0dfe1e0c40a93572e1650cc3ce80c129de511a1cac0e30d9a16bc11887f72d8a4f8c0769419072a1e1c3c1858d01061dac92a8f110a6205542ad93b710020cbc42a4b41a8de49c44024b398b761c9a59bcacb21dd2cd6314852d26c52cce20c843c9663035406790c8965f56b43cf4b2b835e17b248cc5af12312c96071803126ad270601889c0962f038c112930f069e2c363c581e10e0e4ec2581d2552a2e0a9a57cc0a507d1273e1ac89ce95ef13cc27d8d3295c7326c1a78b92873f11341cf4ad9832a341a3a1c59f0b361d0a555c4772eaa50e2542c4a3098526de3328669136d1f9e32a9313255e17f4155968f0fcd1abe0d786551631024e0498cff0885070e10f86af0385295628d96cc8fc31f845c34a418a7636d229cc5391b6927661ad82bd2c3246e44ec44bd8caa12f2514c7d3171927a613b9322860b0c149004985a50e07a49dc45138ffe205222dc51308b50bde11280c105ed2606988866092eb49c48e68974919f4c3cad693068cf320cc9cd82a689a7134c103892c8c6f050489e41ef80424a0207bc0dd01ee07ba2efc5af0eb2206c93585df174d0e1e1ac82bd1fe6513c5bf804d13025e5c46741f9932619e20f4c26d297228a42a489e9053609d413b81e909be1a9435d941b019e07b40fc814102520bfc18885ef0c6e3a5c57b838714822cb44c285f516552906062822b186232747e08c9a870f2a945488387147d28a606c804d075118de0f681f9009a17bc31b49e993d2050418f849e93eb10dc22049e983da07e40f281e9009a0364498821f027a27d24e8ce1f24663ae24e4c28f05b526d62978531208d261680c8eb52352543482d472b89e2477a09fc13f235917862f0872a92131ae4a06826a920710bc21148ff98b20c045a040cd819a43ba006c38d048e041c00648edaf3a3c92465d7f71c3a44121aec35d1cb9232618e8b9c8567057415948838a224d7223ec2431105047e355847c804f0054013408d823e0232462c6cd18711db6022876c88f7086c23d4317862e2aaa461ca2913d103c68bd80f0916f0d64484424d849a53420b6c16d0cb1092612488ec911b0084944447d8d4a11f210cc5790431189e45b862690df0134481447b841a11ea422c9850bd21662405c2bd05e9120e47f917a811b120c581808c8fab1e743728815016e) (ReplayFast.packedGroup 6 0x2ca418d8b91206628342f68157035e31d497c8415253d02ce1c08b29042e0dfc64c82fd19c6332427586c306361b5c010850519a60544263959f0c2e190caea94eb10d251745988e89053a02cc41c44c7a916031217ec38116520dfc18d82170a922e440998c990a0a334c0a8836715ee40e466b81b10d2a031417e959e87030dfcc07831a86ff514c66d831b06fe0e045c88c992b3e450c1c88c74870352b4671831b00423264acf92b50696276463a437f8636131c64c431b8636338464c86c906fe2e4410b8b292cb604cc7ab80c519a6053c62395e1070231d218dc37f172232641138ce113323324371808112ca338c81985f5261e21843c28cd710461a3418d46e399c2085c3718ce3119f17d487b46e386fe2e4464c899912ca33221bfc37f089a514c040837f089a085c11b814102be0684b7893be86ff596c6708217165252b467185f521de127c64c822d1ba20dfc302834b188e578463a437f8bea2ca41bf822d1ba21e1434c85f99046223a2b6c36517220d9c1ac8ce3165631d218dc94918e9085e64c831d16520c7c18d8ce30ada15245c88a8f02660bfcb248381042e31d22b6ccdb05fe513218dc2ff0636514a275cb9109d60304552431b86360c7c670431b85fe0c745948c99045a1b0c1c28785104615b411c8329063631d22b6cb912b463262111c2272a36233c1a7840b2559055e66b815704462ca20abcb910ca606c4667867113ae276c0118aa5188e08940729033124a02e405e8c99119e21842b6934b0bf2055c0a986e3101d088e66b8ccf19322e4411181b10d860d3c987878b154a1c1c0728fe323de05c42b64a0d954a08b4361867120660e0c3c58b910fe24f4c66d8941087e3322275cb91045a1b0c338903307061e2c552894119924c7427580e5199d13ae3389033087e4faa089c113151e16142d794b72e062a4451f81ff0d3e3efcb628a7b16ce604c2758a8706962aa2089ca8f0d9a1afc3628c9d0226326a503c41d0999270e95c82da936758dc14648af9446128a2eec39d2d0917662ec85dd0a792046003888a8dfb090c4574395872a2b4228cc811244d092e04d840d0a32092c37e460183d218023d8c7b1136526b61188b748d9f108c220405980b2040c36d44c78d9e26b45c893ed069240cc63a84c709a126b64d68cda8d9f336c3678b91135b04e40878c751736338a367c6cf154a03044d688c09333592455280c1039a26641a4903318ea0d7404080ed135b038c5f84999ac922a94060931f17e126461138a0692931954447415d8462038c0ae4807893e503a07bc4cf19ba020417f89c317aa4ad4533815f068e201c0a0967b144201d407b480797aa1fe45aa834907422f123fcc34705d618264dc85df84ca0f3e01083ce86d302dc2ef40818102312428e836916d226b4304928d100e5abc4c891950ff1201e624851d06d24a34506808116d226b4b5796492d322ea43fc8b0d042d18264b2851d8a3a26b404087f901c618245b4930f0f161c1c1a7823105fe03f403a81e12d5d1fe66d78bf28c1302046248a2b18920bfc11b81410566008430487f911911826624844d1322037430447f982b6453231bc6c304620e0c3c587c30e0e16b4b7b87e523de5554a8780bd0b16201a040cbd501023262304c9ad046602dc9ee4081989259dc2d78c9b0d8a30c43028999133a31244d694070bc62df40408c6306b218dc28e93e1251a252464a87f9132218249e949498ca606c43ae47f9a8260724336843f04fa12ec4a48c908103501c4d68c311936181436285af0bc62df40d7875d0caa32741b38b0d135a038c2d78c9b0d8a30c4302940705fe178c5be81af0eba196c64a889513220abc03a80808ebb038c3fc8b190eba0b8441946379936008464c86c5135a0bfc488863716fa2f5453f8b0d8b0a4d642634a7f97aa26644ce821714fd2446010800f12224a5253fcd15132128ae17f844d01864cf44c84805828257e22f1c22504622df2266d7f3014f28ac05343a7a9ba093cbcf803d1e350c865418a9f0602293a0ceca8f2e8a290413d418f951e09ea0aecb0d2e15049e08e818f0322057208ec323023a4b04c07844508861054093815d2a4e51540ca84ef033a085458e419da8aa065424a969d275a10f20aec0512596191a093c3a7301e111420a8443023a049c0ce84950642067c0ae94228643603c222841508860474093843d0d5a12540108805033a30b495084bb0e8d049e24a802112ee012c1d69435024e13cc58d411d823a0c8402894550c8e065424a81192bf6603c9d688e6823b047419083a6823b51c4c078443275e133408e819d0bc61a3cb9482cb22064b0a2f1c323099a51c4c078443033a1054202849508b24fe408e82ab0042067c9509103100a29fc2a5885b087a169c2dd85e3301e05bc31282db139e27241a3922f26ce284c12792590e6e26943b8830f256a543c6428f1519f129fec07844302ba5a7421e83cd09f6576a402d471301e110c0ce92a1092a13bc29283a5100a5a7468f9550833b105424a819d075a50d4b4e84ef087a33fc1e644cdb01e00840b7862501ba085410d8c2b092a51c49fc8459275e110c4b98405082a178c25b80ef0642067c03a804b075a075403992932192143427884cd05860d1c146922f00fa4ad49b38a7f24b208c407e89a523ae1e249f74c2b8646)) (q (ReplayFast.packedGroup 6 0x6024a0881af03be19543be80b90cfe175c0a68a5b0e861bb24a4c013003a45ec11d88b48e8703843a1490186ce1a2618f86888edb1b343b648dd932a2a5a434c63d10d121be1ac8b1a843315e410c4793869a2522393c0d528ed19be547829c870f0c441c3463b83d24b620abc23102ad11e635884788c3305044fb45e7828221ba2a3d80f004110a61e984288a770904682451d8b3218ea140c34f0501138e01b899a80af00dc02b43e184560f82270c2911a610dde1bb8a5288e319dc2704453998e56ea10bc319302507460a081a281af25cc68f40d18b1e2c7a014c3731745008654784450042074401482712b760a642ce80d114825b4c42240d183a200a42918a8f08a60a6416d9527004209c4add82930a9603442228217092a035cc19821b08861c9c57b85a70cce179c4264217804200a4291844503a216744c98a8f04e256ec14980d72d8100a6222841d09c600a414d818f04b211142d0859d08a600842028a8f0b0a237429d8cdd016614748698ef5042e19bc85e94b708e1138e0148299031e096422285a10b3a074406884530042101424a8547016623742718113253e49045aa834f17a9151e0148021088a14ee0c785a10b3a23746fa8a0689c71014547920e891b41f424441d181a2008454781d102c205ac14982991386035cbfb41d1804211140e89743091a186447541d183a200a422284e30a8e01c454788eb2bfe271a271c1d1148200a40c741d180422a3cbde86470a4609c44cb829301af0a644b88a9481a300a429d818f09c611142d0859d05262a3c54a839d2e3e4dec22282930532074401480d70a76063c547947f027a1e4c271802113560344221483789f61ae23c9d3f101a25d1229dc4e3088a0a6414d81d10052035c547927500420a4c138947f152a56ec4af88370a764724c19843b108914ee222802105260a6c14c81d10052035c2718a8f28fe2a54138895f106e04f4add92750f2660cc29d88450ae6034401744e385320a6c547802924ea111425185a10b3a008446e84e290ab2e044bf44b58286014a010ca8f005200840f7849b088a168414c82db2a4e12d454a925b2fed008622285a105322a3c01082db2a4e12d42298a9524b6152c2ce82930b0a215446d8667109a2de4b528b7690ab1264bfb45e78b0a2de45bb8f07047d0086547802904f6486422285a10b3a0a6414d8293082e10742f380d703de470c010849b0e4e5f0c27145e796ae110c222841d151e00a413d92190b420a641498453080a133442a85e70cce070458e485585d64a7a2f3c14309363a7a06bc0d728ed113e2278854896b11145478293053216742d080292692240413d921916d2179c5b984b526f62a525b9c215088a1ab439345e7897612dc2f3937b18692da620b8444920311142ce85a116d2157454a9603082e24025b4c44505260a649a485a10b3a2a3c5b48a4104e2373caac91f11efa086c3934b69888a00a42d08299080a2a3c13d921909320b6ca938e971d3d2156629885517092a56547943c945711647a5499588922a520f5c19103d608f2434c63910d11b8e5fc821e8b9b099c47545a389064f3a271c229151e161437190ee8053138c22285a3151e00a413c86470db208a4abc85a10b3a0a642c282db1456018c03389a90b9a1284371c9a113f620d450044e3888a2a3c01482990536023c20b96c70b4216741498a2b05aa25ccb3384e32fed00a60149579151e1b8c14c8a2a8dc71b8c4ca844500c2019c39346e3894600a65478299005115d682088f52f0614dc37185750b312d9e5b98efa967343bc594d635233d2126424820311812c7649c8af696374b1c335850a963356c4528400980123dda586d1791f16118c8b349858a1616ec4c24a5b86ea038c392489da9464d8444e48558462296a3b6c5af10a9010e688876d0085238e7d38465235d0106020858c8043008447148d980422362039c02100e52bde0108b3893b300844ec49b7804226da0e1c02103852116010884495a30084942438780420e1a513c021144d00be010802e954b00845cb44b1804212c2540c021229929fe0108e888bdf00842f7400f8042003a1ffc02107fd28ae0109292944700846164a0d804236924f7c0211d01276e010947893af008478749ab804226aa461c0211185238601088e08f2700843c949cd804234da4d4c021219526660108e729273008449c44cb8042132a4c9c02118f52626010927e8b9b00842e6498380422622498c0211ce124960108e26920b00844f74901804226a247dc021139923de0108930872f00841cb48eb80422412472c0211201236e01088fa91a7008447b48b9804223aa45ac02111c922c601088da8b7700842dd46e38042234a354c0210d511b2601088b88d2b008445a45e3804222c2285c0210a1516362c689828b2f089c4c3456d809a5b3a27cd67117c113ae1b88c28898f3cac77e43cd932616021c0c4f9079a349421e437f89d217cc2cb431b8712499454041f386ca08e40df831b27a207ca18dc36503ea07ccbef869129d10bf66668ccb154246cc66242179fb61bac86a4157846608ac2f18c97089a2c52059c381165232642b6838116520dfc64c822d06de0bf4671831b0166055c11c80d91a2610fc9538aa503ea334c6678c75035205440728cfd0f3d055e059840506fe326417e8ce30702) (q (ReplayFast.packedGroup 6 0xe2c2b89273048a1d0c3a586790dda479c0a982628b7b26842d785c9174e16f2394c70127121014565810101020c944d089fb0b5e29e407180fb0dfe10fc92a87bb043a0a9c9b4827d24e6504c3a882e10f5e06c4a364701820202041ac89a113f616bc53c80e312f24cac07d86ff0e0249543da82a704fa1ca414e85852b951ca653c89fb134225e49958acb27c20d6417f8dcb12760a6c9b789e285c316bc07183750ffa03ec37f870724aa207c7888c5b05c2315c61e951b18c1171621188390b8a448212bd09904ad1b8e78888332c0115beae4950128825314072860323c65bf407d44a9860e096a253d41125760aacb3c43699f4a46b423191968633068c0a188b483b327bc0d140a181422cb43718cdf301e076212ec013003a023c45a41d98dc6337c0508b2d193a09740ec80b30d9a1134554808117ea1fe40ae425d993a2aa405986e319be0974a8c8cd1087e097464e8aa901661fdc3c587070f0e20ac0ec86cd0dc6337c0508b2d089a2e540468ccd12c247cc66a80750346125cb978ce484bb152c64e8aa901661fdc3c1925504ba01d40ec8aa90166213413d425d993a2aa405987f70f161c1c3f18bf481db03048f980ed01be038440184a883b3028418e8b2c81430764050816f1ef20e4492041d981422aa4115816f016631e412e8b95193a3de492082eb2f6a1e1c3c587830e2a495418c813319aa05440ec96a284bb31e43718cdf01420bfc0b78f790a0a33540a88c9d24820dc4554822b01660d940f98bf519b2038c0db872923ae0da49ab40a1993a028467280b317ea16bc55487f70f06495441982590f0e20ac3b593e30d9a038c11589e11eae335443f8c4b094e053c379825d168a17dc062832f0ade1d9a43fc3112b75028655480b30fee1e1c38a8bf527c608ac3718cdf0c4a0c7c877849119aa028492e8ccd025204ccb2e8b9486332aa405983192b76213612c973117e91b8e55480b30dc60bfc4268075055a2fd2426c0b3155224b40718bf48dc754ec64e41d98e4206bc0ec84ea8d9308b41c287870e2a24dca0c46b7a7a61fbc40d91d70d7e16b407293df2aa655ac8f793ff017a2a22353c2410a5e143ca51887f0eca1cc233fc0f52c1510ee21d88a1086a1b3a332c6c90b06142a068c0d116450bd634a82f48cc33f9c7fe867b1ff5062e0c586e28c43019403a93a68bf343e41e990e2898f131c87a45b9a10e39022b0c0e101f9155e7638eb11f41127611880f901f64d5c04180e515c9122e3c587830f864954994923525a9115e56f967716a50ff686a8fdb21f221ac77f43ed9d2e02ca0e8c44f03a208a217ec43f186d087e1cc8a1c8433434c032ce6f03aa0194877418f88160fb208bc5b90b05023618e800f811a125c0c7978b001e148c6da97831b9e367c36a868b062e198c8f8400f811a063c08b85e7092e003c8e7823b05fa0ff41a392c9092e5bb42a585e7030e04ec0a1823b089a373c71c84db088224e410f82191072296418293030956165ca878ed10f0a1a6c60185f918010ff604684970476179c0c782fd030e0b5414e88f913de231c077844085fb061c17e978b3026155c14e42fd859e09c4957418f811a179c0a1800f07fa063c0d2c2d5053a236413d418f85fa023424b811707fa0204afe81a52592003c22680813026063c13388e505d621321fec08d092e045c17e81a5001e473c2268299259214a4167813b0286115c04092af06b248642208939144625bc1fe81ca88af249404042fd834a4b24007912f239e4eb20d2c08d092e4b2400791cf034a4a5c27d84f30ac207769d684cc834b023400791cf092e116409d84792dde020408bc08d0bce125c09d92c9001e473c058811708ae11e494b84592dde13ec28084f30cca15840ee8d9f0cc2069466688cf1995069603d84db034907768e78459089a40e4bb8830505fa171403d81dd034b30bc46a4117a592600a046d2c9001e473c11d81a512ea603c8778081022e3a5c04697f6822f373c261400f847606540c98049001e1adc75189390881003e0ca932d022e08543538441001e10f46768072801f0124033823b030a064c220800f085e1b5435286bb042a06a44b48129089a4b24245883914b20c142e284ab28ea0e0a245c8f520822d040e1848a860b0c1464f84450c92323c36a8621194e180c5eb8375194a19fc2aa85af11ae193424e4649994a18846478f990c42329c1828c9f302e2f5a310c621191d184e2ae86130c911886222980f152624046548305193e096c1158151194a33a43108c3306e6183c5eb80e30b5e139c37f92550dda14f43ff926b03521934632827d2d0918865eb861706322a4c480844504b633a465286d701c616bc2738707103e172c2a58642860b11145498305191e188401189010632096c6748bd7194a47f407182790062139a310cc8f060a18845498ca71cfa418c12c8bd701c61d546524305991e1114182897f863e1412182ca93088a25fc1cf8083045615246548c33194e1af47cc830492ff3294222897f0daa24043be8e7c92ff2a4c5eb80e3186611144bf86d7191e29643be825b029e04cc1f0497f97ae33a46198ca70c0a3e6464785552dbe5c324b9c03300ee54423bec49326591d0e07181af035619e233fcca519d21b144808ca683bf04b4a88414da59e1fac411871d0fd21dd43fa86c106e2) (ReplayFast.packedGroup 6 0x292411483bd14861364a9d85ad10421fa417f951f0cea495429e854b0c522934215827d26ca28da215c1bd0bb90ef61de81b9149208a40108a3d069628ec1b78a4b0856163c12d92fb148e28dc2d78a3f09ae54e4a8984c10fd2293492a89d910be28e413e82e3054910ae0dc8a490452292c1ffc835146d0ef60dc8a490452292c06c825b2fb216bc51b41b9947a0d2c51d8347149608e4953825b0b1e28dc1de83ff27e6493c0dc8145148e24e43778a4287ff4a9c12d81bd272a292c06a842b12720ffc52186ef15f6291a215c29103810ef65258347069628ec51b85af254e096c2c7823906de1afc45e83bd01aa033c47b8695148a0d0451c860f148e194c56643bd869628ec11c93c683db292c524822909ad05360f481ed05a901de07285ad0d9a08c41b7878b0f061e2438387c3103647bc21593ff00ee14bc2c58587273e156c32788010a7a1b7430383bc8263176c429412b826204ac95b4131a59e1fac38e8233029a04c495d4549889215220aac5af04621b341c1869f1da21e0c287815510f9166e9d594108adf0d1c34445498f9e1f6c3c743e181c60f8229fc43f0846260c47844f584ba27ba20dc56f2b791006b3e92150e8e4dfc22a420f86ce1a3c4b283670d121b542a48a8f0b36167c342820f0836100427a932d09be58dc106853f13522cda27ac6d50d0a0d9c2cd8965041e100401285b7002a25ec22084332622152426e8d0912b5083e2cf896506ce110427a85bb0d0a2a3c34486d50d0e10f42f4820f043609e426f86bd093e23cc2db811b2cfa0b6235ec965011a25da343c59f12ca0d9c22084f50b76239434293110d121b541e088850d0e127c046895a8d0f1a1436a859f12ca110427a85bb110a232a2f4c6870b3e0d9c27a88e50daa230c133866306ce2a3c2f4468786ce1eb227ac3670daa13d2342c367207119e65f08cb1153632ac65f80e3270a0ecc30187048b7b1604148842286c360048a243339b425a9c67342fb86c2330c54e8cbf05f632ec2de8b8927a61fa492a8be30b5e038c153827d282632fc5f185af06c2330c54e82fb197616f45c493d30fd2495415789bb137e555c01980b90fde206c365943301c60a9c2b587430b163c4402d877518da2dec19987fe8b7b0bec22281bf153a32fc17d8cbb00424b3c3f687cb0b7a1a141ef84b701b2111c211839908ce04a4b2e45bd85f6008465683f101b220142518f352342404c466918486c30bec195c0212dd90bee1b08c6d197e2a7417d8ca706562e2417b8cc3018216f41a3889526221f1c64d45bd86562e2417d8ca706c231b465f8a9d05ee330c64d898107360d9c883432b953a1134590822b197e0bec2a48cc3194e0d846368be30f3a1b9440b80b71046493c1a3936a85f72a7465f843f195a03942de8b210cf20bec0d484bb07be4bbc3e2870909ce326a17dc687153a16f4590822b06c231b44c58cc30caa32fc35f843f195a16b4072837106564bbc9da87c102a21a8465985fd05f50cae33c8a9d0b7a2c844c58cc3087e32b4202836118da12944df89bb197e0f7c9868b8916f603942d6822b0caa1afc09990712bde0cac7d685870b1617cc38d871f01461eec40d935f0b951a1e33c8a9d0b7a2c84115836118da262c65f843f195a16b40728371187a053c34393b50dda0f7c38d930d17122dec195468786c231b40d786bc8cf32a7421f8cad01ca16f4590836118da19e461e8c9b010608ac34386bd97120364345c365249d1a1e0d7813312d919e635585bd164210fc656867919660bee5908c9b062205ac54e80e505f609645f191d509cd19e654e8b6b193516f61b08c6d1316330c32a8cbf0d7e10fc65685ad153a03942268b89193608940d785bd0d561a8c3be8cb325d228443de8c3d0eee3a9cb7745bd997e10fc65685ad153a11345c482251316330c35f80e506c231b418e81af0caa4d042de8c3d142232cc8e78961011e22322deccbf087e32b42d6844d1712262c66186bf06c231b418e83712bfa46dc3f3941717c609649e495cc86c30d849c481c90cda12ec1ef8cc30b7a5a121b0ccbf06c2330c65381c90cda2a745f185af01c64f843ce8b89102a4954153827d06be0d0a1b0c66d0daa0d8434545bd953a32fc13e8be324d61d6c92a87c3102a4bbc3ce8cad087e0c120d6c9a10b5e29e40718375035a1bfc3839255103e3c442e5853d05c618a461e41ad94f2038c2738080807f2b2c08089a10b5e29e4071837505fe2c5c5908af5117e22ec2de8605007e06b456691d70eb2161c07d80fd017a1d0a2dec9a10b5e29e41ba8b2115ea18143ae42e193c62c04b4b40d1934227ec2d78a7901c60dd404082e10a924a9c11c89790cf20a9c2de827d045608c4b8f89e316422bd4068864d0d7a181456646798b5e038c3ad92550e0e20542738c5b0f3a2d322dec979037a0d644d089fb0b5e29e407182ff054e09f40e081f5016e16f437289e28b7b02dc540868712750b8604089a113f616bc53c80e305fe04045658701271219e4153827d282616f405b82e103622bfc65b8cf5069e50ba33cc1010b5e038c3ad92550e0e205427380fd18b601d424081e1164116f653c8acb0e5202e405e8701271204040408359064a26844fd85af01c60dd4333829d0b0a23ac21f852b043a16f440f88150e0e1f0c92a91ef26524da41538f1100f2)))) (q (q (ReplayFast.packedGroup 6 0xf362068f408783261422143619cea3f7a146c28d0afe59542cc978a80d7125c24886d7063e0d8436b831f07824864009801d003e45ec037806b0b6608e445e8c2f0ed20b521e0c36122f601bc03581e686c350dc8c78642849338ec31f824909224eb2124c63f093609ec31f8e3b088610dc23f824907860f042b79637009a4324135424992ba15ba0cbce3b0c7e065c12482ef892a4eb2124c63f032e38ec13d9219239e008413d851705b60b54294811905de06440108517088a10140b0814306c24fc412480a505390d8629496c91c760e4c4f88ebf13ae158c28c42ef8232110cb3e85eb287605a42dd843d028624e210ac5171b9e067426182d5088609c44f4922d02865fdc83c895e833b0854547819d239e267a10ac215053a1074046843f0a2e108c2de907f1a160b348e78340842b107404680d3042a1074046843f023618ec11d91cf0cba136c643419d883a023421f8517151e0a4c0ce8417070e09c46e7978b1b6a148c4c491f10a560c94952926f1eda0d84638851f08be17541779140870f281c04642158476107428b808d05fa034c4f7831d0632473c28b821504f601c48974215883a023421f8517186e08547b642fd88460f3414e4215883a145c107844d05fa09dc8e78dcf252e050c046843f186e0b5408c978b04e2152c202816f034e02b4148841901a627bc568805501ba085425b80b705aa49bcc0192a5006e094439b87712842100c1c383430c9a172c07d86ff0e0e1f6c40f85e9118a16945d08b6d25be0d3c67945e9abda19e432f807c8b970dec11289288b4b172c2e385a90a31100e1648b7b16f20b74760830918b60dec99340ad811a10fc11d8423015a507c0e39370815b061c2f48403015a1fea17ec41d0a2e169413b91cf05fa145cbf291068bd30854be78ad1014a1b3a17ec2fd011916961c99657032e124c9d64517834a107618e82da834b515428b808d083a01442d2819727f206922eec8d905391696a9384ef28aa145c11d831d12ea242413d451780421a3c18e945504f60b540288021259204642d293f101a60a7446c80711bea0f3c20281410a2e2de47f391291e1227f44e591248b4b014416a945504f600848b9829d11b2593228bc05105aa0464a2a827b259200840a08df500e24fc41e780d3053a2364a2a919f0aaa2dec89044739586135c55f4035894628249fc8f3f0076167c0948517203a16942ee940105ae0b6c87a849108ee45dc3f9873906b21bd48b48473235600d41378eb88bbb0c7c8df849f0e6211b423b86dd22ee09d475c94410b6f09dc8d545a589260c74a00459f88c646622c1d025236253fc8bf45498a92209a2b7c02104a5156e09983fe89fb4d0c53244e18b5a47a2260ca9b153e23742c791988857101441c945d167d040e07986ed02e2040c32b41b581be54420d9c203036606d442a897312590ffe11589eb2cc504ae0d786bf02550f1e36b940f0922502a1decbe315be229c1888bb086bf539c96743318c4e256a154c4631f9507f610781fc84a7110c48184448447012c16d969d05aa049c03194d52a4e0464b50842711ce4f9427991f0823f047c3cc41ff887e30220fec16925f107b62f9939e837706542d141b9887e027a0d8c5830a52142a0b4c44307e21112090c2d10f29028e51e81b1149e06e451a81bb024205a45258a4909ae1fd43c681ed2a765ed405182ff05520e8451d41ed949606ec52481b9146a04841ff40a38362293c0dc8a35037604840b4825b1496292426b87eb0e3a1fa43ed80210146291c34484d1068e28ec98a954a8377083c52781b182d2096c0518a47037228d41118a3c82d3028c52381bb03da1b5c0d884470892291421f8615092205a4a4a41b183da083c5278a3d0372028c5238a35036213f495941ed949206ec51e81b9146a4d4c95a856f149d06ee5268a3d0146291c0dc8a350376293c1078a49304e1fb43e9914303da28ec522802d14720c441d041ed841e29240dc8a35304e1fd43c691431476237caf38a38837706e451a8a3d069e028c5238a4d02021692051ca4b0376293c35f8a370b5e12940dc8a3510da21c40f68a49147a04041a7930f26763b443c587830b16163c2c387c324aa1dd412d843f148603ac9b2936904fa028ca09935f1476193c3ff85db066107b60dd8a4f037228d49a98a3c8377083c5248a3d037615bc95a41bb947a06e451a953b228629e43468a3a837306e40dd9377149d06ee1de83650372036451e820f04724f9452781f52e3a28ec0fe81bb1a2629342fa84bd139a29e20dcc1b9295a293a0dcc25b0372292c2c78a3d03da1fac411886706be28ea0dcc20f149e06e436b81fd0922503a0dcca4d1496096c2c781b90bea57ac41e883f1056206c5848a3e83fb0d7c51d81b9147a292c52281fd0b1e096c06c81ff149a17d4129868b148d07fe33881fd1496163c12d81b903fd094e129883a83ff291436b843f148628fc1d980d904720d94b2e924f2a0e291c1e38449221d07f6522835f147606e40ff81fd148507fe11c8a4b087e096c9b588410f5620ec52381bf147e5f6c1cd8365220d07f60dc8a4b0d7e291451e8a4b147e16b42e48e21102a07fc0fe435f8372292c51b85af077a4a9c12d835f24d2291a1afc1bd06be4e542709348877b06e451e92b5149106e651e836f14961afc1a58a3b0372) (q (ReplayFast.packedGroup 6 0x4c49f4412b887e24cc49a8be9046210140e6844d15ca1274273827f01fa05ea023c4cf02b204ac53b8c2512b225545f281b316ca011c5788bf503be11120d9ca7706924d3a095c15302b206cc0958a73128e252c3068b608257314c0ac81fd03da246c48f8b53069a04ac9e98adf0fd21fac19187750e3a129a0feca6503df4d4c52841b382b206cc5cd8a64836705640d98b9b17c106ce0ac81ed03662b4a0f6c34b2ae506ce06c8405259e1fa43ba81cd02b21954267802102a6246c48f83652e0e217c56f827d03660cd415588aa82a707bc0a941d3887e2b920dac83f103620f441585c282b305645e881b503de2f340e98b51089a2b745318bc328ca2f120e9ca63179e06d45e98bc3266a2f1c1a7815917a207bc0e98bcc836b05645e8820f05a62f320acc1b502b22f4a0dac1b5178e2f3c0fe8bcd0d96298c1198625122e244c2c7831f2fb221dc3038b8d0b5216ac5a88511008e51fc56e81290a4e07b20dac1fd179a05645e981b515ba2f3c5318047040d05660ac810f16a106d60fe8bcd036a081e5a89353178506d60fe8bcf179a298c48b89131786077c5e2417b840e03cc0bd40fd82ee04b409a80fd01f215840da41df839a10143658527247a492c01d80df01c2077a0feca63041e2f4c0fe8b51089a2b741768d13087e2f2c5e28b6b17910bb61078bd303fa2d4418f844d15ba298c5e18231179e2f1c2c7873d068e0dbc5d78301029e27e4b6287870d3a1dac17682ab05a90dbe1078bd303fa2d445318bc7063e113456e861729d62cc45e2808307360cae11c964f1cee4b2474642bb84725c7488441fd97862f3c531834f266a2f1c0e9cbc52e0a10fc5e441599786298c10785251799054e06a8c2681ef1a2406ecbe32a7603dc5f1832b16c6308c06e957306360d245e8835d177e198c7aa834712220aec3f791d70fea54ec17f836f0d962544119820f0742212405c80bd03a607f407e872500f2054c0ac892118220b6c1dec51713de065c2218271245907f65f1832b16c6308c06e957306922f443318f5506360d1c48886cb2a760bfc1d08849016e083c0108517096a178c1ae8bbf05761fb43e993bd05b627bc0fe8c192f1e00b4608922d078612349b996c087430d1ca45432bacee0c6e195831b041e0d9c1de8d1686570c6c5f194ad05fe0c6c06e86c717c22d4c56f89fb02660e842698849178605cc079837110a10c6e18d8aef295a2d8ca9d82ff13f60e849288bd0863752b442b8ac901ba215c57692b50a120d2417f949b07422b72169c1ef099e0caa11bc0d3088907be06e80d517ca309442b8af10a124ad417f8303178206245b281410c8613520c4c347069218245e940dd94ea035453b8a65295a294406e8a6106220e848a18a6281bb0c0ca9d40d581ba29d453280d510ae028a06ac0dd0312035453481ef2e1229420f7c0dd26a629920c4c23514c9035606e8a7309ae1fd43c680d514a203749878a6481ab037453a8a7309ae1fd43c687eb1046163c360836514ca219c53181892e46028c11b81412e0e186415982d301aa26ba0c4ca6505fe0e1206ec0dd1846183c0c480478282011a0c4c0dd17c6308c3078509256a0bfc4fd834b0fbe2f4206ec0dd03122bb442b8be08313037429e8adf2b1e1fa43f687cb1236183c11986c10ce20d941de85b1176257b4b938b8d0aaa15442a6858f0b0e13e42df80d92cba04a4bd684690dd606245e1961b0c160af47e4418987320dc43ff85d90c520c6c77a40dd8c1e050406e8047863a190c46481ef0312011a26ac141046e057c510910281bb2f8418e8141046e08cc26a8bbd02be440c03a8a2101ba1dba26ac2330c0a0c0c26a464381ba25dc03a892c8c1f183c5b18b6116a614f61b782330d8217d49aa953b256a2e34b9387e90c5219d42df853c8c1f183c9a98be08c1f19c49a98be30c1e1554af697268c1f4d4c5ea460ba59e1fa43ed87ed0fa62f8c3f882330d8219c4af68b8d2e4e19d42df80291762579c3468bdb10c62f72303c6c10182212411993550fd61ed42c78b8d08ca104a2cfcaf115924cd412d45258d120d1c9a7451f97e62404050438f86965c121c0cb2115ae2d3478a8b10835b4c3c3c587ab0e420d3c329886122ca118c9d0413785ae0aac16d947f06b20e52084c58f014101069fc80411e8209c4a2a827705b60b5c1ac9169245e09c49fc945504ee272416d82d706b245a40208fa9286a3844292919b049e1ce437a87310c164184084838f00b65b448378177026e3712020d43528aa4fe4708827104ee0b5c16d835922d206b44e482ab0a4a152c8ef945d080a0e042cf860708c6422428f91bf0e721bec3988749008248dc9309447289619dca0897a90ef1181e20293f91c22181c71685f31ec9181e2028e091ed217ce28f91bf0e721bec39887490b1a5144a23867f2895167ea2a93f904e209dc16b82db06b245a476493f91e610e0613b945505b60a647d3827728aa0b6c14c827105ae0d648b4859e835b5154917403f835a00fa0b3c277068a09c44f484270ec6285c10d81670582236c1c084428bd309c413c89e9084e01bca1145d5824e145a2e5d18520263cd49c191a08b7b43c44628ab91975169610780a0896f30245ac8793179111fe8319238818b313467480c4886f43647818361081a43f220ed1b1113645fa201c08d0889) (ReplayFast.packedGroup 6 0x4ae07c839105fe04c403b84cf0042134407493531782306c180866d03925dc49c38af11eaa4e54161807311b609ec6fa949310b2300c609976f2bca0fc40f740fd80ee08d409884d70fd6208c38e87e90fb603e4267802109a20e441ac812b14ee294407e86f1262d04ae074831f094a1fb43e981310d9a04d45a7802d2e662d6c0958ac8826b03a403b831f094a1fbc8eb87ed0fa61c549a9855b17822bc40168c1302575e3cbbb40fd94ee5aa452840f980ee03dc02340e980ee18940748b5526a6147a074c077021e011c09c8ae12a760c044ec8bb280ef03a40e6813103fa06040f6862501f22fbc5f38923124e1134953843f15c2056409590e50f3e01dc1b6878881f303a409881fd030207b436680f9128624fc09a8aeb01fa0564b998391177503f60e681310f3e1e2c38387870e2a08c41ff80fd04fd04d607481812e122ff207cc0e903fa06040f68131089a03e41cf843f254e2b941c7815881f303a409881fd030207b43669733026a05641a5879f2e0a1e2c38380f8826b27649538bb481f304c40fe80830d9a03a4118818103da139c07c856101be02dc09a83ff0e2a1e1c3cf970b02b20d1c9f24135816e08e40e68131025204d409693f3019604ac37b892b125e1b6a074c0e916be0c7c0e98d2903fa04c40f6930f0f061dd43c587070e421e1c38a8bef069e5c14602818117fa08c40d6855b094e3054575815907e2081c1ac81c9041a5dbc30e886e83a707f409881ed261e1e0c3ba878b0f561c845f7834f2e0a30140c08bfd063e08c40e98aeb092a30349708c1507e2129c0ac83592edd074e0fe81ed261e1e2c38387870e2a156c5f740e983fa0604480813101d22964141849703a6167a141c1fd026207b40c080e914b24c3c3c18775069e1b5c18f8901040a34a4309850b05064d340ac866b06b20e44144820b176a41a410383010b3d0a0e18f86131a52142c0c08be703fa04c40f6834f2e0a2fdc987878b0f5608c413e881d260e2fec4db83fb022e161430f40e983da03a4195834906320a0a1a4c32b026207f40f68b55063205641c7812a865703a409881fd03da1b3424881d316aa2d6cb998b6b169e0e4409541d383fa08c40f6930f026617b4ad18787040206bc180871502b2598c1c88bb281d304c40fe81ed01d2125c5648ae1069e5c140e940e981d20c6618f86d70c2634a443782ed84165532074c13103fa07b40ac834b087e03a45ac970516a907f60c081ed026229c453481fd14a20bb405184970476081c07442ed94a2568c1808a6107220a0e595815883fb299ca0d92a71a2610fc1b2815914da5974535834b076601ac889418183da07f4538813114ce163c1238a51089a028c116861f0696298c18f81bd072255f43358a6111b60c048fe9187030229b2123c58f044e2dc20fec405088a04c40f693350462163c0fe8b55089a2b8439e834b02b20c7c0de8391078e55f43358bb317da236c18091fd0fee5b145f587870d3a28a20fec1ed03fa04c499a82310d9a1cf41a5815907222d3cb998247159107f60988231080a163c226839b0e7a0d2c0ac831f037a0e441e3957d0cd6236c8fe845505062ba40fe8ae6850704c4366973317722edc0fec4492fb907b6480813103da29dc61080a103fa08c497a980f0f0e1e2c57887150e0e020c07c91f3016e2d941ff81292c9d07f60f6813114ee30840508c0304624bd4c0787870f162bc438a870703fa156c5b241ed82621b341a3868914ee3084050980f15e207b460181fd16ca0d240ac83912e662f020feca771a2610fc6098b6b181507b61a38689014229dcc078af1010604c4366840503da0e6c364973305fe2f0430b94eb16620caa0f6c3470d12028453b808302622d94060834925e607b40ac41ef96b24d4c60541ed87222c4a0efc31f072243bc1808a60836707bc53b417b80ee1382098c131184a083c60e80f7841e00841b389e705a603da098c1b316c20d9409881b316c205ec57686c314e608c40ef8c23060e17d40f681590caa0d2c42141ed984617d40f681291f8252ec5de95e7181d07b611c93b883bf0c7c0d98b61026208e40bd8aed14e6077c5de83910c2e0564a75834b01662cc40418e771cfd077e0bd8aed0d8629ccb9980b2826306cc5b0817b15da19c460e8047026203520d9c34f03664c9460e41b3a61e1e2c383834f02f62bb453982310166020c0d9894117fd06ce539843f23de301a0bdc6710366054c60e844d02f62d820d9c1b3177a19c401181ec8367077c0d98c2283bf0b74361867114e60c8c0ef8b61069e07f411d8497048e05640d78ea3040a0b24b3c8fe2848f125c11d820786463a8c6868073063107f633881ed83be2d849a98c1c83bf04e42268047183906ce3388625105a054c5b0844d183905ee611930f0f0a208c5398231035a1e4c4168c17179e1a345de4131aa760c044ec8bbc81d3056436189910f12206c3c587c31e2a091c3c1865527d20d2c21f813110f6299c53585ad09c24c6c3ff854f0aa6161c2ed84ed0e16476c98580e9050504c60ac86c313221e2440d878b0f861e0c1a5817b0b5a5c143f296f72aaa13843ff89270a5e04c20bdc43f02b21b0c4c8878b0e0e1e1c38a8be902f6603c2ad8ae482f7056436189910f0a208c25b412b82b21e7c3c587070f0e1c5421f812b16b104c62c586551e2a))) (q (ReplayFast.packedGroup 6 0x56421a8659063e2a92023c03b17aa01dc01d802d041e2f945f08a65008e2f8caf6809117b622b441788290e321eac3e688230186115c970879308d22f740ac8447283d030e11580832bd1024601d8be1008e2f8c2aa802d041e57b403b8be50d7e299404881cd01b2115c041896b03062ec417f95bb06ca099415d40918076011c5f1802d041e57b4061831d02c200b4249823b00762f842aa8077041e2f9435f825d239e01d404880c9105e18bc2fe8605278249dc5d891b704e60e5c0e140c98f021f341ed84690762111c24440c3807629945a9822517c22f8c2aa802d041e57b403b8be50d7e2b7c041896b03062ec417f95e7242a449c0ac4047807600b4023897f17b5011e01d8a6501862b7c115802d00ee011a061c02d0dae00ec5f08a650476125c0118323087e09745d8861317b20f2c3df885917b5011e0a896630e22011c07286e680ef00ec016807717c60324061980f15bd032601d8bd5007600b41078be509f201dc5f1812917c21afc064831f05b60d1c1ac942b02b1032601d8305073600b41078a6509f201dc5f18129107a21043d387ab0f72104c05b84fd018207c411c845717ba4fcc04181592f9620ec1b283b117b63d84045407780762f84016820f17ca1afc2fa8bd50aaa01dc27c81b50cfa1a6434d96e080ef00ec5ea802d041e2f942fa8be10186115c56f807709262f6c456882f10521f5c3d5882310c61e4c5ee815906b20d02061c129007604ccb2e8b5280ef00ec5f08bd50aaa04a40168adf04760c4c18e8bb1034625840d0860500ea2f6c0a487a3008f10fc5ec402d80ee00b407b8152805b00ec016890117c900b603b802d0ce20d64023402d818602dc03b80dd0ce2011c06a803b005a04e406c8adf09f20c1411787eb0f6a572c5ea402d807601dc06e80c314ca02dc3608b53005a032456f402d81ba01dc01d8b5327a61fb43e980d5018619c4023829100760e445d89413156e2f74bbb802c818701dc06e80c30d8200ec06f812914ca2b7c2938bd481bf01dc06e80df01a900b60168bda818701dc06e80d50c4a19c4010803b02de0c8c0238a6517c2030c1198b53053a0a1c35b8bd905b600ec06a8b530ce2011c0a1813b00e624e40708495032234245ed81c90fba2f72070c32324e234a4585886e81bb00ec5f280f700ed0326099884880ef2f7c01dc03b01d2043c07080dd00ee0b4c07e8b5f127e250c53880f902621b340968e3706ba2eec18187f70f0e1e2c41587210e0e03240958bfd01da06ac09781da825703a401d812a825b00ec07480dd05a629c407e8b5f04620ce43c5894117fa04ae087896501c1043e074803b01ba01dc16980fd16be29c4118831d261e0d3c3c28823035a1e4c60a81590d1a0d645dd8303218d03f6b3b807781d203e401d807715d503a607e820f01f200ec5778c27089a2d8c1a780e881fb03f42fa80f9026204ac08794690c66028c418844d0f1a2c62087c0fd0bea03e45708a6702ae113418e8dd1021e18145d9412b860603f401d8131025627ec040844d0aaa04b45a7412b85fe03f42fa80f9026204d40518ae10aaa04b456481f315d204ac57386030a9222b2096c6cd261e0d3c096413585fe03f4226810e825b17d43c387851056208c3178699111d043e0878a51025a4c3a087c1350f3e043a09ac5f502621b343c387891056206c096861b16a904b63c288230f26043e0ac82bd16fe0f3a07ec20f01f204c43668af114ee25644aa844d063a08c45b280a10aaa51a41818bc103124bd4a8789ad0f0e1e2c34e85a90b5620ac31785f70be2250491140f9807603f4087820f01f229da087c03b02de01dc08740fd807605bc03b80fd021f29c406e946517dd03f609880fd045a00ec087930f266a58c409985ed0f0e1e24600894f12a2080438a881b087e598c0bd8c08821f03f4116810f025a0c1ca3285f51ba218145d98bed16aa0c440f9412d826208b40b7803b16c6306411c8365037e5dcc92797df01b2033c89181e918021aa413d81f30b1e152c4fd9186821f04c407e803b0d9a043c5b1812d177e5ccc5f9412d80760c440958c11025a1f7c0ac412d965e20ea095c3112bce48540ac82ab06965f843cf410f826208b436683072d5a17d47ab84bd0f0a37440ac88230c0a5cec2c78379254e2d6caf38b4e81fb08b401d81310d9a29d418396310bea29441b280fd14de194c485884314da0d2c53192a72bce29a4530858f0b6220f4b9d40fd86ca5dcc927812903d23f040f98a6081f3309ca328bf481d3083c01d813114ea2d8c6139335180218dc0ff40dd983e03740a940e182a6308203bc31b02a500ee07c8077021e011c1ad89d9026a03f411a813109ae1fb43e98139099e0084095840501b20a74070849b01d200ec0ef40e995b600b457340e1850e55f40de866b11b60c7c0708145253629fc4d5806700e209ea070c35b01bf0c7c16d403b81d201dc07c81cd02621b34293933324965ccc01d812d01be0384486890f2a2104d607e80f900ee043c023813901d204c43668a6f15d2149cb9981291fe62ee207ec077099e03e4087804701fa04ae569807681fb4bec22140f980ee133c01080f909a206cc07e8077046a04c426b87f50f1a03e4ab987f7068e0bfc1c8812b169e2d74180866d03925dc49c38ac91eaa4e54161807311b609ec6fa88590681) (q (ReplayFast.packedGroup 6 0x2ec14c81390a9604c406080b322aa05442c785a508890546059834715423c6407a802d1da20c12060c2990262018402181a7237e1ce437a81390556101421189c912b6455409180c1241e374c89b4139817604e4030895b0bd62aac50a4139827202ec030895b08ca17ac5558f6c8273455409c80610086069c8df87310f361114220842509b63c64a7c895b024a45042188592827301841558423139204e44ad8123160e119450a4139884610140308043034e46fc39c86fb0e6209044ad8123026245540608f1920e644dca28944b071601741f740c180c2010c7d48ec50be63d8a05dc29901760304097c6eb080a20e44ad9131088a110409284db1165030605d8061074e1ce437a86970182456c74790d51f06364c6e9805b08c644e481e8723228d030605d80b3074e0d1c09c8445025e083c2e080a10b1e0c140608aa08273108c39886dd0262256c898812308da510489b413180c23a32097d15d14123e1205dc12f088a110426d84dd017627d421a8330825f018421180bb215a09ea091c56f085e11dc26e812313d902ee030836a812328bc4358a0a80c304bcb6380410122295403092c9032601d40328127031a06540c2814102de09442bd873709ea1dc405e802d068e02ec99686a326822ca41878131044e08c452e4131930e1e2c38387e3158e29740d68aba817702440308185031a06540c984f511f222640478a27025e5b1c0208a5500ea0194093814102de113c2de8b4903522ce418780bb256a00f45d292d1157d04be0488061080609e4097829b074e1ce437d85a1012209bc03081930b3a26242a3840500420a64107818d032a06140a08075011e13d404a802d087e4cb435191bd26825e3c2a190ef2a0a02047f790d1007a26940638b7916f60ddc1128918825f0244030818d032a064c04784f5144e226421140dd832a209205ec89907d1022e18280bd19d22ac4673904b02b9018604893cf00ce0184031808b097e0374220812f22f60d9411c924f09be13fc88a412f811609d4220809101ba04b426e80632af2533425f93cf0092120c683849f249e5e3c27f802e825b4f3c033806100c612fc13c84831a0e08e492784ff0882370c21e40dd888a022e016837504ea024403a93cf299a55e4031806100ce0374107843f011604bc09681e701b208e492792a72f1e04d42ce85a113ae127c26f90ef0d760b844d08a79043a283c2d78655026104d606c92a710be433c16a41318b0a16742d0857d159a275c11585d0825f022c06e8091279e09bc13a94eb2b761a94403812d9a0e0242045c27904ea09bc06e843f01224f3c0338063299a022c36b93750906341c643940f04460bf407ec59d0b42241206ec2752af2533404893cf005a008405f80dd01fa036442f80ff9a2e09f44d08a7906be280207ed3f501210376221802100c609bc13a8049113e276c40582cf08320fcc9b840bf88860084033806104de09d413c80491b86239c67f84c9166614a41f98985120a273c07f8646812309d404840bd89520c12048c0bd2722037405f80fd087e02f420a808f017e03f44b08279017a0244025820f05b60b5c1ac9459133244148ef874d09b613bc279964112a5037605e841f017e10fc20280fd12c208ec13c80910096083c03a95fd301a0c4c18b91df09b65004016850d2c820b6c16b936704a20d1c15f83690e6e01cc3b8809501ba222c4628231191903f605e80fd272104ae1ba80b301424f142d7858f0d3e2b3432a8c62823b16bc2aa95b518b5043e18589870f0e1e2c3d3870707b20f743f195b7158e091c52e40fd84f202fc05e804b299a55e407c826f00ea0194b2e81032b7603f2081c02d041e020406880e5007d03f605e80bf04f2012ca66957901f222c416386a50d56127c26f820b2b52117488240f99102241c06440f7892e2e0a076c0b3278a1a7ca5b8a9081d30bac072cb7b14a62de448e823e81bf533416d8359019103764b0816f041e0374a00807306120b743118659038e1d3206ec075043e086201fc9a105c2283c53c86bf0caa057401f40d5918a3b444c3815d0aaa011c55a40c985ae030eb4e86d713ca1da2060c15d005902fe2228279017a09bc01681d5082a024c048816f22e6593c22784050042295416b82db2dda09441a383590b7a1cd440691690f2202ec59c93bf01020da431685551cce46ba049c04b088601d4a6695790126276c6e18a7914020abc4d040bd84de0b5c16d835908e902ee03a807d07061e2c3f887070fc611ca05cc39d2bb63864133850a8123191c0cc811c80ef09f4935802c808f1e0c92a878b0f864d9496a946d11de10b201dc03b069a00ca01dc6cb01c60dd49e98033055e23043f481af017a02e408192b6806716bc071982f055e555c967858700661fa492a8f11054e016c941958b011100b6016820f007629945f08077008e0c140488be32bda02ec5ea855501060e6cae9846b0f921e9205dc03b008e0c14016820f012257b453284f900ee115c0608bd50736572c23587cb0f6d024601d8bd5005a299403b980f15be020c0488bdb01861c4c38b87b50f921ea401d8bd514ca011c182802d041e13e403b891f0736572cbe58467081e02dc05f80bb076e112c2ff83df12424052048c03b14ca00b436b8047060a083c5f08be50c2a1244a0d84df08822d4c10682f70116) (ReplayFast.packedGroup 6 0x50424d80d30522535c47b89710bde60ca069c0210122157c2ae829d015e3ba4069401b80460544056814502820464048806104f60e74633801b27ca030a00dc091004214a414e801b003a09a4018401b815e008400d80d388461112056c1450582220430b80cf015a09c431e88db062a15e41458930815b0514048806104f62794055c021014b14a417982f1116226a40678f20806302bc43790ce8047029401881510046024403080ab239a02b409f823b09ea03b4069800e81db08ec27a80ed050e599c14e8417001d04fe0118031014a02ac048806124e2054c1488971027e0b141a186ab24ee130a09fc0ad027d054e01080230062029405580ad01220184138829d027e0a1c0ec8443245a1164bfb413f812203b66e791f0815b018407094592fed02ae0a880910ada02b405580a50062054401180ed01ff034487740ed812247c427d8501136614da056c151012215b405640b180c229e450089a101c61b2c4e040ad804202ac011802d012203fc14e40ab814a00c40a8802302320244694855d068a02ac36b876905da22a2055c151012215b40118021006215740488689014a34a4016829d015e3e5c4378152814b0544011809100c202c40528021001e125c202819d010203b2052c1510162061c0a18023012206440b7803104e2046403081a704a21ce437a80ab052202944b889ef00aa02b493780370112067424c9249005e110a056c09100c2211424a86ad185e22dc56891f112725692055c187028602440c882710232018414e80af11f2231c05590cf12720a2422191cf08b202b2058c03100460244030813f01620084107829b052629046e7857523e21014068934906c239bc869967d0dd60f4422f90da81630544048856d02b2083c0488031053a09f401181a7027e00b40308dcf23e20c94068815f086e02c427b80a081630184a1382510e6e1dfc2a58c4513fe02c433d851906a6095c27485650ace23149f192dd16de2a0a0afc0d11db6600a0acc4a3027f00c401180910d12211409f802110d210fc47d413f812205442b680310abe15740a880230232024414e80af10de0562018c06104f6008c6fa80310c8e04de74b80a9810243ba018c02300c209ec6fa8151012200c401080a9070e003c24b8081080a03b637590d281530184010827b1bea096401680ed026e044c05940318046018413d8df502a21a5c0168091006202a4148856d02de06440c385e712e2029420289ef00aa09a409f849724de0674945413f8d1e14a40308697024a199c2858563027e14642e940a980c209ec0a88091053a02a40a188d88153008c048829d015e0544030827b0a5202a40af886f066e136c2a0415f82320566b1b90ce81db01841ce969d0dae45ec28e40a98046024414e80af02a2018413d8df5006200b411e86b900da13ec29591f1050e26c425181010152101400c922481531a243128061284e03b4375936322b643548ac82570cf602a2076c061284e3afc4f88a3300f612bc12b83a3015352fc62e403180c209ec048839302c21bac20280310bce319a018c4050122018414e8e3d00322364b5040238062054404882c10046604c138854b005a0184076820f12ea285c0548db5148203a447a897d080a5b5a054c06112ea083c0548b7b0ada083c5bc8a53005a0a7413e91f681db008cc098271005a0084076906326e62e640a9c125223503b601182710ada0084c09802d01520494480963710e502a65cc911a8047604c13880610152083c076816f02be008c007819d132e101417586eb0a1a39fcaa2903081db02a4107981301da0a6c29182930aea23ac2ce855d18bd03b62b6829d2c6e0a32054c9e904e24eec4f4849a8063054c0a8802d006201844ba827b01220b04633981300c225d4080820f0c8e09ec12c80a90b0a03a4b2b80ec8153099c294829d25461712018c153005a0084227815902de14a4323806104f60bc4132826705ba0244c0982c113520764145829d016e02a40bd80312b4e19920bdc69704a21cdc3b880612cae27f418690c11121056611e80210a52054c030827b05e209940a88091302626a40ac89b1009a0a7468585c482a70544160806104f60bc4132802d0122054c0bd89ef0322003c05288f90b9a0a720bdc09130260464061820f0ada5b3c0bd80e900c21a5c13d82510e661b8439c879704b239fc894839302c254f42028019217e38f408994f482c344a403081611cfd05ee048806104f60994c09811901865b3c10782671db60f2c21f801901d2430a0b0c9d52eea43fa0a9c06104f6099413380210a52142c0a989ef032205660528f2082a7604c0168153115e04920a9c0611cfe44a4010869704a21ce43cb856d053a342c71f953d220d054604882da8273020468b4137841e00b41c9807b01a20392092c06101f500c60308b7916f600c452940fb96f2294c1568b7681230b3c04840c19d2e42b419e974481230a5c04840bb85e622c2018c0e301f61b14018409185960a6405d81a7026e0304092839b012104960308043237e1ce43cb953d1cd211847cf89e9024a17acaed413780c202ec0d1813701823dfc12d8359025e04e413884748273018413d8aad215a258a09bc0bb018204dc138846106b245a209bcf7f00c2068c13d812f1d2e42b4211412f86ce04da060c061173902ee14c8139025e))))) (q (q (q (ReplayFast.packedGroup 6 0xa5c001802700360104165806105ba0b3c0d18647005a0d941b38a5504a21ccc37087370ee20d1c1cc91052cfa11649e1843f0116468c50d804e804f0184167801b008238442218445082a10942e5919e80070b3c030829706ca0d9c1ac801b00820b2c13d802728b200ec001823b008e284a001c97727b613ec001404782de00b416780611c22006c0208a5505960d1c15580a5008e1acc04040a58596018416794590036010413d8df500c2010452a82510e661b841428957161a220c1b4403b86b2009ca2c82cb059e284c013802d06ca0d9c1ac801b00820b2c030827b068e00ec01f801f81861b5c00f8c3a80770d64013945900360104165806104f637d41b282cf047a126cc19821302ca20dc1f24027805a0d941b3835900360104165806104f60b3c1a382ab0482099c01380a502de4f6c1fc8221016602845c78047133a325c01d8a90814b009c00d80410596018413d802d059e0a5c708836506ce0d6452a82510e721bd412c83470556040405280c101a6019206ac5af0dc5034e05980a10b5e4f14371875724aa1ddc3c1838518c650445be40c1868e0b2c167835906ce0d94052802d05560e5405080910bea0c1cb148fa8814b006c02082ab13ca02947bb839502662e3a052c01b0082279431282dd005a295412887370ee20aac18580478142011c78a8b8e812302cc0308077954e078464d40478166018463982ad150d009e00d80410596018413d826705820afc1ac828f052e0b3c023897707f201dc391967d088a009c12683a5078101de03082cf07f20b2c950816f0036010413d82f105e60b0415f82dd14aa094439b87710e621e6c03b84992d82524404f842525fa101412683a51352158c1f9936714260da4a65830d0c5a463203bc16f0c4a0c345094047857e0b74016836506ce0d64147829700360104165806104f60b3c1a3807728021c8c04886210036128cb3e804100c209ec3918a5504a21ccc37087370ee20e64023808b009e3fe422088b3167e18b4142404f8202018417d804f03c21cf45634047894a04040308e11008209ec52a82510e621e6c12c8405087e011c20a80a50c5a17d4848858d006a3eaa052cfa9014a1d4c075946d0eaa3b9c4c69096814b30fc2aa87e102662cea023c4a50f36477417d898701aa011c6774091803659f402082cb00c209ecb4e839d13ca111417882c1057e4d0412683a507ee26a203bc01b00820b2c030827b05e20b0415f82cf052e0a3c03b84a3093e4fec0dc949080ef0104030827b04ca0b7452a82510e6e1dc4312969d13ca126cc199491013e101405c83a51fea02549b3895714260da444580830619013e386810e8037006c1668a8f0122018418882770a52013c393807708c239b419f94db1f2e41e41e2974280ef013c00d831d063e0b3404884a32ee659f44ad404f80362a3c03082cd008609dc12a873123ba0c4413681a701220aac02780a51f3e3d645ce833f22965a6ca7e874f2a821bcc93e8076814b013c00d8a8f04ee14a41888061059a024474b80a51a020b0c8708461067e0a447cb828700a60f147fa40a5809e006c18882cd28b21182027c01b06220c7418f82ff005a013c10780a5018209f406980b301424b4c1a793e314ad034e00d82cd01222a2a060c01b059a0c44048925e814b013c107801b00c20b3413b8311063a0c7c0168091093e0294060829124bd0306161801b151e018416682770a520c4404880530cde02bc143886f1fea0f141b540a5a8b203a47bd8e8308c639ea027c4510035008e5d580b319ba4f8c2c88aa701464e4c53d401b8046054400d804f014a506c06081410122373c07f91f08183018413d86471bea04da052c04f003602440528291268d02960a8801b009e008c0a0802d014a02b60308d1714f2280415689a0814b0084048829d004604640e68d29161600c47cb8095088a10144d28f2e809f006c0118151028a00b40489813015a285c0f98239080248240278271014a259c90340a5847201840528a411c5102960e680a4809f08e40f98401241205140a0809100c209ec027825918ce099405d82931172508c060811307d902b616081510036008c010804f04e202ae5cc97f6814b0a74685896300c25e2c9b88095003a2694a1b8f171b4e1baa027c14501220184052827a8037008c0a881410232006c02780ab04e202b406980d915020184a5440d380460244927967d01a6290429c849f2392123a069c023012208e414e80af03e902b60a8801b0046050425140ab80460504a5681450122018413d8c671bea02ac11c924f250e4424b3e91f1003a14042798a0d093d02ae08c80210db214a414e80af01560cdc2a0886e81571ad43b4404f82822a140a281410122018413d8c6704ca442411c80aa8037008c0a88141295a046409481cd005a0dd404880610c4a02b400d82710c7a18e42ae855f108a169c35680d30a0a01ac22c80ed016e0a4414d94d701b22a040f288e10686069c4278055088210e48f8825112ba173c398873702921dc43bf813f1ece1b7c0a9926f009e02cc42381570dc9013e1cd804f1d19054e1ab8355064223fc1bd81b71679013e2a59137009e0c3c04184c0809f47743a486c30696013c477847d06020b8c32888d7161d04fe12d8a7d07c21842076c239028a018471440d38122008c00d8151015a) (ReplayFast.packedGroup 6 0x14c473c828f06ca0d9c023809f22c241ec5fc8ff910ea11048b384330862189a02cc405013e000c0cd8eeb0c965eea023c38b0d4d00960238025151e4682023c047004a01048cf4047808e00948d1404785a2010454780611c220954398875f0e72009402c8f350df60d1c18e82ff008e55dc058830504b608b41be81710f1600b403284eb013902c616880611c2201640128047020e175c1368f3520aa1bf420a9184808f010454782550e621d7c168834704da0c7417f80b1060a096c116837d0f0e1c5402340b18bae3d6c29884151cf23e4204ec36514b101660128003216100ee0018eec804b010454782d100c2384412a87310ebe0d1c18e82ff0006009401d80a5013a0c1412d822d06fa1e1c38a8059008d015e54782d100c2384412a87330dc21cc43af91dd14aa3d0c02b40a5808246aa04ec041004a00ec54782d100c2384412a8a5504da090404e80a5020e02b682f841500b63e8c8c540a58e763ea47af85d70a6210547ca838d051e1cb42b88f6a813b2a3c79f405785a209b45478f471d963b84aba95770c8a540c3a785592a8218ac11585af01c60cbc1478ee48077009416880611c2200ec02b405986c62e1a02bc2ff05a2010454782550e621d7c182831d04b60d1c116837d0f0e1c540238365170d011e7d488d10bae053c0a582b68077009401d8a8f00822954168826d008e015c083804120ba016c20a8fa32311015e0208fa4808f009401d8041151e0b4452a826d008e3ea4083841520c20ebc8c64047804a00ec0208a8f05a2018470882550e6a203439c86fb0e621e6c3af91dd14aa09b418e82410bae11c402381072aea55dc1b98415014a0e344c7880f28e602740c78e7900b2015c07a85bf039e196c29640a5a09e540c032828f06ca420c080806d85420cba023c0250bae0b440308e1104da10547ae8d211f2500ee0128041082a3cf416880611c2209b47a085d71dbe34847964025951e000c85b82d100c238441368025063a096c04f800300822a3c12a87310dba0b442208365084a296401d950102663dba01dc0032149009600190b900822a3c16880611c2229540208003082a40ac85a90ab0a6214ea00dc30504b608b47688083155d00560308eba8007000c9fc801a800700ec188831d059a2a3c01680030cde02bc00a806d2dda593c337827d151e006c02082ff00c24414890967d253a12ec01290a32c99009608080b30142009402387d514ad0256107844480db00ec18880030cde0054057801b059a4414b3e929d2b51019607180e7018d0096059830527c62a8200ac03b059a593c001803b0cde006c547801506760c44057827d063a0c7c16682ff005a5bb401292f92cfa010452a82510e621b74030849f08da019404f85ff1d52465ca20916680cb127c23684a30202295412887310dba3fe45fc843f023e019405980a1278a4b4c1c293e309162a8a032ca5504a21cc43cd806112ae4d9c1b483d321d22174a7c915f1f0e118c8b14025858a02bc01281f90b2a11ec219818a804b105400d4017970e096c0628304802b0c4400b8015004a54a416440178cde0c4454790cf26e2005c395404783ae483433d8fa88077006c9d78047007643ba023c01b00760104030827b00064fe414e80c100a223644e191c32392011c06188c70472345a023c01b0082018413d805111b2270c9fc91c9238604646e180471bea02944634047803601041ce862509ee073452a805100ca00dc12787371026018413d82bd04ca0bcc2838d0b012a4c34263978f134a3c0cb5c8ef88077006c030800300760b6c02380d900da02b407680d0815b018405b802d01da02c2036c01b000600ec06982db008e0364028804100c209ec016829d050e26c403680ff2cee08e405640ff80c22524030823d01db069404040d98082018413d91f109f61404279826b003a0eac9b8404780360104001803b01a60b6c08c805100c209ec15e826505e60bc4283804712ea53c40308975053a23e411c89c2808f0144020806104f60994283823700a20104030827b04ca141c04a802d053a09f447c80d9039a5284b3b806103a2010413d8259088a101475789a516ce3c248ba8cc3008e1c3206cc04105ba295412887370ee200b411e816f061a27f4347812481a700ec00d804100c209ec016800327f20a74060805111b25b3c8e191c90186268453c88c7055a08e450040c3803601049fc806104f60a7402888d92d9e09944f991088183000c16d403b80360104323800300360104030827b27f2370c16d80510232049cb6791c3239200ecc0988bd1bea029611c804f80a2239a01dc01b0082049c9fc80512d9e0e7408c829d00c209ec0168d0b01864c34114978f007647c486784fb290500ee00d804102324fe40618a5504a21cdc3b8812700a25b3c8e481cd053a09f4312806104f6096416e826505e6141c185830d012a0944398879b0d1201842229833080a0ec44d290e91e1600ec02380b301062a341a58ac4808f01842d7893b054a4474560403b9c460fac70d40038532000a013c3e703724fea001c01b00820b2c03082cf068e0d641b38365005a000c32381a321de00fc1658061059e000c0d1802d052e38441b2836706b20a3c00d804104f6295412887390df609641558027072a02cc05089dd13be28942d7858f2f0a45c42cd944a804f)) (q (ReplayFast.packedGroup 6 0x5ad439a880d0e6e204c39c87970e62477402182d1004a0c7418f82ff2a7a557c894809f2a7a44b489580a6808f09dc02380430006053492480430006053402682d1004a0c74b3082910572441a023c061151e0094023805f013a000c451804305a200dcb5a873123ba146c17f824104da1cfc8e0868f22ae202433d85d7113a4c242c4854d20761cbca81954127c6271204ec441155a01b6217883880bf011c02182ff062204a418e825b060a0c7c11683330f0e1c5402f822d02fa053c620405f81062abc31a8ab0808f011c02182d1004a441c8ab8059951e010c168868f0cf60282023c04305a20094547800300c2108c0238e97085e41fc3374047880a00dcb5a8735101a1cdc409873123ba010c1688025151e0bfc136804700b2456c02f903c80b3009401b96b50e6a203439b88130a36455c12b867b244e1554b6a4047884601841c9812305fa094a021c059052e000c16c804704ee3e9402184652359010e13b8fa500c2009402196b50e621d7c54780031bde427c8ad95750e7e09dc012915b0006427c136903d1e365ad439c86fb0a360c74547828f10be00b483a810100ca163433b806c808f011c04e8061004a04c42328eba808f027402380251431011e04e831106b2121c18e828f151e217c080802d04da018401280432d6a029402384650799011e41c80031146455c02385312075011e20287310bae41cc43a8047228a0a5489b40a5ad6a1ce43cb86fb0e621d7c001953d1e32455c84e903b2aea019428d8003213a41cc2eb957705ce0b942c6944b054211c4357409d804a018402196b50e721e5c03080a5013a38c2052cc811f010276a9e8f808077000c0308ea51cc6202472b4029880a036a012c0250076000c0a6831d083e47aa012c041005200940308eb6804b018454780291d7200ec8548025151e1a3c04e803d00c200a4bcf8735101a1cdc40985151cfe029400a92270cf613a405085550bf5029603082571d7502760308e1f005300a404e8a8f0149027e82b805f234d027601b8041004a00a412787310e9244a4001809d080a3cf4474819b2892426c848409d806e01040128029049e1cd4406873710261cc48ee912904da0bfc01d9497235a489c02f856920a1017e28d8037244e095c33d84e509d215942b393d70bf61b145b7402980521014012800325920b62014c029151e468401494a30e621b7428a802504da0c7418f8a8f00060b64964849f08da510479f90b7015a45dc0888175233100a601d8129004a09b402f8f352242528c39a880d0e62477428a803705fe000c8d190552162489c12b867b2612016ca7e85650ace17042aa884705ca00a494580f528cd017e0128a8f00760144a5187350e621b7428a8037063a0c7ca9392c9292e13bc2788d190946127c26e843f08da510402f809d0df2027ca398569039a14649909178813f2a3c18e908322c223e4990832926e1027618e911326423b0c337405f9e1647b43a08f2c80b3000c16c403b80060b64012c29700c2009475780250082018475b802500822a3c16880611c2209543988a5504da000c01d8e1500c23aec202809f0ebe018470885d71c3e38c40839577064a01847268e990716017c23e96d11242158ca6f8e5a80770094547806100763ae202bc3051112096a01dc025002a0094030826d1c9a2a3c1688025008229540308e1104aa00ec02b85d708e21ce437d87310ebe477418e82ff0a6239e402c81072aea0dcc173809d0716017c23e82612da215942b380651a1d02760308ea100c2428c74c40599c561054182817f04b5015e00180611cc900ee0308e1e804b010454782d100c2384412a87310ebe477452a8399004a015c01d91a505a209b418e8a8f000646a47d090591e7242cc6fb805b29fa540c083957705ca0a3c1b28fa3211e040402c840e8077015c0128041151e0b440308e1104aa2954136800300763cf472a819b234e1cc482b85d708fa15ac147908c8077015c0128041151e0b440308e1104aa1cc43af91dd0e6a09b41cc831d063e00ec8d180030336102c2eb8047013a4114851904c813b102c202875f23ba53f4a81828f06ca0d9c080809d2aee45b485184452102133c150829f065e231433b85c10c561b4204ec55721463e2201dcf3b05a200ec0308e1104da0c742eb8ec72aea55dc69f8edd05ca14c4a81828f06ca39e477181010822016614f832d0dda1eca02bc02500822a3c16880611c2209543988a5504da000c02b8f3d014a47740208e5503360e2c02e809d11de01642eb82b1051e5b4484a409d8082417202cc04108fa15ac147909080af0094202809f00822a3c16880611c22095439891dd0dba2954136831d063e0164b5d8057013a02c47af9049020e0e2ca7f84e32b7902c6202809f068e0e64a7e950305ce0d641b28367020202c40838fa3081e1ecc3dd93692a0245da058c405013e3e3c1e9812a813b1ccc370873123ba2a3c17f80031ee240b485394fd2a060e2ca7f97bb2b7a53ec11580eb020a138a02bca8f0006015c778405984da02748308041151e0b440308e1104aa1ccc3708025080a027c04e80591f52041c39886dd14aa0c7417f805b051e0d9408080b122f2414c84940b19e520f4c20d409d951e09b40128059080a027c02082d100c2384412a8731063a0c7c2eb809d008e411a04ec5d7080a) (q (ReplayFast.packedGroup 6 0x3d437692c480f33d1c7708f1d1de2351c78081791e4d01760038037004a018412096c913e246fc37587310e721ccc86b8dcd1e3a44ec8ac86dd0dea1b8402e95bd00f253d2000c003004a0b541a380010082191c00380cd00c209ec01687d91d66024203cd4ab2a025724a2080f501e62cd40b985ad01324ac2000c037049e1ce437a803b00020094030804104f6000c3ec803b00a20ea416a828f06ce0d641a38a55005a00dc12787390df609640038f43292e011c621806502de049c06380cb0b0601e407a85f900f601f42fa8c89050232fa03ec003048233046458a2d19f6165c374862d0f1642ec08584ea80f74cec3aa807c80db1014036844080b7016c16f825e800f0094001800705a9017e2028095011100a683f86ce800f017c1b38365068e001c14b828f005a021c03d808904b200b401b96b50e6a203439c86fb0dea146c1828ce914b212ac042838300ca1e0c92a80d5005101ee003807b011304240594087805a001c202807b000e10143758259005a00dcb5a87390dea000c05980a10fb216bc06a9255102a47a4211913707be1d4cbdd408584e21bac01b96b50e661b8401280031dea3c6c78f88830fb23c4a03dc6eb06ea00dcb5a87370ee21cc43af91dd004a000c030827b0a963c64043907720ce41ac81385d700b60b7c05980a1056a098cbc385af0caa1e8202fc297010a017c01d8347000e0094016807b0a96111400791b50035021602f8007080a0d1c147802d00f6152c13880852116021e01b96b50e721bec03283750e6a203439891dd0e92146ca23944b243a1634a288655035e16bc8f486bf01ea205446b92550eea3c44a0a832f0a664f5a042c0372d6a1cd440687310ebe146c01280031e2e0e248778f3b1dda3b8c76e837f0ad648dc2c682a100b60b7c15a884b23d21afc289407b804a000c030827b0fb23a5a02fc36706b20d9401d8347000e009414b828f005a021403d805f0882111400784dd00362c0c2158019086624f202fc0372d6a1ce437d8405005a001c01d808500f6021c03282710252108c1ef808907a20044874805f1b0215942b382a70eae1ddc04e843f19064fdc5cf409d84a641ea02fc02d0b5e0a9c3ad92550f862054432805f23d210fc6574089a0e600dcb5a87390df601941ba8735101a1cc436e87490a360184a23944b243a1634a288655035e16bc35f870323d203d446b8819103e20543d3820924aa0f5c2378f110a6a0efa043c0070076108c78c83d11e4610bc1a8856f186e124c8bd407b805a001c01b96b50e6a203439c86fb0a360094001806104f609643ec807b0c6228cc39f809b00ca512c90e858d28a210843aa8b1700f90216012800300c2152c13d87d90999017e2d7886523d20ba465e4059804a018456381e11985001e0128041005a000c00380590c8e0b541a38b39012101660038041004a018413d8003008b1f64b264007806e5ad439c86f50076001c000c003004a0b549648061008209ec0288037008e05bc0004007808a00ec9fc92c9292e000c01282d5068e1014030804104f6014401b96b50e6a203439c86f50a360d9c1478047005a1f640b7812700be0164042800700ba221c792405fa43a487c842405981c60094030827b04b216bc0f08f110eaa49543a28cc2808b00ec854803b004a0184020827b00a2000c96482d500b2011401d80372d6a1ce437a80018002022402a8003004a0b541a380b32a4e13bc9648061008209ec028836506ce011c13580a1005a049c0c389ef242a0be404881e12682324c2598b7c808b0094030804104f600ec028800325920b54022805982de011e1b2814717f259843ec80f1022a10fcc19404580760094020949700060b549fc83d3004a018413d80372d6a1ce437a803b0252000c02387d9010a20440224047868e0094030827b2d6a1ce437d87310e92146c001828f0fb20114023917922c2429483d862d0bae11c4a359447065a3f8c03e4047804a01849d34045804a018477b88ed265d010e290803708520c9a01dc02500060b5a014d21d054500965478029004a018475c4025808600a40128a8f007601148c9811b0c762a3c8da4045951e00a40128a0b0077010c202831d0006011c01d814d23d500ee012803b0086011c13b8a8f00520e6c094826d0e7e20e41ef8045010e4192022c03b29ba1ccc37087390dea1cc436e80450a4200a418e831f151e117c82f80590852550202cd199225645da023c03b00522a3c47140438076537439c879700520094030955f00860c7418f8a8f04ee2bf44f8912b1ca1010e01d94dd0e721e5c0148a8f2a7a16da01dc025151e4554014c05f008e010c1688061005239fc4a2873104ee0a4402c8405080e180401d405f84ee00a40128a8f00c2274402cc04700c200a44a287390f2e009418e831f2abe3abc030849f24de11dc266404780860b4403080291cfe251439880250006398474988091ca60a440308029004a2a3c4e88061004a00a402182d11cfe2514749851b0e6e204c33d80031cc2175c2fd942704ae09dc747855500b100a6021831d0006017c026814d0052010c001805f029a013402380372d6a1ce43cb8025063a598413b953d2259017e13b826d008e00dcb5a8731004a2a3c02f840d071200dc28d800304821cfc7778edf1e820f5429885d70eca452a02fc047006e) (ReplayFast.packedGroup 6 0x4ac340cb8002280a063c00114090316000894c8187000432040c180024b8a05bc00123c102c60008fc2815f00047e940ad80023f6a053c0011fb102960008ecc814700047e8409f80023f7204ec0011f7902660008fc4812f0004803409580023eba048c0011f6102260009018810f000480f408580023f1a03ec0011ffd01ee0008f5080f3000480b406d80024072032c00120490186000900c80bb0004802405b8002404202cc001204501360008fec808700047f3403d80020844c098b7a8077000451582d680730004592402f80021c3c907402b800239bc7ea85b51fa500a60008e430c5a391a012c0011c823b5480d95432001008e0598155154d00760008f4c802b00042dc400780023eda001c2750002004418f8003000e0c74262801506223fe40068e3b0e4e007416681e9027a3464129829d093e44ac11c924f005223e42c0802e803b0b644e9965d1fe211041948435114900569fc81f72592549c228800f89e20aec9f2801d26e1001e18f8365000700040018011063a001c9fc868f001a3f9c71d8291005a03940e08667282638cc952400d80021a3c050901d000200d47f34007852e000e000831d0622040413682ff001a000c8108ed91c8a35ecace8fbb1ff600e480580071fd60a74016827d1a1600540118cf722de1602003c2d10049000e000800d063a0c4400882ff0076003c1668b2500561a3c0018fe71c76094c14e802d005210fc003400380021a3c59280b301421984021804725a6000c85e400f8002003c7f3403b801a0b440008a3100790036000901d000200440068fe7063a2fe418882ff001e4b240288451087e03c2007c68f006a028401680e5053a09f47fc8bf905b202bc007833b023e01349548bad14be51945c54035800219ec80f400d800200449d1831d062209b416582d1001a409401a8f52801b0d9c01d802b008e0034026c001210d00ee01d802b008e0036895800c808f0004720400d8002010c01e901f00020aa47dc8af30bae003201dc0010166384405093c5005600f4021803b1c81010e0008ed4807b00047a7403b800202cc2df8587280e407c0008f750ce640047dc8fcf136a0e2c12185d71096041c58286fd07761b4c04b95368057000480d402580023d4c81284651ff500560598a570eda2df2008c0012025003e00083750146003c2408cf111fa33dc2e085af27c649ac5918af50eb219d430286a0801f028c56793e315a9002e0008fe4800f0c148218a590eda0d3c559400580023b4a001c76d0059000602d800b004a000c00382d705aa09c4020854b00c200040028015088a1104107800f085e385c1a38365002200b200ac0250006001c1388005090a0b5403080011cde0d9400a843f186e14148e78102802b001c020856f000b001c020827100c2000c01282d5068e0b5c2a5800106ca0d9c0168005088a003c4e880118202009403080011cde000c324825b01163b44180876318a100160018025000e0b54147804104e20184a1381a7237e1cc48ee801505ae04a42a58001080a1bac01580051b4e004472c402b800e0104030802500060b5c000802b087e137426d86cf24de046c22d8479095a23c2015c00700820184001802505aa0d641b282d7000207ac0158422806f050c09d893915a100ae221804102d20fd4219843124de072c313863d094500560128061000239bc0018e491cc21f447424007804a001c012806104f6000c3ec801500c200047574015802a018400089d1004a018400a9427000239bc01586eb1d0a3a3c68e8e928057005403084cc802b009400182d7259200040158015004a000c16b805105aa0d1c030827b06ce011c01680a1024e17d4048402b8002009400182d7292e0054202806104f6295412887330dc21cd440687370ee21ce437d805105aa0d1c1cc82591cde0d9c1478047005a05bc093802b023a0164997830f0d7e00f403281e12e064964443402b80563af474d862d2b6d00ae90e921f1cad0006000800b804a001e001943c8003009400182d5052e017400391b50001001e02e8001004a000c00382d5052e01b2003c07b00ba00040038037004a000c01d854b04e25aec16a81a7108e0a5c8df80790e621cdc07a80f30dba47743b8800b0812485c1a380b322ee171c5ba8819103e205c1b387d30f86208c050930b2bd61a0c1dc845f00560c2a01dc03b00021014012806104f6010c02685e72246036a021c03700ba5b248df87330dc201ec0008007008646bc39f888322ed010e01b805d2d9246fc39986e10e721bd439886dd004a0004003803b02520ff420e8f0121ae438c204845f008501ee02e8001004a000c16a829700da017400380611b2d01760008405259200ea000c00100b700940018d6c8003000400391a0800b0094001806103f61bac00540018002001402d8271006e069c8df87310ebe001c01d8003112e017403d807d2332117cba682df20c901f685c845f215d01ee850903f0ef6452202ec02521ae43f422f90ea80b70014001802500c21f6413d40058002001c01b80250006017413881a7237e1cc439c91dd0f2e01e400580052abd002e86b90a122761f4481f4005806e069c8df87390df61cc43af91dd0006009416a8347000e5aec01d812900c237e462291af03c6175c1f182df00b60adc1b8806500160014086810b0196)))) (q (q (ReplayFast.packedGroup 6 0x6e0b386468003000400d802113ce028402180870cf601b200dc02113ce0004003802d00060d1c1ac83650205000601089e7000e0094114802d000600042a58041003600ac42285a7006a03346cb8f6d008619ec62e83210d02547c071924b169500d642282d505b618e431e8041006a00dc06785ee806f1ab421d40359a3604642af855d004208f4052856d053900ae31c827108fd006e0008021008218f42a5802d004a000c1a38297292600ac00d80350886126c06c8423023622ca01ac0010082000c01580ba80372e4c00d8056805709c42af855d084e1d8c2f4821b0582110c4c284448003001c001827b000200ac6fa84cd05aa0b6c6e18119009d00ae00380010086000c13d82590042279c0128229005a085c13280fb1662126c14e921504fa0aac1da86bb008e00ac01a84d90fd249543ba82a505461a6c10180e3066a2a3201acb4301062af2015c2290b5e0a943ad92550fe2205426b85c9246200d40418b468003001c001827b000237d400a4001804a0d9411e8007000600ac167800128c2086c25c402b8006001c13d969d073a099c147802105ae0b0415f802b00065a740108445088602e407583a50e46239a015c4cd215a06c2003c037005609bc0128279005a000c02c813905ba21fc2508007088a110c02f8577084a45f403e4059806e00ac0314037804a128c015c2790006191c01580252af2533400182db297a02fc222402b84f200b4001834706ce01642de8037005600dc02c806384de009413c802d000643bc222805f0aee032a02fc445082a024a01bc03700b309e400186470376016202ec4771ee5016602c8359004a533400182d72bb6516427983ad12b5016613780030c2e11fa01bc025094500ae59c80c2804b00ac012807304f20372015c02500e6049c001802b04e200dc02c849500b50166455812701c245a4bfb4037805600942af855d04e201cc0938059004204ec0a0829706b200dc02e8191092a18f431c887911a610ec2cc405d80e601640108025024e00ac1388297006e0b3c312816f000643bc221842f012d00ae015802500e6049c00180d505de133202cd80f004900ae012890100e6049c0a08003301e00ac24a805900b7267c06c405980b200b2015c073004a00acc0781411202113c2af855d005a152c001927110de0bac019c0b30b5e3b44a8f8c968057009448080a1016601cc0a0816f000600b413d802b00b6010c17596e3064a00cc52b834f1521016e016890100b3000c1a38359020500ae11d849704ba03da012c07300060094015804104f209c46e78059033a016c9df80aa80b7050c09d8279033a110c49c8dcf23e2016c24c87fb038a03c202dc27904290166015827104f20094039800300b2008402d937320c6035a02dc00300e60094015827904e201640168141014e02044dc93bf01fd0166bc58041028205bc107808d239e0284202899f3006020418b89b9112636d4175850d01da39fc4d380908057009403981430282000c015819504de023c4468063031a02f4010820f1c2602342ce85a11efa10fc99686a3237a4d04bc784cb2a0a032c04082eb014500ae0128073028604ec0b7800304f6017402c819100ca008424c805b0056485422985dc8057008413d8df5010202b404f805f0a1e00acad388e680b70094039805d00b2019424c802d0282000c06b805b2bc2040a032c073004a017402c81870322000c13d808d00ca57f413285cd15f227ba032c00301ad01762ea80f280b3000c012807300b2008400596ed00b709ec0a080d70bbe0baa02cc97501510096039812902de000c1a38299052e0b3c012804104f209c46e781a7255e016402d805d006e50ec06c40378806110c01b83f5084501766e7804109264a5c06c405b808249c406082530476473c42d4059810239bc04a80b7244a269a012c073059e0d9c1ac8347005a05040018011032a09ec3ec8025002a040a012c073059e000c008819504f61f6400a8011092601cc1678003032a09ec3ec8367052e0a3c14c816f0142035cafe929701ce029c012802901b617d402c90b900ca021402d85e100b90116022827a818702cc05acc9b02ba2a9a039c00305b6000c05a8072812f01e4002809701861dcc3d840b5816a041c0d182791049041e24a803a816b0b5c0208647092a11640754073816a09bc039810700064efc00182d706b2516407540b5800601cc08380b504e24efc05a8041000602ee16b835928b2256a015c081005502d600182d712ee4a840398367020e1b641ac8297051e0a6413d810900a614a408582f30176224c2bc80b4821737d426680811439042613d82d725421b6408482672bfa0afc13d82d7088a110c97e824d074a16ec25880ea820702cc0818c97055a2a42084cdf5002a035e04080a680e7041c1ac8003034609bc16b81a30212058c831850300e61ac406b4109a8b24412083c3590006041c13782d722d203aa083c00304760acc1fc819f138e056caed4105a9e6032a081c44f016602845c792f5256a1e2c3c18c730e421dd42534003951e09dc00140ff81f6002a052c8f9006102767bb809f015e027412580a481eb0b4432340d381a601e2000c001049103ce000819681e300041de40ed80021982075c001245d039e00093a281b700044de40d980024a9206ac0010c7d034e0008ef2819b) (q (ReplayFast.packedGroup 5 0xd641b2800500a20b3c022826f2af243bc17a803e800b006c020820f000a011406282ab16720e02002c34700360104107826f1532566c8778055007e56ec07380052722500403c801d0132287c03e8b270112018420a80b1048a026c1c5951c8037010450b8d29075a00da00ac0170082006c00a801700360104001827b00021c8c90c80271be9006e00b93f900020094001804b2d8e006c14e96cf00670eb427892468037000c012802d0002005c137801b073201d410c820f068e0d641b28e4f007d006eb63804b2af2533402080f90b66051c9c881bb0269005e000802d004a000c00b801b0066035406090ef05b6015cbc58049148250dc61b80ef00de10bc023895d248e217a023c43f008e51f441c40578036000c00b8001142e0814027c31923e100ce13c80cb00ce4f3c16d401b802e0004107802d004a000c1a38297051e0a641ac83650036035406090ef006600fc8db842f1072011a019c5051346081461b88db085e045a00dc347041e09e413790ef0196006c01f95bb2faa46dc08280d3008d006e36b83c8802f000c0538025002e000c00080330036127c024827b099a1c8c06c40499b9e27a406891f0803700cc00b8001041e00b40128003068e0a5c14c835906ca006c138849f10fe00fc0534047841e10fc045401b8072083c13d84cd00365d143b0808a8067005c0008025000600cc0238d07122a493cbc780d8808f013c019c0252af209bc13c80170002083c0168003068e0d641b2803300920b3ca6a82f5007e031a019c02504f200041b28359068e09bc00b820f005a000c24f887f007e017406340178002000c282805b00060004282801103ba083c012829705320d9401c8033019a17a461b843f002d00ce0008297053200e4012836502020d1c00185050022077431c82710a9600b4019825b060a00ec18081211da23142019c36505320a5c00180010a0a00440ee86390abe157436b8025006a58dc29f4011804a09e400080030dae011c008803301fa04b2027c00305b5011e01294cd000200d49ba812c806b000c00085050075004600880252af209bca6680010dae000c14e8021006604b409a8d068067000c00882da8043185c10b842729d659542bf816c8023000401285a304f2000c06f40018022009400084a2803739bc05683d5015d001e02086468003001c001802505b60b54222811926ea000400388250082000c16a81670aba34a4010829d1f2e5fda003c3470002001c0128229005a000c00d8035018a03d42a580328037008400d82970006000400380370082094c060403784f637d4b26401b8002000c00d4035816600ae51f81e11629) (ReplayFast.packedGroup 4 0xc04082d5002e07ccb3e80d8802f00140408003004a00b4000820f150a020416e981305d639fc894804d0c5a008c64d4013800a000c14b8299005e009400982cf001a001400197a30101004e00182db001a0044002802d06ea00940018297051e0a64009854b15b2027473740138006029c0088003000a0a5c14c803900a6003401280812b42127c90a89cd02d6256c29489a92cfa19a49a0400d8002000c28280350036267c009855d04e2157c00680173005003600982710036000401a806b0022001400c829b0019006639382391c51005e00182d50232000436b80252d9e15b4b1b8019002e0a7447585e5087e15ca00bc0210061004e00d8001006a000c008802504f61b5c16a839d002e151400f8f55002601a48bd81bd04721a4a00dc001006a04a400185050dae00440028025052e0a641b282cf007245ecb1b80170aba09c42af86390ec614fc3084017987609ea00ac003007500460028025000609bc008807f014d001600b80410002083c01680250006005400d800505aa010c00e964d04f600dc0389219057a31a407282db0d220aec964401d802e00140218003005a000400a801b00820094b6390ef05b64b2400e841f0066217a00ec20f007a03440744005800600b40008017002a006c020820f004a0d1c14b828f0532))) (q (ReplayFast.packedGroup 3 0x4400a802902ee002403d4011800a003404080252f4900361ac800b00820004012800305ae032400f8c548017000c00690ef00260034002800100060204005823903e61004bfb400b800a004c008800d0002083c001808130260bac0054013800600340008a17040a013c008c00d000a0004016802500060d6400890ef059e0d1c05985af06ea004c0408b7f242a4f3c00a8b391b9e4a5cbfb401580ee02ca009c0b3041e028435f8a1701ea5074691854b0bfa195446b4011801a000c8778347001a0014059802d004a000c00880c50055004601a80050102000c13795bb0029003600180a70026003400880050002) (q (ReplayFast.packedGroup 2 0x31dc95392c8801b000c0168001001600240038041000a02cc10780a10d7e0d1c59c80b48013002c000802500064fe4004800d2592549c70e800f1385003600182db0013002c0208001004a000c1b280092a4e0b3c0dd917b09de09ec13589e52f45002600180a7000a00341a3800b008200b40128003025e) (ReplayFast.packedGroup 0 0x410780050142000c00580410012001c006804305b62ce464d8ae30696)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36119 : (runProg 6 (evenMask 217) (s36119,get4 s36119 0) p36119).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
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
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4319 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4339 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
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
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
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
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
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
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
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
  intro h42 h44 h46 h84 h86 h88 h90 h100 h104 h106 h110 h122
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u82 := (R u90 (R u86 (R u84 Z901 84) 86) 90)
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36119 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3793,(R (R (R Z7261 u46 46) u82 82) u110 110),(R u1 Z3 1)⟩,⟨(R u15 Z731 15),Z4644,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1922,(R Z5479 u87 87),Z1922,Z1922⟩,⟨(R u63 Z3023 63),(R (R Z6695 u46 46) u110 110),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z156,(R Z4000 u72 72),(R Z7463 u44 44),Z156⟩,⟨Z1038,(R Z4836 u72 72),Z1038,Z1038⟩,⟨Z2229,Z5679,Z2229,Z2229⟩,⟨(R Z3201 u46 46),Z6836,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨Z406,Z4176,Z7689,Z406⟩,⟨Z1400,Z4987,Z1400,Z1400⟩,⟨(R u113 Z2534 113),Z5903,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3393,Z6980,Z3393,Z3393⟩⟩,⟨⟨(R Z590 u44 44),(R Z4476 u100 100),(R (R Z7804 u46 46) u110 110),(R Z590 u44 44)⟩,⟨Z1629,(R Z5140 u96 96),Z1629,Z1629⟩,⟨(R u113 Z2745 113),(R (R Z6278 u46 46) u110 110),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3613,(R (R Z7133 u46 46) u110 110),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3832,(R Z7290 u82 82),(R u65 Z26 65)⟩,⟨Z758,Z4716,Z758,Z758⟩,⟨Z1969,(R Z5505 u87 87),Z1969,Z1969⟩,⟨(R u127 Z3063 127),Z6728,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4038 u72 72) u120 120),Z7595,(R u1 Z211 1)⟩,⟨Z1142,(R (R Z4859 u72 72) u100 100),Z1142,Z1142⟩,⟨(R Z2293 u100 100),(R Z5720 u96 96),(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨(R u63 Z3247 63),(R (R Z6859 u46 46) u110 110),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4328 u87 87) u96 96),(R (R (R Z7723 u44 44) u46 46) u110 110),(R u65 Z449 65)⟩,⟨(R u90 Z1436 90),(R Z5010 u96 96),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u49 Z2551 49),Z6006,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3456,(R Z7004 u44 44),Z3456,Z3456⟩⟩,⟨⟨Z614,(R Z4518 u96 96),(R (R (R Z7844 u44 44) u46 46) u110 110),Z614⟩,⟨(R u42 Z1729 42),(R Z5180 u120 120),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u86 Z2798 86),Z6458,(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3651,(R Z7165 u44 44),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3878,(R Z7361 u122 122),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4742 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R u104 (R (R Z2079 u72 72) u100 100) 104) u120 120),(R Z5608 u100 100),(R (R u104 (R (R Z2079 u72 72) u100 100) 104) u120 120),(R (R u104 (R (R Z2079 u72 72) u100 100) 104) u120 120)⟩,⟨(R Z3118 u122 122),(R (R (R Z6760 u46 46) u82 82) u110 110),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z262,(R Z4080 u96 96),Z7635,Z262⟩,⟨(R u90 Z1265 90),(R Z4900 u72 72),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5751 u96 96) u120 120),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3267 63),(R Z6883 u122 122),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u90 Z497 90),(R Z4354 u87 87),(R (R Z7744 u46 46) u110 110),(R u90 Z497 90)⟩,⟨Z1496,Z5050,Z1496,Z1496⟩,⟨(R u113 Z2633 113),(R (R Z6086 u46 46) u110 110),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3501,(R (R (R Z7033 u46 46) u110 110) u122 122),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z656 79),(R Z4548 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1808,(R Z5442 u87 87),Z1808,Z1808⟩,⟨Z2870,(R Z6530 u122 122),Z2870,Z2870⟩,⟨Z3684,(R Z7192 u82 82),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3950,(R (R (R Z7394 u46 46) u110 110) u122 122),(R u65 Z115 65)⟩,⟨(R Z940 u20 20),(R (R Z4800 u72 72) u87 87),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u42 Z2145 42),Z5652,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u127 Z3153 127),Z6808,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4118,Z7657,(R u15 Z305 15)⟩,⟨Z1349,(R (R Z4956 u87 87) u100 100),Z1349,Z1349⟩,⟨(R u49 Z2510 49),(R (R Z5786 u100 100) u120 120),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3320,Z6930,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z545 79),(R Z4426 u96 96),(R (R Z7772 u46 46) u110 110),(R u79 Z545 79)⟩,⟨(R u86 Z1535 86),(R (R Z5099 u87 87) u120 120),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R (R Z2694 u100 100) u120 120),Z6162,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3555,(R Z7067 u122 122),Z3555,Z3555⟩⟩,⟨⟨(R Z696 u46 46),(R Z4587 u100 100),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1873,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1873,Z1873⟩,⟨(R u49 Z2932 49),Z6618,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3738,(R Z7238 u82 82),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3800,(R (R (R Z7268 u46 46) u82 82) u110 110),(R u1 Z9 1)⟩,⟨(R u15 Z741 15),Z4680,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1931,(R Z5486 u87 87),Z1931,Z1931⟩,⟨(R u63 Z3031 63),(R Z6705 u122 122),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z165 u20 20),(R (R Z4008 u72 72) u96 96),(R (R Z7475 u46 46) u110 110),(R Z165 u20 20)⟩,⟨(R u86 Z1058 86),(R Z4840 u72 72),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2237,(R Z5705 u120 120),Z2237,Z2237⟩,⟨(R Z3225 u122 122),Z6842,(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u1 Z415 1),Z4186,Z7694,(R u1 Z415 1)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z4991 u96 96),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u113 Z2538 113),(R (R Z5939 u46 46) u110 110),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3399,(R Z6987 u44 44),Z3399,Z3399⟩⟩,⟨⟨Z600,Z4496,(R (R Z7812 u46 46) u110 110),Z600⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5146 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2756,(R (R Z6334 u46 46) u110 110),Z2756,Z2756⟩,⟨Z3617,(R Z7140 u44 44),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3859,Z7298,(R u65 Z30 65)⟩,⟨(R u15 Z762 15),(R Z4724 u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2001 u40 40),(R Z5587 u96 96),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3080,Z6739,Z3080,Z3080⟩⟩,⟨⟨(R u65 Z227 65),(R Z4046 u72 72),Z7606,(R u65 Z227 65)⟩,⟨(R Z1154 u24 24),(R (R Z4867 u72 72) u100 100),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2318 u46 46),(R Z5724 u96 96),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u127 Z3252 127),(R (R Z6870 u46 46) u110 110),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z459,(R (R Z4332 u87 87) u100 100),(R (R Z7727 u46 46) u110 110),Z459⟩,⟨Z1455,(R (R Z5018 u100 100) u120 120),Z1455,Z1455⟩,⟨(R (R Z2593 u82 82) u122 122),Z6022,(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,⟨Z3463,(R Z7008 u122 122),Z3463,Z3463⟩⟩,⟨⟨Z618,(R Z4530 u96 96),(R (R Z7848 u44 44) u122 122),Z618⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5190 u120 120),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u63 Z2808 63),(R (R Z6477 u46 46) u110 110),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3656,(R (R (R Z7169 u46 46) u110 110) u122 122),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,Z7368,(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4747 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u42 Z2084 42),(R Z5615 u100 100),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z3122,Z6769,Z3122,Z3122⟩⟩,⟨⟨(R Z271 u22 22),Z4087,Z7641,(R Z271 u22 22)⟩,⟨Z1287,(R Z4906 u87 87),Z1287,Z1287⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5758 u100 100) u120 120),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3271 63),(R (R Z6897 u46 46) u110 110),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z512,(R (R Z4358 u87 87) u120 120),Z7757,Z512⟩,⟨Z1503,(R Z5054 u120 120),Z1503,Z1503⟩,⟨Z2645,Z6094,Z2645,Z2645⟩,⟨Z3517,(R Z7043 u82 82),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z660 79),(R Z4554 u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1813 u100 100),(R Z5446 u87 87),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6555 u46 46) u110 110),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3708,(R Z7216 u82 82),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3966,Z7423,(R u65 Z126 65)⟩,⟨(R u84 Z953 84),(R (R Z4804 u72 72) u87 87),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R (R (R u42 Z2159 42) u44 44) u46 46),(R Z5659 u96 96),(R (R (R u42 Z2159 42) u44 44) u46 46),(R (R (R u42 Z2159 42) u44 44) u46 46)⟩,⟨(R u127 Z3164 127),Z6818,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4140,(R (R Z7674 u46 46) u110 110),(R u15 Z315 15)⟩,⟨Z1357,(R Z4961 u87 87),Z1357,Z1357⟩,⟨(R u49 Z2518 49),(R Z5815 u120 120),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3325,Z6961,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z556 79),Z4438,Z7784,(R u79 Z556 79)⟩,⟨(R u90 Z1545 90),(R Z5117 u100 100),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2706 49),(R Z6186 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3572,(R (R Z7078 u46 46) u110 110),Z3572,Z3572⟩⟩,⟨⟨Z708,Z4604,Z708,Z708⟩,⟨Z1893,(R (R Z5465 u87 87) u100 100),Z1893,Z1893⟩,⟨(R u113 Z2956 113),(R (R Z6659 u46 46) u110 110),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3758,(R Z7245 u82 82),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3817,(R (R Z7282 u82 82) u122 122),(R u1 Z18 1)⟩,⟨(R u79 Z745 79),Z4692,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1946 u40 40) u46 46),(R Z5497 u87 87),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u127 Z3045 127),Z6713,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u84 Z181 84),(R Z4018 u72 72),(R (R Z7483 u46 46) u110 110),(R u84 Z181 84)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R (R Z4849 u72 72) u96 96) u100 100),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2274,(R (R Z5709 u96 96) u100 100),Z2274,Z2274⟩,⟨(R (R Z3229 u110 110) u122 122),Z6846,(R (R Z3229 u110 110) u122 122),(R (R Z3229 u110 110) u122 122)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4320 u87 87),(R Z7700 u44 44),(R u1 Z426 1)⟩,⟨(R u90 (R u84 Z1422 84) 90),Z5000,(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R u49 Z2543 49),(R Z5962 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3432,(R Z6991 u122 122),Z3432,Z3432⟩⟩,⟨⟨Z604,Z4506,(R (R (R Z7833 u44 44) u46 46) u110 110),Z604⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5154 u100 100) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2775 u22 22),(R Z6346 u122 122),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3632,(R Z7147 u44 44),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z35,Z3864,Z7343,Z35⟩,⟨(R u15 Z766 15),Z4730,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z2006 104),(R (R Z5598 u96 96) u100 100),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R Z3094 u44 44),(R (R Z6744 u46 46) u110 110),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4064 u87 87),(R (R (R Z7623 u44 44) u46 46) u110 110),(R u65 Z238 65)⟩,⟨Z1251,(R Z4874 u72 72),Z1251,Z1251⟩,⟨Z2340,(R (R Z5740 u96 96) u120 120),Z2340,Z2340⟩,⟨(R u127 Z3257 127),(R Z6875 u44 44),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z470,(R Z4336 u87 87),Z7733,Z470⟩,⟨Z1470,Z5024,Z1470,Z1470⟩,⟨(R u49 Z2598 49),Z6042,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3488,(R (R Z7023 u46 46) u110 110),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z622 15),(R Z4538 u96 96),(R Z7852 u122 122),(R u15 Z622 15)⟩,⟨Z1765,(R (R Z5432 u87 87) u96 96),Z1765,Z1765⟩,⟨(R u63 Z2820 63),Z6486,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3670,(R Z7177 u82 82),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3886,Z7374,(R u65 Z70 65)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R Z4753 u72 72) u87 87),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z2109,(R Z5622 u120 120),Z2109,Z2109⟩,⟨(R u63 Z3126 63),Z6782,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z282,Z4100,(R Z7647 u44 44),Z282⟩,⟨(R u90 Z1326 90),(R Z4911 u100 100),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),(R Z5767 u100 100),(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨Z3290,(R Z6909 u82 82),Z3290,Z3290⟩⟩,⟨⟨(R u15 Z519 15),(R Z4363 u87 87),(R (R Z7762 u44 44) u122 122),(R u15 Z519 15)⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5090 u87 87),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨Z2658,Z6118,Z2658,Z2658⟩,⟨Z3524,(R Z7050 u82 82),Z3524,Z3524⟩⟩,⟨⟨Z677,(R Z4572 u100 100),Z677,Z677⟩,⟨Z1822,(R Z5452 u87 87),Z1822,Z1822⟩,⟨(R u49 Z2914 49),(R Z6566 u122 122),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3718,(R Z7227 u82 82),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3975 u72 72),Z7444,(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z4809 u72 72) u87 87),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z2211 u44 44),(R Z5663 u100 100),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3177,Z6826,Z3177,Z3177⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4150 u100 100),(R Z7679 u44 44),(R (R Z349 u72 72) u87 87)⟩,⟨Z1381,(R Z4965 u87 87),Z1381,Z1381⟩,⟨(R u113 Z2526 113),(R Z5861 u120 120),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3351,Z6969,Z3351,Z3351⟩⟩,⟨⟨Z567,Z4456,(R Z7789 u44 44),Z567⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5127 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2719 49),(R Z6202 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3585,Z7105,Z3585,Z3585⟩⟩,⟨⟨(R Z719 u110 110),Z4614,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1899,(R (R (R Z5470 u87 87) u100 100) u120 120),Z1899,Z1899⟩,⟨(R u42 Z2968 42),(R (R (R Z6674 u44 44) u46 46) u110 110),(R u42 Z2968 42),(R u42 Z2968 42)⟩,⟨Z3762,(R Z7249 u82 82),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3828,(R (R (R Z7286 u44 44) u82 82) u122 122),(R u65 Z22 65)⟩,⟨(R u79 Z750 79),Z4704,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 Z1954 104),(R Z5501 u87 87),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u127 Z3056 127),Z6722,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4030 u72 72),(R (R Z7584 u46 46) u110 110),(R u1 Z199 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R (R Z4855 u72 72) u96 96),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R (R Z2289 u100 100) u106 106),(R (R (R Z5714 u96 96) u100 100) u120 120),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R u63 Z3237 63),(R (R Z6852 u46 46) u110 110),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4324 u87 87),Z7710,(R u65 Z440 65)⟩,⟨(R u84 Z1429 84),(R Z5004 u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2547 49),Z5986,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3437,(R (R Z6997 u46 46) u110 110),Z3437,Z3437⟩⟩,⟨⟨Z609,(R (R Z4513 u96 96) u100 100),(R (R Z7838 u46 46) u110 110),Z609⟩,⟨Z1712,(R Z5162 u120 120),Z1712,Z1712⟩,⟨(R Z2779 u22 22),(R (R Z6434 u46 46) u110 110),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3641,(R (R Z7159 u46 46) u110 110),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3874,(R Z7357 u44 44),(R u1 Z39 1)⟩,⟨(R u79 Z788 79),(R Z4738 u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z2013 104),(R Z5604 u96 96),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z3105,(R Z6754 u82 82),Z3105,Z3105⟩⟩,⟨⟨Z249,Z4076,(R (R (R Z7629 u46 46) u110 110) u122 122),Z249⟩,⟨(R Z1260 u26 26),(R Z4894 u72 72),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2344 u110 110),(R (R Z5747 u96 96) u120 120),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3263 127),(R (R Z6879 u46 46) u110 110),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z486,(R Z4348 u87 87),Z7738,Z486⟩,⟨Z1490,Z5028,Z1490,Z1490⟩,⟨(R u113 Z2622 113),Z6066,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3495,(R Z7029 u44 44),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4544 u96 96) u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1787,(R Z5438 u87 87),Z1787,Z1787⟩,⟨(R u127 Z2846 127),Z6502,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3677,(R (R (R Z7184 u46 46) u82 82) u110 110),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3898,(R Z7390 u44 44),(R u1 Z90 1)⟩,⟨Z917,(R Z4759 u72 72),Z917,Z917⟩,⟨(R Z2133 u106 106),Z5646,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3139 63),(R Z6788 u44 44),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u86 Z293 86),(R Z4110 u120 120),(R Z7651 u122 122),(R u86 Z293 86)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u122 122),Z4920,(R (R u90 (R Z1339 u82 82) 90) u122 122),(R (R u90 (R Z1339 u82 82) 90) u122 122)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z5782 u100 100),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R (R Z3316 u96 96) u120 120),(R Z6915 u82 82),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4367 u87 87),Z7766,(R u15 Z531 15)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z5094 u87 87),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R Z2670 u20 20),Z6146,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3540,Z7062,Z3540,Z3540⟩⟩,⟨⟨Z692,(R (R Z4578 u100 100) u120 120),Z692,Z692⟩,⟨(R (R Z1840 u40 40) u44 44),(R (R Z5456 u87 87) u96 96),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u49 Z2926 49),Z6594,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3724,(R (R (R Z7234 u46 46) u82 82) u110 110),Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z148,(R (R Z3990 u72 72) u87 87),Z7455,Z148⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R Z4827 u72 72) u96 96),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2218,(R Z5671 u100 100),Z2218,Z2218⟩,⟨Z3192,Z6830,Z3192,Z3192⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4158,Z7685,(R (R Z376 u24 24) u40 40)⟩,⟨Z1390,Z4982,Z1390,Z1390⟩,⟨(R u113 Z2530 113),(R Z5870 u120 120),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3375,Z6976,Z3375,Z3375⟩⟩,⟨⟨Z582,Z4466,(R (R (R Z7793 u46 46) u110 110) u122 122),Z582⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5135 u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2738 113),(R Z6222 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3594,(R Z7117 u122 122),Z3594,Z3594⟩⟩,⟨⟨(R Z723 u110 110),Z4628,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1906,(R Z5475 u87 87),Z1906,Z1906⟩,⟨(R u42 Z2982 42),(R (R Z6686 u44 44) u122 122),(R u42 Z2982 42),(R u42 Z2982 42)⟩,⟨Z3767,(R Z7254 u82 82),Z3767,Z3767⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3794,(R Z7262 u82 82),(R u1 Z4 1)⟩,⟨(R u15 Z732 15),Z4646,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1923,(R Z5480 u87 87),Z1923,Z1923⟩,⟨(R u63 Z3024 63),(R (R (R Z6698 u46 46) u110 110) u122 122),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z159,(R Z4002 u72 72),(R (R Z7464 u46 46) u110 110),Z159⟩,⟨(R Z1046 u22 22),(R Z4837 u72 72),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2230,(R Z5684 u120 120),Z2230,Z2230⟩,⟨(R Z3202 u46 46),(R Z6838 u122 122),(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4178 u120 120),Z7691,(R u1 Z408 1)⟩,⟨Z1401,(R Z4988 u120 120),Z1401,Z1401⟩,⟨(R u113 Z2535 113),Z5919,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3394,(R Z6981 u122 122),Z3394,Z3394⟩⟩,⟨⟨(R Z591 u44 44),Z4480,(R Z7807 u122 122),(R Z591 u44 44)⟩,⟨(R Z1630 u24 24),(R Z5142 u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2750,Z6298,Z2750,Z2750⟩,⟨Z3614,Z7134,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3847,(R (R Z7291 u82 82) u122 122),(R u65 Z27 65)⟩,⟨(R u15 Z759 15),Z4718,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1975 u110 110),(R (R Z5506 u87 87) u120 120),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3068,Z6729,Z3068,Z3068⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4040 u72 72) u120 120),Z7599,(R u1 Z213 1)⟩,⟨(R Z1150 u24 24),(R (R Z4860 u72 72) u100 100),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R Z2294 u100 100) u106 106),(R Z5721 u96 96),(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨(R u127 Z3248 127),Z6861,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4329 u87 87) u100 100),(R Z7724 u44 44),(R u65 Z450 65)⟩,⟨(R u84 Z1440 84),(R Z5011 u96 96),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2568 113),(R (R Z6014 u46 46) u110 110),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3458,(R (R Z7005 u46 46) u110 110),Z3458,Z3458⟩⟩,⟨⟨Z615,(R Z4520 u96 96),(R (R (R (R Z7845 u44 44) u46 46) u110 110) u122 122),Z615⟩,⟨Z1735,Z5182,Z1735,Z1735⟩,⟨(R u86 Z2799 86),Z6462,(R u86 Z2799 86),(R u86 Z2799 86)⟩,⟨Z3652,(R (R Z7166 u44 44) u122 122),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,Z7364,(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4743 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u104 (R (R Z2081 u72 72) u100 100) 104) u120 120),(R Z5611 u100 100),(R (R u104 (R (R Z2081 u72 72) u100 100) 104) u120 120),(R (R u104 (R (R Z2081 u72 72) u100 100) 104) u120 120)⟩,⟨(R Z3119 u122 122),(R Z6761 u82 82),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4084 u100 100),Z7637,(R Z268 u22 22)⟩,⟨(R u90 Z1267 90),(R (R Z4901 u72 72) u120 120),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5752 u96 96),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3268 63),(R Z6884 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4355 u87 87),(R Z7754 u44 44),(R u90 Z499 90)⟩,⟨Z1497,(R Z5051 u120 120),Z1497,Z1497⟩,⟨(R u113 Z2634 113),(R (R Z6087 u46 46) u110 110),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3503,Z7034,Z3503,Z3503⟩⟩,⟨⟨(R u79 Z657 79),(R Z4550 u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1809,(R (R Z5443 u87 87) u96 96),Z1809,Z1809⟩,⟨(R Z2880 u40 40),Z6534,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3686,(R Z7194 u82 82),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3954,(R Z7396 u122 122),(R u65 Z116 65)⟩,⟨(R Z941 u20 20),(R (R Z4801 u72 72) u87 87),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u42 Z2146 42),(R (R Z5653 u96 96) u100 100),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u127 Z3154 127),Z6810,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4120,Z7658,(R u15 Z308 15)⟩,⟨Z1350,(R Z4957 u87 87),Z1350,Z1350⟩,⟨(R u49 Z2511 49),(R (R Z5787 u100 100) u120 120),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3321,(R Z6941 u44 44),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z550 79),(R Z4428 u96 96),(R Z7775 u122 122),(R u79 Z550 79)⟩,⟨Z1536,(R Z5100 u87 87),Z1536,Z1536⟩,⟨Z2700,(R Z6166 u122 122),Z2700,Z2700⟩,⟨Z3557,Z7072,Z3557,Z3557⟩⟩,⟨⟨(R Z697 u46 46),(R Z4588 u100 100),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1874,(R (R Z5462 u87 87) u96 96),Z1874,Z1874⟩,⟨(R u113 Z2952 113),Z6622,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3739,(R Z7240 u82 82),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3810,(R Z7270 u82 82),(R u1 Z12 1)⟩,⟨(R u79 Z742 79),(R Z4682 u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1934,(R Z5487 u87 87),Z1934,Z1934⟩,⟨(R u63 Z3035 63),(R Z6706 u122 122),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R Z166 u20 20),(R (R Z4012 u72 72) u100 100),(R (R (R Z7479 u44 44) u46 46) u110 110),(R Z166 u20 20)⟩,⟨(R u86 Z1059 86),(R Z4845 u72 72),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2238,(R Z5706 u120 120),Z2238,Z2238⟩,⟨(R (R Z3226 u110 110) u122 122),(R Z6843 u44 44),(R (R Z3226 u110 110) u122 122),(R (R Z3226 u110 110) u122 122)⟩⟩,⟨⟨(R u1 Z420 1),Z4188,Z7695,(R u1 Z420 1)⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z4992 u100 100),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u113 Z2540 113),(R Z5951 u122 122),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3403,(R (R Z6988 u46 46) u110 110),Z3403,Z3403⟩⟩,⟨⟨Z601,Z4500,(R (R Z7813 u46 46) u110 110),Z601⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5147 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2764,(R (R Z6335 u46 46) u110 110),Z2764,Z2764⟩,⟨Z3618,(R (R Z7141 u46 46) u110 110),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3860,(R (R Z7328 u46 46) u110 110),(R u65 Z31 65)⟩,⟨(R u15 Z763 15),(R Z4726 u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2002 u40 40),(R Z5588 u100 100),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3082,Z6740,Z3082,Z3082⟩⟩,⟨⟨(R u65 Z232 65),(R Z4048 u72 72),(R (R Z7608 u46 46) u110 110),(R u65 Z232 65)⟩,⟨Z1235,(R Z4870 u72 72),Z1235,Z1235⟩,⟨(R Z2319 u46 46),(R (R Z5729 u96 96) u120 120),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u127 Z3253 127),Z6872,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z460,(R Z4333 u87 87),(R (R Z7728 u46 46) u110 110),Z460⟩,⟨Z1457,(R Z5019 u100 100),Z1457,Z1457⟩,⟨Z2594,(R Z6026 u122 122),Z2594,Z2594⟩,⟨Z3464,(R Z7011 u44 44),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z619 15),(R Z4532 u96 96),(R (R Z7849 u46 46) u110 110),(R u15 Z619 15)⟩,⟨(R Z1761 u100 100),(R Z5191 u120 120),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u63 Z2811 63),(R (R Z6478 u46 46) u110 110),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3658,Z7170,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3883,(R Z7369 u122 122),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4748 u72 72) u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u42 Z2087 42),(R Z5616 u100 100),(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R Z3123 u122 122),Z6773,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R Z272 u22 22),Z4088,(R Z7642 u122 122),(R Z272 u22 22)⟩,⟨(R u90 Z1315 90),Z4908,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5759 u100 100),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3272 63),Z6899,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4359 u87 87) u120 120),(R (R (R Z7759 u44 44) u46 46) u110 110),(R u15 Z513 15)⟩,⟨Z1504,(R Z5055 u120 120),Z1504,Z1504⟩,⟨Z2647,(R Z6098 u122 122),Z2647,Z2647⟩,⟨Z3519,(R Z7047 u82 82),Z3519,Z3519⟩⟩,⟨⟨Z669,(R Z4556 u100 100),Z669,Z669⟩,⟨(R Z1814 u100 100),(R Z5448 u87 87),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6558,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3710,(R Z7221 u82 82),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3971,Z7424,(R u65 Z127 65)⟩,⟨(R Z969 u87 87),(R (R Z4805 u72 72) u87 87),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R (R (R u42 Z2162 42) u44 44) u46 46),(R (R Z5660 u96 96) u120 120),(R (R (R u42 Z2162 42) u44 44) u46 46),(R (R (R u42 Z2162 42) u44 44) u46 46)⟩,⟨(R u127 Z3165 127),Z6819,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4144,Z7676,(R u15 Z320 15)⟩,⟨Z1361,(R Z4962 u87 87),Z1361,Z1361⟩,⟨(R u49 Z2519 49),Z5816,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3326,Z6962,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z557 79),Z4440,Z7785,(R u79 Z557 79)⟩,⟨(R u86 Z1546 86),Z5118,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2707 49),(R Z6190 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3575,Z7080,Z3575,Z3575⟩⟩,⟨⟨Z709,Z4608,Z709,Z709⟩,⟨Z1894,(R (R Z5467 u87 87) u100 100),Z1894,Z1894⟩,⟨(R u113 Z2958 113),Z6662,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3759,(R Z7246 u82 82),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R (R (R (R Z7283 u44 44) u46 46) u82 82) u110 110),(R u65 Z19 65)⟩,⟨(R u79 Z747 79),Z4696,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1950 u40 40) u46 46),(R Z5498 u87 87),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u127 Z3049 127),(R Z6714 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),(R Z4020 u72 72),(R (R (R Z7485 u46 46) u110 110) u122 122),(R (R Z189 u72 72) u100 100)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z4850 u72 72) u96 96),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2275,(R (R Z5711 u96 96) u100 100),Z2275,Z2275⟩,⟨(R u63 Z3232 63),(R Z6847 u122 122),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z429,(R Z4321 u87 87),(R (R Z7701 u46 46) u110 110),Z429⟩,⟨(R u90 Z1423 90),Z5001,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u49 Z2544 49),Z5970,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3433,Z6992,Z3433,Z3433⟩⟩,⟨⟨Z605,Z4508,(R Z7835 u44 44),Z605⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5155 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2776 u22 22),Z6410,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3633,(R (R Z7148 u46 46) u110 110),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,Z7353,(R u1 Z36 1)⟩,⟨(R u15 Z767 15),Z4732,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z2007 104),(R Z5599 u96 96),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z3095 u44 44),Z6745,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u65 Z239 65),Z4070,(R Z7625 u44 44),(R u65 Z239 65)⟩,⟨(R Z1256 u26 26),(R Z4875 u72 72),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2341,(R Z5741 u96 96),Z2341,Z2341⟩,⟨(R u127 Z3259 127),(R Z6876 u44 44),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u42 Z472 42),(R Z4337 u87 87),Z7735,(R u42 Z472 42)⟩,⟨Z1471,Z5025,Z1471,Z1471⟩,⟨(R u49 Z2609 49),Z6050,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3489,(R Z7026 u122 122),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z630 15),(R Z4540 u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1770,(R (R Z5433 u87 87) u100 100),Z1770,Z1770⟩,⟨(R u63 Z2821 63),(R Z6490 u122 122),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3671,(R Z7178 u82 82),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3889,(R Z7387 u122 122),(R Z87 u82 82)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z4756 u72 72),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2121,Z5623,Z2121,Z2121⟩,⟨(R u63 Z3127 63),Z6783,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u86 Z283 86),Z4104,(R (R Z7648 u46 46) u110 110),(R u86 Z283 86)⟩,⟨(R u90 (R Z1335 u82 82) 90),Z4912,(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R Z5776 u100 100) u120 120),(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,⟨(R u127 Z3291 127),(R (R Z6912 u44 44) u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4364 u87 87),(R (R Z7763 u46 46) u110 110),(R u15 Z524 15)⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R Z5091 u87 87) u96 96),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2659,Z6130,Z2659,Z2659⟩,⟨Z3525,(R Z7051 u82 82),Z3525,Z3525⟩⟩,⟨⟨Z679,(R Z4574 u100 100),Z679,Z679⟩,⟨Z1828,(R Z5453 u87 87),Z1828,Z1828⟩,⟨(R u49 Z2917 49),Z6578,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3719,(R Z7228 u82 82),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z139,(R Z3976 u72 72),(R (R Z7449 u46 46) u110 110),Z139⟩,⟨(R u84 Z1004 84),(R (R (R Z4810 u72 72) u87 87) u120 120),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z2212 u44 44),(R Z5668 u100 100),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3182,Z6827,Z3182,Z3182⟩⟩,⟨⟨Z354,(R Z4152 u100 100),(R (R Z7682 u46 46) u110 110),Z354⟩,⟨Z1382,Z4979,Z1382,Z1382⟩,⟨(R u113 Z2527 113),(R Z5867 u120 120),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3352,Z6971,Z3352,Z3352⟩⟩,⟨⟨Z573,(R Z4458 u120 120),(R (R Z7790 u44 44) u122 122),Z573⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5128 u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2727 113),(R Z6210 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3587,Z7108,Z3587,Z3587⟩⟩,⟨⟨(R Z720 u110 110),Z4616,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1900,(R (R Z5471 u87 87) u100 100),Z1900,Z1900⟩,⟨(R u42 Z2971 42),(R (R (R Z6675 u44 44) u46 46) u110 110),(R u42 Z2971 42),(R u42 Z2971 42)⟩,⟨Z3763,(R Z7251 u82 82),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3829,(R (R (R Z7287 u46 46) u82 82) u110 110),(R u65 Z23 65)⟩,⟨(R u79 Z751 79),Z4708,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1960,(R Z5502 u87 87),Z1960,Z1960⟩,⟨(R u127 Z3057 127),Z6723,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4032 u72 72),Z7585,(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R (R Z4856 u72 72) u96 96) u120 120),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R (R Z2290 u100 100) u106 106),(R (R Z5715 u96 96) u100 100),(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,⟨(R u63 Z3238 63),Z6854,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4325 u87 87) u96 96),(R Z7718 u44 44),(R u65 Z441 65)⟩,⟨Z1430,(R Z5007 u96 96),Z1430,Z1430⟩,⟨(R u49 Z2548 49),Z5990,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3451,Z6998,Z3451,Z3451⟩⟩,⟨⟨Z610,(R (R Z4514 u96 96) u100 100),(R (R (R Z7839 u46 46) u110 110) u122 122),Z610⟩,⟨(R u42 Z1723 42),Z5163,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u86 Z2788 86),Z6438,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3642,Z7160,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,(R (R Z7358 u46 46) u110 110),(R u1 Z40 1)⟩,⟨(R u79 Z791 79),(R Z4739 u72 72),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2015,(R (R Z5605 u96 96) u120 120),Z2015,Z2015⟩,⟨Z3107,(R Z6755 u82 82),Z3107,Z3107⟩⟩,⟨⟨Z251,(R Z4077 u96 96),Z7630,Z251⟩,⟨Z1261,(R Z4896 u72 72),Z1261,Z1261⟩,⟨(R Z2345 u110 110),(R Z5748 u96 96),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3264,(R (R (R Z6880 u46 46) u110 110) u122 122),Z3264,Z3264⟩⟩,⟨⟨(R u90 Z488 90),(R Z4350 u87 87),Z7739,(R u90 Z488 90)⟩,⟨Z1491,(R Z5033 u120 120),Z1491,Z1491⟩,⟨(R u113 Z2623 113),Z6070,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3496,(R (R Z7030 u44 44) u122 122),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z646 79),(R Z4545 u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1788,(R Z5439 u87 87),Z1788,Z1788⟩,⟨(R u127 Z2849 127),(R (R Z6518 u46 46) u110 110),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3680,(R Z7186 u82 82),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3934 u100 100),(R (R Z7391 u44 44) u122 122),(R u1 Z91 1)⟩,⟨Z934,(R Z4764 u72 72),Z934,Z934⟩,⟨(R Z2134 u106 106),Z5648,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3140 63),(R (R Z6789 u46 46) u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4112 u120 120),Z7654,(R Z295 u72 72)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u122 122),(R Z4953 u87 87),(R (R u90 (R Z1340 u82 82) 90) u122 122),(R (R u90 (R Z1340 u82 82) 90) u122 122)⟩,⟨(R u104 Z2497 104),(R (R Z5783 u100 100) u120 120),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3317,(R (R Z6916 u82 82) u122 122),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z539 79),(R Z4368 u87 87),(R Z7767 u122 122),(R u79 Z539 79)⟩,⟨(R u90 Z1532 90),(R Z5096 u87 87),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R Z2671 u20 20),(R (R Z6154 u46 46) u110 110),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3542,(R Z7063 u44 44),Z3542,Z3542⟩⟩,⟨⟨(R Z693 u46 46),(R (R Z4579 u100 100) u120 120),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z5458 u87 87) u96 96),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u49 Z2927 49),(R Z6598 u122 122),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3733,(R Z7235 u82 82),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z150,(R (R Z3991 u72 72) u87 87),(R (R Z7457 u46 46) u110 110),Z150⟩,⟨(R u84 (R Z1020 u82 82) 84),(R (R Z4828 u72 72) u100 100),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z2219,Z5676,Z2219,Z2219⟩,⟨Z3195,Z6833,Z3195,Z3195⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4160,(R Z7686 u122 122),(R (R Z377 u24 24) u40 40)⟩,⟨Z1392,Z4983,Z1392,Z1392⟩,⟨(R u113 Z2531 113),(R Z5872 u120 120),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3378,(R Z6977 u44 44),Z3378,Z3378⟩⟩,⟨⟨(R Z587 u44 44),Z4468,Z7794,(R Z587 u44 44)⟩,⟨Z1618,Z5136,Z1618,Z1618⟩,⟨(R u113 Z2739 113),(R Z6225 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3595,(R (R Z7124 u46 46) u110 110),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z726 15),Z4632,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1911,(R Z5476 u87 87),Z1911,Z1911⟩,⟨(R Z2987 u26 26),(R (R Z6690 u46 46) u110 110),(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3769,(R Z7255 u82 82),Z3769,Z3769⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3795,(R (R Z7264 u82 82) u122 122),(R u1 Z5 1)⟩,⟨(R u15 Z734 15),Z4648,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1924,(R Z5484 u87 87),Z1924,Z1924⟩,⟨(R u63 Z3025 63),(R (R (R Z6699 u46 46) u110 110) u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z162 u20 20),(R Z4004 u72 72),Z7465,(R Z162 u20 20)⟩,⟨(R Z1048 u22 22),(R (R Z4838 u72 72) u96 96),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2235,(R Z5702 u120 120),Z2235,Z2235⟩,⟨(R Z3203 u46 46),Z6839,(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4180 u120 120),(R Z7692 u44 44),(R u1 Z411 1)⟩,⟨Z1404,Z4989,Z1404,Z1404⟩,⟨(R u113 Z2536 113),Z5923,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3395,Z6982,Z3395,Z3395⟩⟩,⟨⟨Z593,Z4482,(R (R (R Z7808 u44 44) u46 46) u110 110),Z593⟩,⟨(R Z1631 u24 24),(R Z5144 u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2753,Z6302,Z2753,Z2753⟩,⟨Z3615,Z7135,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3854,(R (R Z7292 u82 82) u122 122),(R u65 Z28 65)⟩,⟨(R u15 Z760 15),Z4720,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1977,(R (R Z5507 u87 87) u120 120),Z1977,Z1977⟩,⟨Z3071,(R Z6731 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z221 65),(R Z4042 u72 72),(R (R Z7601 u46 46) u110 110),(R u65 Z221 65)⟩,⟨(R Z1151 u24 24),(R (R (R Z4865 u72 72) u100 100) u120 120),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2295,(R (R Z5722 u96 96) u120 120),Z2295,Z2295⟩,⟨(R u127 Z3249 127),(R Z6862 u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4330 u87 87) u100 100),(R Z7725 u44 44),(R u65 Z452 65)⟩,⟨Z1447,(R Z5012 u100 100),Z1447,Z1447⟩,⟨(R u113 Z2570 113),(R (R Z6015 u46 46) u110 110),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3460,Z7006,Z3460,Z3460⟩⟩,⟨⟨Z616,(R Z4522 u96 96),(R Z7846 u44 44),Z616⟩,⟨Z1757,Z5188,Z1757,Z1757⟩,⟨(R Z2800 u120 120),Z6470,(R Z2800 u120 120),(R Z2800 u120 120)⟩,⟨Z3653,(R (R Z7167 u46 46) u110 110),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,(R Z7365 u44 44),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4745 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u104 (R (R Z2082 u72 72) u100 100) 104) u120 120),(R Z5613 u100 100),(R (R u104 (R (R Z2082 u72 72) u100 100) 104) u120 120),(R (R u104 (R (R Z2082 u72 72) u100 100) 104) u120 120)⟩,⟨(R Z3120 u122 122),(R Z6762 u82 82),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z269,Z4085,(R Z7638 u44 44),Z269⟩,⟨(R u90 Z1268 90),(R (R Z4902 u72 72) u120 120),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5755 u100 100),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3269 63),Z6891,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4356 u87 87),(R (R Z7755 u46 46) u110 110),(R u90 Z502 90)⟩,⟨Z1499,Z5052,Z1499,Z1499⟩,⟨(R u113 Z2635 113),Z6090,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3505,(R Z7035 u122 122),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z658 79),(R Z4551 u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1811,(R (R Z5444 u87 87) u100 100),Z1811,Z1811⟩,⟨(R Z2881 u24 24),Z6546,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3688,(R (R Z7197 u44 44) u82 82),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3958,(R Z7397 u122 122),(R u65 Z117 65)⟩,⟨(R u84 Z951 84),(R (R (R Z4802 u72 72) u87 87) u96 96),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u42 Z2156 42),(R Z5654 u96 96),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u127 Z3162 127),(R (R Z6814 u46 46) u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4130 u87 87),(R Z7659 u122 122),(R u15 Z309 15)⟩,⟨Z1355,(R Z4958 u87 87),Z1355,Z1355⟩,⟨(R u49 Z2514 49),(R Z5788 u100 100),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3323,Z6944,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z551 79),(R Z4432 u100 100),(R Z7782 u44 44),(R u79 Z551 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z5101 u87 87),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u49 Z2701 49),(R Z6174 u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3559,Z7076,Z3559,Z3559⟩⟩,⟨⟨Z702,Z4592,Z702,Z702⟩,⟨Z1875,(R (R Z5463 u87 87) u96 96),Z1875,Z1875⟩,⟨(R u113 Z2953 113),(R Z6626 u122 122),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3741,(R (R Z7243 u44 44) u82 82),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3813,(R (R Z7278 u44 44) u82 82),(R u1 Z14 1)⟩,⟨(R u79 Z743 79),(R Z4684 u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1943,(R Z5495 u87 87),Z1943,Z1943⟩,⟨(R u63 Z3036 63),(R Z6707 u122 122),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z167 u20 20),(R Z4014 u72 72),(R Z7480 u44 44),(R Z167 u20 20)⟩,⟨(R Z1075 u87 87),(R (R Z4846 u72 72) u120 120),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2240,Z5707,Z2240,Z2240⟩,⟨(R Z3227 u110 110),(R (R Z6844 u46 46) u110 110),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4317 u87 87),(R Z7696 u122 122),(R u1 Z423 1)⟩,⟨(R (R Z1418 u20 20) u26 26),Z4993,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2541,Z5954,Z2541,Z2541⟩,⟨Z3417,Z6989,Z3417,Z3417⟩⟩,⟨⟨Z602,(R Z4502 u120 120),(R (R (R Z7814 u46 46) u110 110) u122 122),Z602⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5148 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2765,Z6338,Z2765,Z2765⟩,⟨Z3619,Z7142,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,Z7330,(R u65 Z32 65)⟩,⟨(R u15 Z764 15),(R Z4727 u120 120),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2003,Z5589,Z2003,Z2003⟩,⟨Z3086,Z6742,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z233 65),Z4052,Z7620,(R u65 Z233 65)⟩,⟨Z1247,(R Z4871 u72 72),Z1247,Z1247⟩,⟨Z2338,(R Z5730 u96 96),Z2338,Z2338⟩,⟨(R u127 Z3254 127),(R Z6873 u122 122),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u42 Z463 42),(R Z4334 u87 87),(R (R (R Z7729 u46 46) u110 110) u122 122),(R u42 Z463 42)⟩,⟨Z1464,(R Z5020 u100 100),Z1464,Z1464⟩,⟨(R u49 Z2596 49),Z6030,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3465,(R (R Z7012 u46 46) u110 110),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z620 15),(R Z4534 u96 96),(R (R (R Z7850 u46 46) u110 110) u122 122),(R u15 Z620 15)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5192,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u63 Z2814 63),(R (R Z6479 u46 46) u110 110),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3661,(R Z7172 u122 122),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3884,(R Z7372 u44 44),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4749 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u42 Z2089 42),Z5619,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨Z3124,(R (R Z6775 u46 46) u110 110),Z3124,Z3124⟩⟩,⟨⟨(R Z273 u22 22),Z4092,Z7643,(R Z273 u22 22)⟩,⟨(R u90 Z1317 90),Z4909,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5760 u100 100),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3273 63),(R Z6905 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4360 u87 87) u120 120),(R Z7760 u44 44),(R u15 Z517 15)⟩,⟨Z1510,Z5056,Z1510,Z1510⟩,⟨Z2652,(R Z6102 u82 82),Z2652,Z2652⟩,⟨Z3521,(R (R Z7048 u44 44) u82 82),Z3521,Z3521⟩⟩,⟨⟨Z671,(R Z4560 u100 100),Z671,Z671⟩,⟨(R Z1815 u100 100),(R Z5450 u87 87),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6561,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3713,(R (R Z7222 u44 44) u82 82),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3973 u72 72),(R (R Z7430 u46 46) u110 110),(R u65 Z128 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z4807 u72 72) u87 87),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2189,(R Z5661 u96 96),Z2189,Z2189⟩,⟨(R u127 Z3166 127),Z6820,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4146 u96 96),(R Z7677 u122 122),(R u79 Z341 79)⟩,⟨Z1364,(R (R Z4963 u87 87) u120 120),Z1364,Z1364⟩,⟨(R u49 Z2524 49),Z5824,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3327,(R Z6966 u44 44),Z3327,Z3327⟩⟩,⟨⟨Z562,Z4448,(R (R (R Z7787 u44 44) u46 46) u110 110),Z562⟩,⟨Z1553,(R Z5124 u120 120),Z1553,Z1553⟩,⟨(R u49 Z2717 49),(R Z6194 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3577,(R (R Z7103 u46 46) u110 110),Z3577,Z3577⟩⟩,⟨⟨Z714,(R Z4610 u120 120),Z714,Z714⟩,⟨Z1896,(R (R Z5468 u87 87) u100 100),Z1896,Z1896⟩,⟨(R Z2961 u122 122),Z6666,(R Z2961 u122 122),(R Z2961 u122 122)⟩,⟨Z3760,(R (R Z7247 u82 82) u122 122),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3826,(R (R Z7284 u44 44) u82 82),(R u65 Z20 65)⟩,⟨(R u79 Z748 79),(R Z4698 u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z1951 104),(R Z5499 u87 87),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u127 Z3050 127),Z6718,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z194,(R Z4026 u72 72),(R Z7487 u122 122),Z194⟩,⟨(R u86 Z1112 86),(R (R Z4853 u72 72) u96 96),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2278,(R (R Z5712 u96 96) u100 100),Z2278,Z2278⟩,⟨(R u63 Z3233 63),Z6850,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4322 u87 87),Z7702,(R u65 Z434 65)⟩,⟨(R u90 Z1424 90),(R (R Z5002 u96 96) u100 100),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u49 Z2545 49),Z5978,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3434,Z6993,Z3434,Z3434⟩⟩,⟨⟨Z606,Z4510,(R (R Z7836 u44 44) u122 122),Z606⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5156 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2777 u22 22),Z6414,(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3635,Z7150,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3868,Z7354,(R u1 Z37 1)⟩,⟨(R u15 Z768 15),(R Z4733 u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 Z2009 104),(R Z5600 u96 96),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z3096 u44 44),(R Z6752 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z244,Z4072,(R (R Z7627 u46 46) u110 110),Z244⟩,⟨(R Z1257 u26 26),(R Z4881 u72 72),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R Z2342 u110 110),(R Z5742 u96 96),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3260 127),(R (R Z6877 u44 44) u122 122),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u42 Z474 42),(R Z4339 u87 87),(R Z7736 u44 44),(R u42 Z474 42)⟩,⟨Z1473,(R Z5026 u120 120),Z1473,Z1473⟩,⟨(R u49 Z2610 49),Z6054,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3491,(R (R (R Z7027 u44 44) u46 46) u110 110),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4542 u96 96) u120 120),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1773,(R Z5434 u87 87),Z1773,Z1773⟩,⟨(R u63 Z2824 63),Z6494,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3672,(R Z7179 u82 82),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z88,(R Z3894 u72 72),(R (R (R Z7388 u44 44) u46 46) u110 110),Z88⟩,⟨(R (R Z888 u20 20) u26 26),(R (R Z4757 u72 72) u96 96),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R Z2130 u106 106),Z5630,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3128 63),Z6784,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u86 Z290 86),Z4106,Z7649,(R u86 Z290 86)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u122 122),(R Z4918 u120 120),(R (R u90 (R Z1336 u82 82) 90) u122 122),(R (R u90 (R Z1336 u82 82) 90) u122 122)⟩,⟨(R (R Z2477 u44 44) u46 46),(R Z5778 u100 100),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨(R u127 Z3293 127),(R (R (R Z6913 u46 46) u82 82) u110 110),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4365 u87 87),(R (R Z7764 u46 46) u110 110),(R u15 Z525 15)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5092 u87 87) u100 100),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2664,Z6134,Z2664,Z2664⟩,⟨Z3536,(R (R Z7052 u82 82) u122 122),Z3536,Z3536⟩⟩,⟨⟨Z682,(R Z4576 u100 100),Z682,Z682⟩,⟨Z1834,(R (R (R Z5454 u87 87) u96 96) u100 100),Z1834,Z1834⟩,⟨(R u49 Z2920 49),(R (R Z6586 u46 46) u110 110),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3721,(R Z7229 u82 82),Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z141,(R Z3978 u72 72),Z7450,Z141⟩,⟨(R u88 (R u84 Z1013 84) 88),(R (R Z4811 u72 72) u87 87),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R Z2214 u44 44),(R (R Z5669 u100 100) u120 120),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3186,(R Z6828 u122 122),Z3186,Z3186⟩⟩,⟨⟨Z364,Z4154,(R (R Z7683 u46 46) u110 110),Z364⟩,⟨Z1388,(R Z4980 u96 96),Z1388,Z1388⟩,⟨(R u113 Z2528 113),Z5868,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3357,Z6972,Z3357,Z3357⟩⟩,⟨⟨Z576,(R Z4460 u120 120),(R (R Z7791 u46 46) u110 110),Z576⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5129,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2731 113),(R (R (R Z6218 u46 46) u82 82) u110 110),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3589,Z7112,Z3589,Z3589⟩⟩,⟨⟨(R Z721 u110 110),Z4618,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1901,(R (R Z5472 u87 87) u100 100),Z1901,Z1901⟩,⟨(R u42 Z2977 42),(R Z6678 u44 44),(R u42 Z2977 42),(R u42 Z2977 42)⟩,⟨Z3764,(R (R Z7252 u44 44) u82 82),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3830,(R (R (R Z7288 u46 46) u82 82) u110 110),(R u65 Z24 65)⟩,⟨(R u79 Z752 79),(R Z4710 u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 Z1962 104),(R (R Z5503 u87 87) u120 120),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u127 Z3061 127),(R Z6726 u44 44),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4034 u72 72),(R (R Z7593 u46 46) u110 110),(R u1 Z201 1)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R (R Z4857 u72 72) u96 96),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R Z2291 u106 106),(R (R Z5716 u96 96) u100 100),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u63 Z3241 63),(R Z6855 u122 122),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4326 u87 87) u96 96),(R (R Z7719 u46 46) u110 110),(R u65 Z446 65)⟩,⟨(R u90 (R u84 Z1434 84) 90),(R Z5008 u96 96),(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨(R u49 Z2549 49),Z5994,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3452,Z6999,Z3452,Z3452⟩⟩,⟨⟨Z611,(R (R Z4515 u96 96) u100 100),(R Z7841 u122 122),Z611⟩,⟨(R u42 Z1726 42),Z5164,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u86 Z2789 86),Z6442,(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3644,(R (R (R Z7163 u44 44) u46 46) u110 110),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3876,Z7359,(R u1 Z41 1)⟩,⟨(R (R Z810 u72 72) u96 96),(R (R Z4740 u72 72) u96 96),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z2029,(R Z5606 u96 96),Z2029,Z2029⟩,⟨Z3114,(R Z6758 u82 82),Z3114,Z3114⟩⟩,⟨⟨Z258,(R Z4078 u96 96),Z7633,Z258⟩,⟨(R u90 Z1262 90),(R (R Z4898 u72 72) u120 120),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2347,(R Z5749 u96 96),Z2347,Z2347⟩,⟨(R u63 Z3265 63),Z6881,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4352 u87 87),(R Z7740 u122 122),(R u90 Z491 90)⟩,⟨Z1494,Z5034,Z1494,Z1494⟩,⟨(R u113 Z2624 113),Z6078,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3498,(R (R Z7031 u46 46) u110 110),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z647 79),(R Z4546 u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1789,(R (R Z5440 u87 87) u120 120),Z1789,Z1789⟩,⟨(R (R Z2855 u87 87) u120 120),(R (R Z6519 u46 46) u110 110),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3682,(R Z7190 u82 82),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3938,(R (R Z7392 u46 46) u110 110),(R u1 Z92 1)⟩,⟨Z935,(R Z4766 u72 72),Z935,Z935⟩,⟨Z2135,Z5649,Z2135,Z2135⟩,⟨(R u127 Z3151 127),Z6790,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z300,Z4114,(R Z7655 u44 44),Z300⟩,⟨Z1341,(R Z4954 u87 87),Z1341,Z1341⟩,⟨(R u104 Z2498 104),(R Z5784 u100 100),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3318,(R Z6927 u44 44),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z543 79),Z4422,(R Z7768 u122 122),(R u79 Z543 79)⟩,⟨(R u90 Z1533 90),(R Z5097 u87 87),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u84 Z2682 84),(R (R Z6155 u46 46) u110 110),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3543,(R (R Z7064 u46 46) u110 110),Z3543,Z3543⟩⟩,⟨⟨(R Z694 u46 46),(R (R Z4580 u100 100) u120 120),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R (R Z1844 u40 40) u44 44),(R (R Z5459 u87 87) u96 96),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u49 Z2929 49),(R (R Z6614 u46 46) u110 110),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3735,(R Z7236 u82 82),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z152,(R (R Z3992 u72 72) u87 87),Z7458,Z152⟩,⟨Z1023,(R Z4829 u72 72),Z1023,Z1023⟩,⟨Z2223,(R Z5677 u120 120),Z2223,Z2223⟩,⟨(R Z3198 u46 46),(R Z6834 u44 44),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4168,(R Z7687 u122 122),(R (R Z378 u24 24) u40 40)⟩,⟨Z1393,Z4985,Z1393,Z1393⟩,⟨(R u113 Z2532 113),Z5875,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3380,(R (R Z6978 u46 46) u110 110),Z3380,Z3380⟩⟩,⟨⟨(R Z588 u44 44),(R Z4470 u96 96),(R Z7795 u122 122),(R Z588 u44 44)⟩,⟨(R Z1627 u24 24),(R (R Z5138 u96 96) u100 100),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2743 113),(R Z6226 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3596,Z7128,Z3596,Z3596⟩⟩,⟨⟨(R u15 Z727 15),(R Z4638 u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1913,(R Z5477 u87 87),Z1913,Z1913⟩,⟨Z3018,(R (R Z6691 u46 46) u110 110),Z3018,Z3018⟩,⟨Z3773,(R (R Z7256 u82 82) u122 122),Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3799,(R (R Z7267 u44 44) u82 82),(R u1 Z8 1)⟩,⟨(R u15 Z735 15),Z4676,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1930,(R (R Z5485 u87 87) u120 120),Z1930,Z1930⟩,⟨(R u63 Z3030 63),Z6702,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R Z164 u20 20),(R (R Z4006 u72 72) u96 96),Z7466,(R Z164 u20 20)⟩,⟨(R u86 Z1057 86),(R (R Z4839 u72 72) u100 100),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2236,Z5704,Z2236,Z2236⟩,⟨(R (R Z3224 u110 110) u122 122),Z6840,(R (R Z3224 u110 110) u122 122),(R (R Z3224 u110 110) u122 122)⟩⟩,⟨⟨(R u1 Z414 1),Z4184,(R (R Z7693 u46 46) u110 110),(R u1 Z414 1)⟩,⟨Z1413,Z4990,Z1413,Z1413⟩,⟨(R u113 Z2537 113),Z5931,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3397,Z6984,Z3397,Z3397⟩⟩,⟨⟨Z595,Z4492,(R Z7810 u44 44),Z595⟩,⟨Z1659,(R (R Z5145 u96 96) u120 120),Z1659,Z1659⟩,⟨Z2755,Z6314,Z2755,Z2755⟩,⟨Z3616,Z7137,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3858,Z7297,(R u65 Z29 65)⟩,⟨(R u15 Z761 15),(R Z4722 u120 120),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1989,(R Z5508 u87 87),Z1989,Z1989⟩,⟨Z3073,Z6738,Z3073,Z3073⟩⟩,⟨⟨(R u65 Z225 65),(R Z4044 u72 72),Z7603,(R u65 Z225 65)⟩,⟨(R Z1153 u24 24),(R (R Z4866 u72 72) u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2312,(R Z5723 u96 96),Z2312,Z2312⟩,⟨(R u127 Z3250 127),(R Z6869 u44 44),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z455,(R (R Z4331 u87 87) u100 100),(R (R Z7726 u44 44) u122 122),Z455⟩,⟨Z1452,(R Z5015 u100 100),Z1452,Z1452⟩,⟨(R u113 Z2573 113),Z6018,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3462,Z7007,Z3462,Z3462⟩⟩,⟨⟨Z617,(R Z4524 u96 96),(R (R Z7847 u44 44) u122 122),Z617⟩,⟨(R (R Z1759 u100 100) u106 106),Z5189,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨Z2806,(R Z6474 u44 44),Z2806,Z2806⟩,⟨Z3654,(R (R Z7168 u46 46) u110 110),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R (R Z7366 u46 46) u110 110),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4746 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2083,(R (R Z5614 u100 100) u120 120),Z2083,Z2083⟩,⟨(R Z3121 u122 122),(R (R Z6763 u82 82) u122 122),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R Z270 u22 22),Z4086,(R (R Z7639 u46 46) u110 110),(R Z270 u22 22)⟩,⟨Z1277,(R Z4903 u72 72),Z1277,Z1277⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5757 u100 100),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3270 63),(R Z6896 u44 44),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4357 u87 87) u120 120),Z7756,(R Z507 u106 106)⟩,⟨Z1500,Z5053,Z1500,Z1500⟩,⟨(R u113 Z2636 113),Z6093,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3506,(R Z7036 u122 122),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z659 79),(R Z4552 u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1812 u100 100),(R Z5445 u87 87),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6554 u46 46) u110 110),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3697,(R (R Z7201 u82 82) u122 122),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3963 u120 120),Z7413,(R u65 Z118 65)⟩,⟨(R u84 Z952 84),(R (R (R Z4803 u72 72) u87 87) u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R (R u42 Z2158 42) u44 44) u46 46),(R Z5655 u96 96),(R (R (R u42 Z2158 42) u44 44) u46 46),(R (R (R u42 Z2158 42) u44 44) u46 46)⟩,⟨(R u127 Z3163 127),Z6816,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4132 u87 87),(R (R Z7663 u46 46) u110 110),(R u15 Z314 15)⟩,⟨Z1356,(R Z4960 u87 87),Z1356,Z1356⟩,⟨(R u49 Z2515 49),(R Z5814 u120 120),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3324,(R Z6945 u122 122),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z555 79),Z4436,(R (R Z7783 u46 46) u110 110),(R u79 Z555 79)⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5116 u96 96),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u49 Z2705 49),(R Z6182 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3561,(R Z7077 u44 44),Z3561,Z3561⟩⟩,⟨⟨Z703,Z4600,Z703,Z703⟩,⟨Z1892,(R (R Z5464 u87 87) u100 100),Z1892,Z1892⟩,⟨(R u113 Z2955 113),(R (R Z6658 u46 46) u110 110),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3756,(R (R (R Z7244 u46 46) u82 82) u110 110),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3814,(R (R (R Z7279 u46 46) u82 82) u110 110),(R u1 Z16 1)⟩,⟨(R u79 Z744 79),Z4688,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1945 u40 40) u46 46),(R (R Z5496 u87 87) u120 120),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u63 Z3037 63),(R Z6710 u122 122),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u84 Z175 84),(R Z4016 u72 72),(R Z7481 u44 44),(R u84 Z175 84)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z4848 u72 72),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2241,(R (R Z5708 u96 96) u100 100),Z2241,Z2241⟩,⟨(R (R Z3228 u110 110) u122 122),Z6845,(R (R Z3228 u110 110) u122 122),(R (R Z3228 u110 110) u122 122)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4319 u87 87),Z7699,(R u1 Z424 1)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z4999 u120 120),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u49 Z2542 49),Z5958,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3418,Z6990,Z3418,Z3418⟩⟩,⟨⟨Z603,(R Z4504 u120 120),(R Z7816 u122 122),Z603⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5153 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2767,Z6342,Z2767,Z2767⟩,⟨Z3620,Z7143,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3863,(R (R Z7339 u46 46) u110 110),(R u65 Z34 65)⟩,⟨(R u15 Z765 15),(R Z4728 u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z2004 104),Z5596,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z3092 u44 44),(R Z6743 u44 44),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4062 u87 87),Z7621,(R u65 Z237 65)⟩,⟨Z1248,(R (R Z4873 u72 72) u120 120),Z1248,Z1248⟩,⟨Z2339,(R Z5731 u96 96),Z2339,Z2339⟩,⟨(R u127 Z3256 127),(R (R (R Z6874 u44 44) u46 46) u110 110),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u42 Z466 42),(R Z4335 u87 87),(R Z7731 u122 122),(R u42 Z466 42)⟩,⟨Z1465,Z5023,Z1465,Z1465⟩,⟨(R u49 Z2597 49),(R Z6034 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3467,(R Z7022 u44 44),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z621 15),(R Z4536 u96 96),(R (R (R Z7851 u46 46) u110 110) u122 122),(R u15 Z621 15)⟩,⟨(R Z1763 u106 106),(R Z5431 u87 87),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u63 Z2815 63),Z6482,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3668,(R Z7176 u82 82),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3885,(R (R Z7373 u46 46) u110 110),(R u65 Z68 65)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z4750 u72 72),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z2099,Z5621,Z2099,Z2099⟩,⟨(R u63 Z3125 63),(R Z6778 u122 122),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u86 Z281 86),Z4098,Z7646,(R u86 Z281 86)⟩,⟨(R u90 Z1320 90),(R Z4910 u96 96),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2454,(R (R Z5765 u100 100) u120 120),Z2454,Z2454⟩,⟨(R u63 Z3274 63),(R Z6907 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4361 u87 87),(R Z7761 u44 44),(R u15 Z518 15)⟩,⟨Z1516,(R Z5089 u87 87),Z1516,Z1516⟩,⟨Z2653,Z6110,Z2653,Z2653⟩,⟨Z3522,(R (R (R Z7049 u46 46) u82 82) u110 110),Z3522,Z3522⟩⟩,⟨⟨Z676,(R Z4568 u100 100),Z676,Z676⟩,⟨Z1821,(R (R Z5451 u87 87) u120 120),Z1821,Z1821⟩,⟨Z2912,Z6562,Z2912,Z2912⟩,⟨Z3716,(R (R (R Z7223 u46 46) u82 82) u110 110),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3974 u72 72),(R Z7433 u122 122),(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z4808 u72 72) u87 87),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2209,(R Z5662 u96 96),Z2209,Z2209⟩,⟨Z3175,(R (R Z6825 u46 46) u110 110),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z344 79),(R Z4148 u96 96),(R (R (R Z7678 u44 44) u46 46) u110 110),(R u79 Z344 79)⟩,⟨Z1366,(R Z4964 u87 87),Z1366,Z1366⟩,⟨(R u113 Z2525 113),(R Z5835 u120 120),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3328,(R (R Z6967 u46 46) u110 110),Z3328,Z3328⟩⟩,⟨⟨Z565,Z4452,(R Z7788 u44 44),Z565⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5125,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2718 49),(R Z6198 u82 82),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3582,Z7104,Z3582,Z3582⟩⟩,⟨⟨Z718,(R Z4612 u120 120),Z718,Z718⟩,⟨Z1897,(R (R Z5469 u87 87) u100 100),Z1897,Z1897⟩,⟨Z2966,(R Z6670 u122 122),Z2966,Z2966⟩,⟨Z3761,(R Z7248 u82 82),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3827,(R (R Z7285 u44 44) u82 82),(R u65 Z21 65)⟩,⟨(R u79 Z749 79),(R Z4700 u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 Z1953 104),(R (R Z5500 u87 87) u120 120),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u127 Z3051 127),Z6721,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4028 u72 72),(R Z7488 u122 122),(R u1 Z195 1)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R (R Z4854 u72 72) u96 96),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2287,(R (R Z5713 u96 96) u100 100),Z2287,Z2287⟩,⟨(R u63 Z3234 63),(R Z6851 u44 44),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4323 u87 87),(R (R Z7708 u46 46) u110 110),(R u65 Z437 65)⟩,⟨(R u84 Z1428 84),(R Z5003 u96 96),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u49 Z2546 49),Z5982,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3436,(R Z6996 u44 44),Z3436,Z3436⟩⟩,⟨⟨Z607,Z4512,(R (R Z7837 u46 46) u110 110),Z607⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5161,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2778 u22 22),Z6426,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3639,(R Z7158 u44 44),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3873,Z7356,(R u1 Z38 1)⟩,⟨(R u79 Z785 79),(R (R Z4736 u72 72) u87 87),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 Z2010 104),(R Z5603 u96 96),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z3097 u44 44),(R Z6753 u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z247,Z4074,(R (R Z7628 u46 46) u110 110),Z247⟩,⟨(R Z1259 u26 26),(R Z4890 u72 72),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2343 u110 110),(R Z5745 u96 96),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3261 127),(R (R Z6878 u46 46) u110 110),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4340 u87 87),(R (R Z7737 u46 46) u110 110),(R Z480 u26 26)⟩,⟨Z1482,Z5027,Z1482,Z1482⟩,⟨(R u113 Z2621 113),Z6062,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3493,(R Z7028 u44 44),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4543 u96 96) u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1774,(R Z5437 u87 87),Z1774,Z1774⟩,⟨(R u63 Z2826 63),Z6498,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3674,(R (R Z7183 u44 44) u82 82),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3895 u72 72),(R Z7389 u44 44),(R u1 Z89 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z4758 u72 72) u100 100),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z2131 u106 106),Z5645,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3137 63),Z6785,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z291,Z4108,Z7650,Z291⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u122 122),Z4919,(R (R u90 (R Z1338 u82 82) 90) u122 122),(R (R u90 (R Z1338 u82 82) 90) u122 122)⟩,⟨(R (R Z2478 u40 40) u46 46),(R (R Z5780 u100 100) u120 120),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u127 Z3296 127),(R Z6914 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4366 u87 87),(R (R (R Z7765 u46 46) u110 110) u122 122),(R u15 Z529 15)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5093 u87 87),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R Z2669 u20 20),Z6138,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3538,Z7058,Z3538,Z3538⟩⟩,⟨⟨Z688,(R (R Z4577 u100 100) u120 120),Z688,Z688⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R Z5455 u87 87) u96 96),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u49 Z2921 49),(R (R Z6587 u46 46) u110 110),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3722,(R (R Z7233 u44 44) u82 82),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z146,(R Z3980 u72 72),(R Z7452 u122 122),Z146⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R Z4812 u72 72) u87 87),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2217,(R Z5670 u100 100),Z2217,Z2217⟩,⟨Z3188,Z6829,Z3188,Z3188⟩⟩,⟨⟨(R Z375 u40 40),Z4156,(R (R (R Z7684 u46 46) u110 110) u122 122),(R Z375 u40 40)⟩,⟨Z1389,(R Z4981 u100 100),Z1389,Z1389⟩,⟨(R u113 Z2529 113),(R Z5869 u120 120),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3372,Z6973,Z3372,Z3372⟩⟩,⟨⟨Z579,Z4464,(R (R Z7792 u46 46) u110 110),Z579⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5134,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2732 113),(R (R (R Z6219 u46 46) u82 82) u110 110),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3591,(R (R Z7114 u46 46) u110 110),Z3591,Z3591⟩⟩,⟨⟨(R Z722 u110 110),Z4620,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1905,(R Z5473 u87 87),Z1905,Z1905⟩,⟨(R u42 Z2979 42),(R Z6681 u44 44),(R u42 Z2979 42),(R u42 Z2979 42)⟩,⟨Z3765,(R (R (R Z7253 u46 46) u82 82) u110 110),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3831,(R (R (R (R Z7289 u46 46) u82 82) u110 110) u122 122),(R u65 Z25 65)⟩,⟨(R u79 Z757 79),(R Z4712 u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z1963 104),(R Z5504 u87 87),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u127 Z3062 127),(R (R Z6727 u46 46) u110 110),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4036 u72 72),Z7594,(R u1 Z207 1)⟩,⟨Z1141,(R (R Z4858 u72 72) u96 96),Z1141,Z1141⟩,⟨(R (R Z2292 u100 100) u106 106),(R Z5719 u96 96),(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨(R u63 Z3244 63),(R Z6858 u44 44),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4327 u87 87) u96 96),Z7720,(R u65 Z447 65)⟩,⟨(R u90 (R u84 Z1435 84) 90),(R (R Z5009 u96 96) u120 120),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R u49 Z2550 49),Z5998,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3455,(R Z7000 u122 122),Z3455,Z3455⟩⟩,⟨⟨Z612,(R (R Z4516 u96 96) u100 100),(R (R (R Z7843 u44 44) u46 46) u110 110),Z612⟩,⟨(R u42 Z1727 42),(R Z5169 u120 120),(R u42 Z1727 42),(R u42 Z1727 42)⟩,⟨(R u86 Z2797 86),Z6454,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3649,(R Z7164 u44 44),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3877,Z7360,(R u1 Z42 1)⟩,⟨Z811,(R (R Z4741 u72 72) u100 100),Z811,Z811⟩,⟨(R u104 Z2058 104),(R Z5607 u96 96),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3116,(R (R Z6759 u44 44) u82 82),Z3116,Z3116⟩⟩,⟨⟨Z260,(R Z4079 u96 96),Z7634,Z260⟩,⟨(R u90 Z1264 90),(R Z4899 u72 72),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5750 u96 96) u120 120),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3266 63),(R Z6882 u122 122),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z496,(R Z4353 u87 87),(R Z7743 u44 44),Z496⟩,⟨Z1495,Z5045,Z1495,Z1495⟩,⟨(R u113 Z2632 113),(R Z6081 u44 44),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3500,(R (R Z7032 u46 46) u110 110),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z648 79),(R Z4547 u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1791,(R Z5441 u87 87),Z1791,Z1791⟩,⟨Z2860,Z6522,Z2860,Z2860⟩,⟨Z3683,(R Z7191 u82 82),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3943,(R (R Z7393 u46 46) u110 110),(R u1 Z104 1)⟩,⟨(R Z938 u20 20),(R Z4767 u72 72),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u42 Z2144 42),(R Z5650 u120 120),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u127 Z3152 127),Z6807,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z302 15),Z4116,(R (R Z7656 u46 46) u110 110),(R u15 Z302 15)⟩,⟨Z1343,(R (R Z4955 u87 87) u96 96),Z1343,Z1343⟩,⟨(R Z2503 u110 110),(R Z5785 u100 100),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3319,(R (R Z6928 u46 46) u110 110),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z544 79),Z4424,Z7770,(R u79 Z544 79)⟩,⟨(R u86 Z1534 86),(R Z5098 u87 87),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u84 Z2688 84),Z6158,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3553,Z7066,Z3553,Z3553⟩⟩,⟨⟨(R Z695 u46 46),(R Z4584 u100 100),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1871,(R (R Z5460 u87 87) u96 96),Z1871,Z1871⟩,⟨(R u49 Z2930 49),(R (R Z6615 u46 46) u110 110),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3737,(R (R Z7237 u82 82) u122 122),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z154,(R Z3998 u72 72),(R Z7460 u122 122),Z154⟩,⟨Z1037,(R Z4834 u72 72),Z1037,Z1037⟩,⟨Z2224,Z5678,Z2224,Z2224⟩,⟨(R Z3200 u46 46),(R (R Z6835 u46 46) u110 110),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4174,Z7688,(R (R Z379 u24 24) u40 40)⟩,⟨Z1394,Z4986,Z1394,Z1394⟩,⟨(R u113 Z2533 113),Z5895,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3392,Z6979,Z3392,Z3392⟩⟩,⟨⟨(R Z589 u44 44),(R Z4472 u96 96),(R Z7796 u122 122),(R Z589 u44 44)⟩,⟨(R Z1628 u24 24),(R Z5139 u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2744 113),(R (R Z6230 u82 82) u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3602,(R Z7132 u44 44),Z3602,Z3602⟩⟩,⟨⟨(R u15 Z728 15),(R Z4640 u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1920,(R (R Z5478 u87 87) u120 120),Z1920,Z1920⟩,⟨(R u63 Z3019 63),(R (R Z6694 u46 46) u110 110),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3774,(R (R Z7260 u44 44) u82 82),Z3774,Z3774⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36119 ok36119)
