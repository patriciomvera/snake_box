import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s39301 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3228003) (lf 7305757406889440149516) (lf 57349)) (node (lf 16040452239) (lf 1008885487810871312) (lf 909830484728037436) (lf 16040452239)) (node (lf 1728709) (lf 1080966172666970164) (lf 1728709) (lf 1728709)) (node (lf 7986667575) (lf 990896932522786854) (lf 7986667575) (lf 7986667575))) (node (node (lf 13624500363) (lf 1008895936393117712) (lf 7231952429390097743908) (lf 13624500363)) (node (lf 35737953558581) (lf 9150548910053085855760) (lf 1062977068965134410) (lf 35737953558581)) (node (lf 16980386013) (lf 9298140900131284402234) (lf 16980386013) (lf 16980386013)) (node (lf 141304224719069) (lf 107758515585092) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 3959644179) (lf 927837191689322542) (lf 1044938478783528998) (lf 3959644179)) (node (lf 11806208975238779568160) (lf 1117002666804314140) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7986798663) (lf 9150593984532266614870) (lf 7986798663) (lf 7986798663)) (node (lf 3293443) (lf 134155989672052) (lf 3293443) (lf 3293443))) (node (node (lf 15302172834) (lf 963875884313002048) (lf 9002920932959310135346) (lf 15302172834)) (node (lf 129207314800843) (lf 1135017065582231592) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194287) (lf 909804096918732812) (lf 16175194287) (lf 16175194287)) (node (lf 3391803) (lf 8117450172732132589576) (lf 3391803) (lf 3391803)))) (node (node (node (lf 872488965) (lf 3277173) (lf 7453376395475658784780) (lf 872488965)) (node (lf 92487031319406406334308386) (lf 6715398548333900709904) (lf 7453376426261984362564) (lf 92487031319406406334308386)) (node (lf 135804116164807) (lf 1117002666804314164) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445950812216) (lf 1098971775352168490) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 13892722831) (lf 102265520603164) (lf 7453367401470543560740) (lf 13892722831)) (node (lf 33539064487979) (lf 131948911853596) (lf 33539064487979) (lf 33539064487979)) (node (lf 12987084341976450695200) (lf 9298086860234290741312) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1007735) (lf 122608834773062) (lf 1007735) (lf 1007735))) (node (node (lf 270351) (lf 102265520603188) (lf 1062977066549215270) (lf 270351)) (node (lf 680003) (lf 95661001654312) (lf 680003) (lf 680003)) (node (lf 136904835915977) (lf 860277697908342792) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522833) (lf 6789140484234552836104) (lf 3522833) (lf 3522833))) (node (node (lf 1035927981061849222) (lf 1008916278633300040) (lf 1044938479991488568) (lf 1035927981061849222)) (node (lf 6241689613) (lf 1117015860944044072) (lf 6241689613) (lf 6241689613)) (node (lf 16175194345) (lf 1098983321835044876) (lf 16175194345) (lf 16175194345)) (node (lf 3293509) (lf 8707854069482969071624) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355835527) (lf 3473789) (lf 990868890010189836) (lf 13355835527)) (node (lf 64325524332597) (lf 981863889644191760) (lf 990899676335767620) (lf 64325524332597)) (node (lf 67626072694859) (lf 1117024657037197364) (lf 67626072694859) (lf 67626072694859)) (node (lf 8389615731) (lf 882810542673657912) (lf 8389615731) (lf 8389615731))) (node (node (lf 9731940489) (lf 138549404860444) (lf 9002920925262728740900) (lf 9731940489)) (node (lf 9224227824150620029098) (lf 105557411659804) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876131) (lf 8043708267617806041160) (lf 1876131) (lf 1876131)) (node (lf 2023615) (lf 1062960569982206015) (lf 2023615) (lf 2023615))) (node (node (lf 1564823) (lf 878304194132918326) (lf 9002920928561263624234) (lf 1564823)) (node (lf 118211393167559) (lf 123151745187880) (lf 118211393167559) (lf 118211393167559)) (node (lf 7181262891) (lf 891787499385962504) (lf 7181262891) (lf 7181262891)) (node (lf 3260709) (lf 9002758780282980319240) (lf 3260709) (lf 3260709))) (node (node (lf 11745452171) (lf 981902379597906006) (lf 909828285704781880) (lf 11745452171)) (node (lf 13893165199) (lf 8264961095818015064110) (lf 13893165199) (lf 13893165199)) (node (lf 7852679219) (lf 1004410480049553444) (lf 7852679219) (lf 7852679219)) (node (lf 3408207) (lf 8707601870102859120652) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13490004103) (lf 783715955024183312) (lf 1044926384021225508) (lf 13490004103)) (node (lf 93696104730989123407855638) (lf 8265006115321614434320) (lf 127556637098054) (lf 93696104730989123407855638)) (node (lf 9224371956382669815962) (lf 9150548930943806783542) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329366109) (lf 105015977639996) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1761431) (lf 123156241842216) (lf 6936777503711955402790) (lf 1761431)) (node (lf 139101174472891) (lf 1008908577555300380) (lf 139101174472891) (lf 139101174472891)) (node (lf 7852564549) (lf 9298276015816687157320) (lf 7852564549) (lf 7852564549)) (node (lf 17249050865) (lf 15570034776) (lf 17249050865) (lf 17249050865))) (node (node (lf 15101075617) (lf 1135007172595253302) (lf 8117414167024857743410) (lf 15101075617)) (node (lf 48933166964745) (lf 1116994970222805032) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175177963) (lf 738667311078342668) (lf 16175177963) (lf 16175177963)) (node (lf 3506479) (lf 828737104132898824) (lf 3506479) (lf 3506479))) (node (node (lf 1548429) (lf 1080987068958376032) (lf 9003074058645175894072) (lf 1548429)) (node (lf 131956429406352) (lf 8855446057362144362542) (lf 131956429406352) (lf 131956429406352)) (node (lf 68727597867061) (lf 127558315442212) (lf 68727597867061) (lf 68727597867061)) (node (lf 3342681) (lf 7231925394598193938444) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 548869) (lf 3178861) (lf 8117414146134136815628) (lf 548869)) (node (lf 1974447) (lf 79168327188496) (lf 8117513251714218213436) (lf 1974447)) (node (lf 2007261) (lf 927847081589604404) (lf 2007261) (lf 2007261)) (node (lf 16712130743) (lf 1062954526560845862) (lf 16712130743) (lf 16712130743))) (node (node (lf 15944059559941) (lf 1116982327450206224) (lf 1044936279626022948) (lf 15944059559941)) (node (lf 66524816023607) (lf 9150566924451595370512) (lf 1044956073922625618) (lf 66524816023607)) (node (lf 778331) (lf 7600959383852160712768) (lf 778331) (lf 778331)) (node (lf 139104664527069) (lf 1004423676336767044) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14698373275) (lf 981880387217866798) (lf 7453367402570055188518) (lf 14698373275)) (node (lf 11806492703664705568800) (lf 1008923970718318620) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040927463) (lf 9150666044325327929434) (lf 16040927463) (lf 16040927463)) (node (lf 3383707) (lf 6124949611188743929864) (lf 3383707) (lf 3383707))) (node (node (lf 56628003282983) (lf 1008911880586788928) (lf 1098976173398622258) (lf 56628003282983)) (node (lf 1053962173398212802) (lf 1117005965339246632) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040911023) (lf 1004418175020449804) (lf 16040911023) (lf 16040911023)) (node (lf 3350935) (lf 1044943974328483848) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3408249) (lf 8707754992490189996044) (lf 4630618117)) (node (lf 133603213631667) (lf 7895990169053459496976) (lf 8707755023276515573828) (lf 133603213631667)) (node (lf 1108007568553853078) (lf 1117005965339246644) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905775456441) (lf 882803389875388466) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 13892706439) (lf 109964249595932) (lf 1044942876695887908) (lf 13892706439)) (node (lf 94905178124558541550665754) (lf 819750793317302300) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17248821409) (lf 9150548936441364922432) (lf 17248821409) (lf 17248821409)) (node (lf 115457138689183988937637950) (lf 127556637155398) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 778255) (lf 113262784528436) (lf 7231925411090868355114) (lf 778255)) (node (lf 1728707) (lf 927837185984806952) (lf 1728707) (lf 1728707)) (node (lf 136905372803273) (lf 1004393985495842824) (lf 136905372803273) (lf 136905372803273)) (node (lf 3440925) (lf 738665111585325064) (lf 3440925) (lf 3440925))) (node (node (lf 31338833174537) (lf 1117002671837872200) (lf 7453367412465659838520) (lf 31338833174537)) (node (lf 1495245658788495372) (lf 1135043453861691432) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 16175177961) (lf 747687704472633380) (lf 16175177961) (lf 16175177961)) (node (lf 3227975) (lf 9003074032256896827400) (lf 3227975) (lf 3227975)))) (node (node (node (lf 7305658333200028598407) (lf 3383707) (lf 1044956069225005068) (lf 7305658333200028598407)) (node (lf 93091568025198314593337380) (lf 1134986279256490000) (lf 1044956072983101508) (lf 93091568025198314593337380)) (node (lf 121510733439179) (lf 7379562420672666271798) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599027) (lf 127555697631288) (lf 16980599027) (lf 16980599027))) (node (node (lf 1187977) (lf 4496719912) (lf 1098968476817227812) (lf 1187977)) (node (lf 1548349) (lf 119852807651356) (lf 1548349) (lf 1548349)) (node (lf 1892515) (lf 8043744296414825070664) (lf 1892515) (lf 1892515)) (node (lf 2105473) (lf 1098989367538212938) (lf 2105473) (lf 2105473))) (node (node (lf 8191210140627507527822) (lf 927848737836482614) (lf 7231952437086679138354) (lf 8191210140627507527822)) (node (lf 118210990497927) (lf 864791188308672552) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906726059) (lf 1004418174752014344) (lf 15906726059) (lf 15906726059)) (node (lf 3211559) (lf 6936777487219280986120) (lf 3211559) (lf 3211559))) (node (node (lf 15771984011) (lf 1117010366271782998) (lf 9002920936257845018680) (lf 15771984011)) (node (lf 16174932169) (lf 8043645202929371578414) (lf 16174932169) (lf 16174932169)) (node (lf 16577896691) (lf 909832139095752740) (lf 16577896691) (lf 16577896691)) (node (lf 3539279) (lf 6936723446222775697420) (lf 3539279) (lf 3539279)))) (node (node (node (lf 2885787659) (lf 819744752043212816) (lf 7231889378995314442276) (lf 2885787659)) (node (lf 135802102669491) (lf 7600959357463881646096) (lf 8707854103567829532742) (lf 135802102669491)) (node (lf 53332555816989) (lf 9298276005921082507318) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658419804) (lf 127555966066748) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1237129) (lf 136350381572136) (lf 8707664934791293583398) (lf 1237129)) (node (lf 1564735) (lf 900825483422728220) (lf 1564735) (lf 1564735)) (node (lf 16443580645) (lf 9150548944137946316878) (lf 16443580645) (lf 16443580645)) (node (lf 17249018081) (lf 134153237332056) (lf 17249018081) (lf 17249018081))) (node (node (lf 417827) (lf 900827140340645946) (lf 7453367409167124955186) (lf 417827)) (node (lf 128106595147973) (lf 963875879145439272) (lf 128106595147973) (lf 128106595147973)) (node (lf 16980517101) (lf 860285394758287372) (lf 16980517101) (lf 16980517101)) (node (lf 3277107) (lf 9002839845076273135624) (lf 3277107) (lf 3277107))) (node (node (lf 15906349197) (lf 1135030264486920288) (lf 882808886963765308) (lf 15906349197)) (node (lf 12470512453668972421186) (lf 9298239972726016966702) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 13724936103172250566708) (lf 860285396503117862) (lf 13724936103172250566708) (lf 13724936103172250566708)) (node (lf 3490139) (lf 9002812825677532119052) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548883) (lf 3408241) (lf 7305793435686459179020) (lf 548883)) (node (lf 1974417) (lf 900799095143464976) (lf 1062952873400926268) (lf 1974417)) (node (lf 48934106587207) (lf 1080969471201902644) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577781943) (lf 882810541734133802) (lf 16577781943) (lf 16577781943))) (node (node (lf 1171471) (lf 10939072540) (lf 7305757420083579682852) (lf 1171471)) (node (lf 66524279119913) (lf 100059182333980) (lf 1062970465587003480) (lf 66524279119913)) (node (lf 1827035) (lf 8855337980866691924032) (lf 1827035) (lf 1827035)) (node (lf 9445872513900345131228) (lf 1062957277017636932) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 51131384569869) (lf 1080959579020197934) (lf 9002893904764476096550) (lf 51131384569869)) (node (lf 17248559293) (lf 1008926169741606940) (lf 17248559293) (lf 17248559293)) (node (lf 16040911047) (lf 9298240000213807661152) (lf 16040911047) (lf 16040911047)) (node (lf 3293449) (lf 7231754255613330292744) (lf 3293449) (lf 3293449))) (node (node (lf 88859811084653856798556166) (lf 1116998271643877440) (lf 1099005864373551154) (lf 88859811084653856798556166)) (node (lf 8634058124478159274122) (lf 1080981565829988392) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657395039200723052) (lf 990868890211549196) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3473729) (lf 8117477194329896861704) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2617319431) (lf 3506553) (lf 8117477196528920117260) (lf 2617319431)) (node (lf 133053390676130) (lf 9150368766067990708240) (lf 8117477227315245695044) (lf 133053390676130)) (node (lf 66526426882121) (lf 1117010363385823284) (lf 66526426882121) (lf 66526426882121)) (node (lf 141303956185273) (lf 105015306551346) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 9346855575561) (lf 119857706909724) (lf 7748524313849688014884) (lf 9346855575561)) (node (lf 138001394393267) (lf 927837185984806940) (lf 138001394393267) (lf 138001394393267)) (node (lf 876647) (lf 9150566950839874437184) (lf 876647) (lf 876647)) (node (lf 2105567) (lf 111063492919370) (lf 2105567) (lf 2105567))) (node (node (lf 1319055) (lf 123156241842228) (lf 1044938479051964458) (lf 1319055)) (node (lf 125357748953282) (lf 1116988373152940072) (lf 125357748953282) (lf 125357748953282)) (node (lf 1117020816129425608) (lf 1004400582565707784) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3359007) (lf 9002749773083725561864) (lf 3359007) (lf 3359007))) (node (node (lf 1333096278779019272) (lf 1008919577168183374) (lf 1044942878038065208) (lf 1333096278779019272)) (node (lf 43435743043599) (lf 900815587817979950) (lf 43435743043599) (lf 43435743043599)) (node (lf 1974509) (lf 1004400584444756004) (lf 1974509) (lf 1974509)) (node (lf 3457353) (lf 6936714439023520940044) (lf 3457353) (lf 3457353)))) (node (node (node (lf 40133315338245) (lf 3506559) (lf 9003074034455920082956) (lf 40133315338245)) (node (lf 1499191) (lf 9150404794865009737744) (lf 9003074065242245660740) (lf 1499191)) (node (lf 138003407855819) (lf 8855301946572114755638) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315739) (lf 1098979471933562936) (lf 16846315739) (lf 16846315739))) (node (node (lf 3422773267) (lf 102265520603176) (lf 1062977066414997540) (lf 3422773267)) (node (lf 33539064504349) (lf 138546787024924) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990851) (lf 8265123239698251857992) (lf 1990851) (lf 1990851)) (node (lf 8658067521) (lf 127557443248210) (lf 8658067521) (lf 8658067521))) (node (node (lf 6509830173) (lf 981891933365026870) (lf 828760193877082162) (lf 6509830173)) (node (lf 8486466157489772093634) (lf 1008906378532012072) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846250155) (lf 127556167729160) (lf 16846250155) (lf 16846250155)) (node (lf 3162411) (lf 8117369107938839773192) (lf 3162411) (lf 3162411))) (node (node (lf 1400997) (lf 1008926169741606947) (lf 127555697573944) (lf 1400997)) (node (lf 16174932113) (lf 8265042160611307880494) (lf 16174932113) (lf 16174932113)) (node (lf 16577880275) (lf 105014367027236) (lf 16577880275) (lf 16577880275)) (node (lf 3277139) (lf 8117315066942334484492) (lf 3277139) (lf 3277139)))) (node (node (node (lf 9597722763) (lf 864780748316999696) (lf 7231925407792333471780) (lf 9597722763)) (node (lf 100617327796375) (lf 8855337954478412857360) (lf 8707809069770579001418) (lf 100617327796375)) (node (lf 8389402717) (lf 8855301948771138011194) (lf 8389402717) (lf 8389402717)) (node (lf 114852565098911132447113276) (lf 1004411581708681284) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1515681) (lf 95668450787374) (lf 7453313359374526644262) (lf 1515681)) (node (lf 516143) (lf 1008911876090232860) (lf 516143) (lf 516143)) (node (lf 15906676933) (lf 9150666037728258162766) (lf 15906676933) (lf 15906676933)) (node (lf 17248821441) (lf 1062970465587028060) (lf 17248821441) (lf 17248821441))) (node (node (lf 1466531) (lf 1008913531397734458) (lf 1044942877635412018) (lf 1466531)) (node (lf 128106595147913) (lf 1116998268757737512) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584211051) (lf 860290892316508172) (lf 7584211051) (lf 7584211051)) (node (lf 3424565) (lf 7748479262460251439112) (lf 3424565) (lf 3424565))) (node (node (lf 61026049810471) (lf 1135039060579942512) (lf 9002893916859104002108) (lf 61026049810471)) (node (lf 14698602707) (lf 1008906378532012084) (lf 14698602707) (lf 14698602707)) (node (lf 139104933028069) (lf 1004406082137194534) (lf 139104933028069) (lf 139104933028069)) (node (lf 3375457) (lf 7453313345080875483148) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597575) (lf 3506545) (lf 8117450174931155845132) (lf 1597575)) (node (lf 32439284441139) (lf 1080943082922639376) (lf 9003002003250161090620) (lf 32439284441139)) (node (lf 48934106488855) (lf 963880277192015924) (lf 48934106488855) (lf 48934106488855)) (node (lf 70926621122649) (lf 1004418177033715754) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 5301739535) (lf 10939170844) (lf 1044938478649311268) (lf 5301739535)) (node (lf 16711622839) (lf 113254932480028) (lf 1062977070173093980) (lf 16711622839)) (node (lf 53332555800609) (lf 8043708263219759530048) (lf 53332555800609) (lf 53332555800609)) (node (lf 9335178535360133824700) (lf 1098986069003329604) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 85837127663781805736280076) (lf 1135014320159031342) (lf 127554489614374) (lf 85837127663781805736280076)) (node (lf 1597507) (lf 1117015860944044060) (lf 1597507) (lf 1597507)) (node (lf 15503777959) (lf 122607492390962) (lf 15503777959) (lf 15503777959)) (node (lf 3408145) (lf 1044912088490803208) (lf 3408145) (lf 3408145))) (node (node (lf 127005875298439) (lf 927851487487967304) (lf 7453331383668640809016) (lf 127005875298439)) (node (lf 7315628107) (lf 1080983764853276712) (lf 7315628107) (lf 7315628107)) (node (lf 202318730371182) (lf 127558315245580) (lf 202318730371182) (lf 202318730371182)) (node (lf 3178821) (lf 127552476348424) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10134560903) (lf 3375485) (lf 8117513225325939146764) (lf 10134560903)) (node (lf 33538661834789) (lf 864770297587728400) (lf 945863679793578052) (lf 33538661834789)) (node (lf 1549304248486510664) (lf 1117012562409111604) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 1121531563521933496) (lf 1099000916571226162) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1224996691971784712) (lf 131952334995484) (lf 909817290588504100) (lf 1224996691971784712)) (node (lf 138001260109995) (lf 1116988373152940060) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892581) (lf 9298167925027583557696) (lf 1892581) (lf 1892581)) (node (lf 2056415) (lf 990902975072010314) (lf 2056415) (lf 2056415))) (node (node (lf 1269903) (lf 136350381572148) (lf 1044942877098541098) (lf 1269903)) (node (lf 98530627489893313900199942) (lf 105557411659816) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449976939) (lf 882810539452432392) (lf 7449976939) (lf 7449976939)) (node (lf 3522847) (lf 747672310840082440) (lf 3522847) (lf 3522847))) (node (node (lf 10994520702000933650442) (lf 1117005970372755534) (lf 891813887195267128) (lf 10994520702000933650442)) (node (lf 13893198023) (lf 1116988373152989230) (lf 13893198023) (lf 13893198023)) (node (lf 2105585) (lf 860290893927120932) (lf 2105585) (lf 2105585)) (node (lf 3342667) (lf 7748371178268217606156) (lf 3342667) (lf 3342667)))) (node (node (node (lf 79791760605864921497911300) (lf 89619861569552) (lf 7231871364596804927524) (lf 79791760605864921497911300)) (node (lf 65424767508503) (lf 7379562399781945344016) (lf 9002920943954426413126) (lf 65424767508503)) (node (lf 9224371956933029675210) (lf 9150485880549023481910) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846119099) (lf 1004410481660166204) (lf 16846119099) (lf 16846119099))) (node (node (lf 1237015) (lf 109964249595944) (lf 6936741474914936373286) (lf 1237015)) (node (lf 68723839311925) (lf 1116992771199516700) (lf 68723839311925) (lf 68723839311925)) (node (lf 1876069) (lf 9150593976835685220424) (lf 1876069) (lf 1876069)) (node (lf 8657969249) (lf 1099000918718709842) (lf 8657969249) (lf 8657969249))) (node (node (lf 1319057) (lf 1080963977066709046) (lf 9002839868166017318962) (lf 1319057)) (node (lf 8486466157489704943750) (lf 864793387331960872) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584194661) (lf 1098983321566609416) (lf 7584194661) (lf 7584194661)) (node (lf 3309867) (lf 6936804508817045258248) (lf 3309867) (lf 3309867))) (node (node (lf 12684976269) (lf 1080983770423492698) (lf 8707854095871248138296) (lf 12684976269)) (node (lf 16175079569) (lf 9298086850338686091310) (lf 16175079569) (lf 16175079569)) (node (lf 16309182643) (lf 990882084351082532) (lf 16309182643) (lf 16309182643)) (node (lf 3178841) (lf 6789167508031340363788) (lf 3178841) (lf 3178841)))) (node (node (node (lf 11476787339) (lf 927848735286345744) (lf 8117369123332002562084) (lf 11476787339)) (node (lf 9076653869361651925142) (lf 8043708236831480463376) (lf 1062960569982320714) (lf 9076653869361651925142)) (node (lf 12839492374438441861148) (lf 8855337977568157040698) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 139105067245757) (lf 945863679390810175) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1269787) (lf 864786796906020910) (lf 8707691956389057855526) (lf 1269787)) (node (lf 1564847) (lf 963880277192015900) (lf 1564847) (lf 1564847)) (node (lf 15369543845) (lf 8855419057754612645974) (lf 15369543845) (lf 15369543845)) (node (lf 3195139) (lf 129757942218847) (lf 3195139) (lf 3195139))) (node (node (lf 10773348927599102173218) (lf 1135014320964337722) (lf 891810588660383794) (lf 10773348927599102173218)) (node (lf 1044945627757707400) (lf 981894675969933352) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449731119) (lf 1004410478438940684) (lf 7449731119) (lf 7449731119)) (node (lf 3473719) (lf 8707709954294892953608) (lf 3473719) (lf 3473719))) (node (node (lf 11745452175) (lf 79168327090192) (lf 1044943977818144828) (lf 11745452175)) (node (lf 14832787653) (lf 864793387331960884) (lf 14832787653) (lf 14832787653)) (node (lf 1135043461982863588) (lf 1004411579695415334) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3490145) (lf 1044936278015410188) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 90117) (lf 3260771) (lf 7453331359479384997900) (lf 90117)) (node (lf 8781505959233624260750) (lf 1080943082922541072) (lf 1044946176841433148) (lf 8781505959233624260750)) (node (lf 2007251) (lf 1116994970222805044) (lf 2007251) (lf 2007251)) (node (lf 16712130803) (lf 1004423674323501094) (lf 16712130803) (lf 16712130803))) (node (node (lf 7453250302387237781643) (lf 1008913528579162128) (lf 7453313358275015016484) (lf 7453250302387237781643)) (node (lf 31339772813353) (lf 9298122862643030704144) (lf 1099005865984163914) (lf 31339772813353)) (node (lf 138553499295962) (lf 9298167921729048674362) (lf 138553499295962) (lf 138553499295962)) (node (lf 141304224719037) (lf 122608700555332) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 6107389979) (lf 927848737299611694) (lf 8707709970787567370278) (lf 6107389979)) (node (lf 11806492703664705601592) (lf 1135017065582231580) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7986798631) (lf 9298167937122211463254) (lf 7986798631) (lf 7986798631)) (node (lf 3318163) (lf 1099008059235991647) (lf 3318163) (lf 3318163))) (node (node (lf 1368103) (lf 963877535526600768) (lf 9002956961756329164850) (lf 1368103)) (node (lf 120410416439435) (lf 963883575726948392) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943823) (lf 1004413776973873164) (lf 16040943823) (lf 16040943823)) (node (lf 3440955) (lf 1044942874816839688) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483101701) (lf 3309941) (lf 7748524300655548481548) (lf 2483101701)) (node (lf 92487031301390908245950482) (lf 7084333429808762830864) (lf 7748524331441874059332) (lf 92487031301390908245950482)) (node (lf 1108007568553951430) (lf 1135017065582231604) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 13872528070710259286072) (lf 860288695843356722) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 11745222795) (lf 107214866432028) (lf 7748515306650433257508) (lf 11745222795)) (node (lf 67624059232307) (lf 136347495235612) (lf 67624059232307) (lf 67624059232307)) (node (lf 12987084341976450662432) (lf 8043744292016778559552) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1007727) (lf 990900776048754758) (lf 1007727) (lf 1007727))) (node (node (lf 221207) (lf 105564055535668) (lf 1099005863568244774) (lf 221207)) (node (lf 1614019) (lf 837765192095219752) (lf 1614019) (lf 1614019)) (node (lf 136905372803301) (lf 738665112055087112) (lf 136905372803301) (lf 136905372803301)) (node (lf 3424531) (lf 6936714436824497684488) (lf 3424531) (lf 3424531))) (node (node (lf 8486322024707295297670) (lf 1008916280780783688) (lf 8707709980683172020280) (lf 8486322024707295297670)) (node (lf 7315431437) (lf 1135030259721961512) (lf 7315431437) (lf 7315431437)) (node (lf 16175194345) (lf 1098955282677751820) (lf 16175194345) (lf 16175194345)) (node (lf 3342661) (lf 9003001974662858768392) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208417415) (lf 3506557) (lf 127552744783884) (lf 11208417415)) (node (lf 64325255864357) (lf 1008885487811067920) (lf 127556502880324) (lf 64325255864357)) (node (lf 104575551798932480008470554) (lf 1135039055815114804) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8389615707) (lf 882806688410271800) (lf 8389615707) (lf 8389615707))) (node (node (lf 9731940489) (lf 138551552344092) (lf 990882084149723172) (lf 9731940489)) (node (lf 9224227824150620029082) (lf 109955995041820) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925351) (lf 8265069196502723313736) (lf 1925351) (lf 1925351)) (node (lf 1958111) (lf 1062960569982378058) (lf 1958111) (lf 1958111))) (node (node (lf 1826967) (lf 864791194952532022) (lf 1044956071238271018) (lf 1826967)) (node (lf 127007486189767) (lf 131948911951912) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040960235) (lf 1004411577682149384) (lf 16040960235) (lf 16040960235)) (node (lf 3309861) (lf 6936741458422261956616) (lf 3309861) (lf 3309861))) (node (node (lf 15772016811) (lf 1008923975214694486) (lf 8117477220718175928376) (lf 15772016811)) (node (lf 16040714383) (lf 7084387489496965791790) (lf 16040714383) (lf 16040714383)) (node (lf 7986896947) (lf 891817740586237988) (lf 7986896947) (lf 7986896947)) (node (lf 3440975) (lf 9002749775282748817420) (lf 3440975) (lf 3440975)))) (node (node (node (lf 13490069641) (lf 878297594512916496) (lf 8707610890496253411364) (lf 13490069641)) (node (lf 93696104730989123407757334) (lf 8855301925681393827856) (lf 1062958370959065158) (lf 93696104730989123407757334)) (node (lf 1810525) (lf 8855446061760190873654) (lf 1810525) (lf 1810525)) (node (lf 68727329366077) (lf 103360469073980) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12282159239) (lf 123158389325864) (lf 7231925408891845099558) (lf 12282159239)) (node (lf 16980091067) (lf 1080966172666970140) (lf 16980091067) (lf 16980091067)) (node (lf 7852564517) (lf 8043744299713359953998) (lf 7852564517) (lf 7852564517)) (node (lf 17249050849) (lf 15571083352) (lf 17249050849) (lf 17249050849))) (node (node (lf 303139) (lf 1135014320695902262) (lf 1044938479588835378) (lf 303139)) (node (lf 48933166948361) (lf 1135009369000722472) (lf 48933166948361) (lf 48933166948361)) (node (lf 16980484331) (lf 860278797688422412) (lf 16980484331) (lf 16980484331)) (node (lf 3522863) (lf 8117396129536604045320) (lf 3522863) (lf 3522863))) (node (node (lf 1941693) (lf 1117015863829921888) (lf 7305793462074738245692) (lf 1941693)) (node (lf 1080987069697294480) (lf 9150593962542034059310) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 13724936103172250681444) (lf 1098983323445657636) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3359067) (lf 7305712370893166362636) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 155655) (lf 3244397) (lf 1044938477038698508) (lf 155655)) (node (lf 12953444497) (lf 819734300642836496) (lf 1044950574888009788) (lf 12953444497)) (node (lf 2007237) (lf 963875879145439284) (lf 2007237) (lf 2007237)) (node (lf 16577880279) (lf 1062940778773078054) (lf 16577880279) (lf 16577880279))) (node (node (lf 1946296333) (lf 1116999919636250640) (lf 8707691955289546227748) (lf 1946296333)) (node (lf 66524279136297) (lf 9150593946049359642640) (lf 8707854110164899299410) (lf 66524279136297)) (node (lf 778327) (lf 7896107289032050409536) (lf 778327) (lf 778327)) (node (lf 139104664527037) (lf 127556503724100) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 119859250946186) (lf 981891932828155950) (lf 7748515307749944885286) (lf 119859250946186)) (node (lf 12953559225) (lf 1080981565829988380) (lf 12953559225) (lf 12953559225)) (node (lf 16577798375) (lf 9298239996915272777818) (lf 16577798375) (lf 16577798375)) (node (lf 3178761) (lf 6567671468958578475016) (lf 3178761) (lf 3178761))) (node (node (lf 56628540153895) (lf 1008913531800387648) (lf 1044956071775141938) (lf 56628540153895)) (node (lf 981897982089117834) (lf 1135020364117164072) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040714415) (lf 105012756414476) (lf 16040714415) (lf 16040714415)) (node (lf 3375425) (lf 8707754990291166740488) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630814725) (lf 3424633) (lf 9002902897670079692812) (lf 4630814725)) (node (lf 102266796662946) (lf 8043564121643404345360) (lf 9002902928456405270596) (lf 102266796662946)) (node (lf 9076798001593970114710) (lf 1135020364117164084) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956283625) (lf 1004410480989077554) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 13892968591) (lf 113260637044764) (lf 8707745998485074772004) (lf 13892968591)) (node (lf 94905178124558541550600218) (lf 837765192095219740) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1153045214564941984) (lf 9298122889031309770816) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105595) (lf 1062958370959122502) (lf 2105595) (lf 2105595))) (node (node (lf 86441664369572614215221262) (lf 117658683621428) (lf 6936804527508742930474) (lf 86441664369572614215221262)) (node (lf 1613893) (lf 981880382318559272) (lf 1613893) (lf 1613893)) (node (lf 9150666052579048063176) (lf 765686709819359240) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3473693) (lf 8117306057544056471560) (lf 3473693) (lf 3473693))) (node (node (lf 31338833158153) (lf 1135017070347386952) (lf 7748515317645549535288) (lf 31338833158153)) (node (lf 1495254456089526284) (lf 819750793317351470) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 16175177961) (lf 1004393987374891044) (lf 16175177961) (lf 16175177961)) (node (lf 3260743) (lf 6125057699778824273932) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1122313) (lf 3408255) (lf 8707854071681992327180) (lf 1122313)) (node (lf 11363716799950966136882) (lf 7084369458605781860368) (lf 8707854102468317904964) (lf 11363716799950966136882)) (node (lf 138003542139083) (lf 7600923349557583544374) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599019) (lf 127558315606072) (lf 16980599019) (lf 16980599019))) (node (node (lf 1319057) (lf 13086654504) (lf 1044956070835617828) (lf 1319057)) (node (lf 35738222026805) (lf 123151745187868) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990891) (lf 8265105225299742343240) (lf 1990891) (lf 1990891)) (node (lf 8658067577) (lf 115461539430482) (lf 8658067577) (lf 8658067577))) (node (node (lf 1318945) (lf 963870386754863158) (lf 7305739413381651562546) (lf 1318945)) (node (lf 118211393151111) (lf 900819985864507432) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040943819) (lf 74773166751752) (lf 16040943819) (lf 16040943819)) (node (lf 3309863) (lf 7231925392399170682888) (lf 3309863) (lf 3309863))) (node (node (lf 102816082649227) (lf 1117010368419266646) (lf 1044950574619574328) (lf 102816082649227)) (node (lf 13893181585) (lf 8265006131814288850990) (lf 13893181585) (lf 13893181585)) (node (lf 16846332147) (lf 945860936114782244) (lf 16846332147) (lf 16846332147)) (node (lf 3162451) (lf 7231871351402665394188) (lf 3162451) (lf 3162451)))) (node (node (node (lf 5033271307) (lf 878301992559493136) (lf 1044928583044513828) (lf 5033271307)) (node (lf 101717107859607) (lf 7896107262643771342864) (lf 1062977068696698950) (lf 101717107859607)) (node (lf 8389369947) (lf 7379562422871689527354) (lf 8389369947) (lf 8389369947)) (node (lf 114852675792889672658419772) (lf 127558315638844) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1515671) (lf 136352529055784) (lf 9002812839971183280166) (lf 1515671)) (node (lf 532543) (lf 927847081589604380) (lf 532543) (lf 532543)) (node (lf 15638241477) (lf 9298122896727891165262) (lf 15638241477) (lf 15638241477)) (node (lf 17249018049) (lf 134155384815704) (lf 17249018049) (lf 17249018049))) (node (node (lf 1351843) (lf 927843788759089210) (lf 7748515314347014651954) (lf 1351843)) (node (lf 110514274869385) (lf 981890277923356712) (lf 110514274869385) (lf 110514274869385)) (node (lf 16980484325) (lf 860288693293219852) (lf 16980484325) (lf 16980484325)) (node (lf 3309875) (lf 7231970428395444469768) (lf 3309875) (lf 3309875))) (node (node (lf 1062952877562298508) (lf 1117024659922944112) (lf 8117450201319434911804) (lf 1062952877562298508)) (node (lf 12470404365078690807826) (lf 9298276001523035996206) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 139104933028083) (lf 1004400584578973734) (lf 139104933028083) (lf 139104933028083)) (node (lf 3539291) (lf 6936804511016068513804) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441009) (lf 7453367388276404027404) (lf 77978150488493595035746308)) (node (lf 16174817425) (lf 927820693310341136) (lf 1098981670956761148) (lf 16174817425)) (node (lf 65426915254355) (lf 1116998268757737524) (lf 65426915254355) (lf 65426915254355)) (node (lf 16577650871) (lf 882798991828877354) (lf 16577650871) (lf 16577650871))) (node (node (lf 1140973579) (lf 13086556188) (lf 7453331372673524531236) (lf 1140973579)) (node (lf 66524816023593) (lf 102258474024988) (lf 1098999263142838360) (lf 66524816023593)) (node (lf 1827031) (lf 9150485886046581620800) (lf 1827031) (lf 1827031)) (node (lf 9445872513900345131196) (lf 1062957271447494724) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10478020867438799962124) (lf 1116988376039227438) (lf 8707755006783841157158) (lf 10478020867438799962124)) (node (lf 12953526433) (lf 1080983764853276700) (lf 12953526433) (lf 12953526433)) (node (lf 16040911015) (lf 9298276029010826690656) (lf 16040911015) (lf 16040911015)) (node (lf 3326217) (lf 7453115184498247565320) (lf 3326217) (lf 3326217))) (node (node (lf 100617059360903) (lf 1116999922857476160) (lf 9003074055346641010738) (lf 100617059360903)) (node (lf 6241738821) (lf 1117010363385823272) (lf 6241738821) (lf 6241738821)) (node (lf 1657395039200723052) (lf 1004423672578670604) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3506497) (lf 1044946173351772168) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4764803079) (lf 3539321) (lf 1044946173620207628) (lf 4764803079)) (node (lf 33538930286643) (lf 9297942718657935556624) (lf 1044946177378304068) (lf 33538930286643)) (node (lf 66526963769417) (lf 1135024762163740724) (lf 66526963769417) (lf 66526963769417)) (node (lf 1153058410315284712) (lf 122607492595762) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10035172900632860393480) (lf 119859854393372) (lf 891802892078989348) (lf 10035172900632860393480)) (node (lf 103916399583387) (lf 963865983540641820) (lf 103916399583387) (lf 103916399583387)) (node (lf 942183) (lf 9298140903429819285568) (lf 942183) (lf 942183)) (node (lf 2105535) (lf 111057050468426) (lf 2105535) (lf 2105535))) (node (node (lf 1564833) (lf 123158389325876) (lf 9002857878166480322602) (lf 1564833)) (node (lf 1630279) (lf 1135002771930857512) (lf 1630279) (lf 1630279)) (node (lf 1117024664621465800) (lf 860290892048072712) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3408159) (lf 6567788562548890320904) (lf 3408159) (lf 3408159))) (node (node (lf 1333096278779002888) (lf 1008919579315667022) (lf 8707746009480191049784) (lf 1333096278779002888)) (node (lf 12322920488879339946054) (lf 927837185984856110) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 17248952553) (lf 860288694903832612) (lf 17248952553) (lf 17248952553)) (node (lf 3162443) (lf 7231862344203410636812) (lf 3162443) (lf 3162443)))) (node (node (node (lf 40134926016521) (lf 3539327) (lf 6567788577942053109796) (lf 40134926016521)) (node (lf 31339772796967) (lf 7084387473004291375120) (lf 909835982286176326) (lf 31339772796967)) (node (lf 120410684874907) (lf 9150449851752004452406) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315707) (lf 1099000916973879352) (lf 16846315707) (lf 16846315707))) (node (node (lf 5570256915) (lf 105564055535656) (lf 1099005863434027044) (lf 5570256915)) (node (lf 68723570860085) (lf 864791188308672540) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990819) (lf 8855419050058031251528) (lf 1990819) (lf 1990819)) (node (lf 8658034801) (lf 127557442461778) (lf 8658034801) (lf 8658034801))) (node (node (lf 4362346513) (lf 1008906383028650038) (lf 8117396152626348228658) (lf 4362346513)) (node (lf 7896134315035445444742) (lf 1080963973643681832) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15772246187) (lf 127552476405768) (lf 15772246187) (lf 15772246187)) (node (lf 3195179) (lf 1044932979212042248) (lf 3195179) (lf 3195179))) (node (node (lf 1548459) (lf 1008926174237950042) (lf 1062950674377670712) (lf 1548459)) (node (lf 16175079625) (lf 8855337970971087274030) (lf 16175079625) (lf 16175079625)) (node (lf 16577880243) (lf 90166329540644) (lf 16577880243) (lf 16577880243)) (node (lf 3293523) (lf 1044926382410612748) (lf 3293523) (lf 3293523)))) (node (node (node (lf 10403029131) (lf 878307490117713936) (lf 7305712384087305895972) (lf 10403029131)) (node (lf 135801968418983) (lf 9150485859658302554128) (lf 9002956974950468698186) (lf 135801968418983)) (node (lf 6510321693) (lf 9150449853951027707962) (lf 6510321693) (lf 6510321693)) (node (lf 114852675792886373586534460) (lf 909834889686761540) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1515657) (lf 107214061076526) (lf 828753596807315494) (lf 1515657)) (node (lf 1581247) (lf 1080969471201902620) (lf 1581247) (lf 1581247)) (node (lf 15906676901) (lf 9298239990318203011150) (lf 15906676901) (lf 15906676901)) (node (lf 9482761497348356702400) (lf 1062972122370768988) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1351717) (lf 1080966176089964602) (lf 8707746006181656166450) (lf 1351717)) (node (lf 15638012101) (lf 1135012667535654952) (lf 15638012101) (lf 15638012101)) (node (lf 7584211047) (lf 846753702135431180) (lf 7584211047) (lf 7584211047)) (node (lf 3359031) (lf 846751502642413576) (lf 3359031) (lf 3359031))) (node (node (lf 11142328850567594852366) (lf 1135043458626453624) (lf 7453376421863937851452) (lf 11142328850567594852366)) (node (lf 16309215443) (lf 1080963973643681844) (lf 16309215443) (lf 16309215443)) (node (lf 16980582645) (lf 882810541465698342) (lf 16980582645) (lf 16980582645)) (node (lf 3408225) (lf 7748461250260765179916) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335435) (lf 3539313) (lf 1044942875085275148) (lf 1335435)) (node (lf 32439284424723) (lf 1116971880478474256) (lf 1062977068025610300) (lf 32439284424723)) (node (lf 103367511432038939215151126) (lf 981894675969933364) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528305946681) (lf 105014769680426) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5301985295) (lf 13086654492) (lf 8707709969688055742500) (lf 5301985295)) (node (lf 16711688377) (lf 117653515862044) (lf 1099005867192123484) (lf 16711688377)) (node (lf 12987084341976450695256) (lf 8265069192104676802624) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 9445872510601273245884) (lf 1099000917779185732) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10478164998020038606860) (lf 100066497314868) (lf 1062940778773020710) (lf 10478164998020038606860)) (node (lf 565315) (lf 1135030259721961500) (lf 565315) (lf 565315)) (node (lf 9076870068535266164902) (lf 107764958093380) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440913) (lf 8707493781512778776584) (lf 3440913) (lf 3440913))) (node (node (lf 819750800901554310) (lf 963880282359513160) (lf 7748479288848530505784) (lf 819750800901554310)) (node (lf 6241738765) (lf 1117012562409111592) (lf 6241738765) (lf 6241738765)) (node (lf 202318730371180) (lf 1062954524816015372) (lf 202318730371180) (lf 202318730371180)) (node (lf 3195205) (lf 1062924286098604040) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208302727) (lf 3391869) (lf 1044950571666784268) (lf 11208302727)) (node (lf 64325524299827) (lf 900799095143563280) (lf 1044950575424880708) (lf 64325524299827)) (node (lf 1549304248956297288) (lf 1080987063388209204) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 1153058410315186360) (lf 860290895269298232) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1224996691971768328) (lf 131954482479132) (lf 8117477209723059650596) (lf 1224996691971768328)) (node (lf 138001260109979) (lf 1135002771930857500) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925349) (lf 9150666030031676768320) (lf 1925349) (lf 1925349)) (node (lf 2056383) (lf 1004423676739420234) (lf 2056383) (lf 2056383))) (node (node (lf 1564827) (lf 136352529055796) (lf 8707746001783609655338) (lf 1564827)) (node (lf 98531217785703672605851654) (lf 109955995041832) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315742795) (lf 882780300131205128) (lf 7315742795) (lf 7315742795)) (node (lf 3178789) (lf 8117315064743311228936) (lf 3178789) (lf 3178789))) (node (node (lf 10994736874783047434250) (lf 1135020366734786638) (lf 1044943977549709368) (lf 10994736874783047434250)) (node (lf 16040714443) (lf 1135002771930906670) (lf 16040714443) (lf 16040714443)) (node (lf 1990771) (lf 1004406082002976804) (lf 1990771) (lf 1990771)) (node (lf 3391821) (lf 738667310608580620) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9740205152082650513412) (lf 107212047613968) (lf 7748380198661611896868) (lf 9740205152082650513412)) (node (lf 65424633258007) (lf 7600923328666862616592) (lf 945864779305205830) (lf 65424633258007)) (node (lf 8191345281055680184474) (lf 9298059833138968330294) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9298289549712696230074) (lf 891816086688284732) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5838921751) (lf 113262784528424) (lf 7231889380094826070054) (lf 5838921751)) (node (lf 68723839311901) (lf 864793387331960860) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852630117) (lf 9298167929425630068808) (lf 7852630117) (lf 7852630117)) (node (lf 8657969217) (lf 120959097602136) (lf 8657969217) (lf 8657969217))) (node (node (lf 1581217) (lf 1080971125167358006) (lf 7231970451485188653106) (lf 1581217)) (node (lf 1646665) (lf 900822184887795752) (lf 1646665) (lf 1646665)) (node (lf 8389533805) (lf 1098953083654496264) (lf 8389533805) (lf 8389533805)) (node (lf 3326251) (lf 7231952413996934955016) (lf 3326251) (lf 3326251))) (node (node (lf 1548453) (lf 1117012567442522202) (lf 9003002001051137835064) (lf 1548453)) (node (lf 131956429406408) (lf 8265105211006091182126) (lf 131956429406408) (lf 131956429406408)) (node (lf 9224480056519836713138) (lf 1004423674189283364) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3211609) (lf 6936741460621285212172) (lf 3211609) (lf 3211609)))) (node (node (node (lf 13624270987) (lf 963877532305375248) (lf 1044932981091090468) (lf 13624270987)) (node (lf 9076653869361651826838) (lf 8043744265628499492880) (lf 1098989367538155594) (lf 9076653869361651826838)) (node (lf 15101305051) (lf 9150485882748046737466) (lf 15101305051) (lf 15101305051)) (node (lf 139105067180253) (lf 945863686705791044) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1946378259) (lf 878307492130979886) (lf 9002839861568947552294) (lf 1946378259)) (node (lf 1581121) (lf 981894675969933340) (lf 1581121) (lf 1581121)) (node (lf 9003074085041038983332) (lf 9150566962934502342742) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3219847) (lf 129757943160940) (lf 3219847) (lf 3219847))) (node (node (lf 10773348921001831055364) (lf 900827140743299136) (lf 1044943977147056178) (lf 10773348921001831055364)) (node (lf 1663051) (lf 1008916274136809512) (lf 1663051) (lf 1663051)) (node (lf 16175194347) (lf 891789696731439116) (lf 16175194347) (lf 16175194347)) (node (lf 3506487) (lf 9002857859474782650376) (lf 3506487) (lf 3506487))) (node (node (lf 16040452267) (lf 864770297587531792) (lf 8707755018878469062716) (lf 16040452267)) (node (lf 16443482323) (lf 900822184887795764) (lf 16443482323) (lf 16443482323)) (node (lf 2023543) (lf 1004418176765280294) (lf 2023543) (lf 2023543)) (node (lf 3514795) (lf 8707691942095406694412) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155653) (lf 3309923) (lf 7748479264659274694668) (lf 155653)) (node (lf 1581231) (lf 1134986279256293392) (lf 8707773033276978577468) (lf 1581231)) (node (lf 16443482309) (lf 1135009369000722484) (lf 16443482309) (lf 16443482309)) (node (lf 16712130791) (lf 127556167974950) (lf 16712130791) (lf 16712130791))) (node (node (lf 1155085) (lf 1080953530431176720) (lf 828752497295687716) (lf 1155085)) (node (lf 66524279136309) (lf 8265123208911926280208) (lf 9003074068540780544074) (lf 66524279136309)) (node (lf 1826911) (lf 9298239979323086733370) (lf 1826911) (lf 1826911)) (node (lf 141304224653533) (lf 990899682979577924) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12550627467) (lf 963865988708352046) (lf 9002857875967457067046) (lf 12550627467)) (node (lf 96718788228421268288241696) (lf 1135020364117164060) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6912794663) (lf 9150666042126304673878) (lf 6912794663) (lf 6912794663)) (node (lf 3350935) (lf 1099008066416705644) (lf 3350935) (lf 3350935))) (node (node (lf 30239724216359) (lf 981890282822516800) (lf 990889780731117618) (lf 30239724216359)) (node (lf 129206509461643) (lf 981897974504865832) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040943791) (lf 945860934504169484) (lf 16040943791) (lf 16040943791)) (node (lf 3473723) (lf 8707745983091911983112) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630585349) (lf 3342709) (lf 8117459182130410602508) (lf 4630585349)) (node (lf 92487031319405306755432466) (lf 7379481334988652527632) (lf 8117459212916736180292) (lf 92487031319405306755432466)) (node (lf 999917328870719638) (lf 1008919572671742004) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905775554793) (lf 1004406082942500914) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 13892706443) (lf 105564055535644) (lf 882795692824231972) (lf 13892706443)) (node (lf 32439015923739) (lf 138546786926620) (lf 32439015923739) (lf 32439015923739)) (node (lf 17248821469) (lf 8265105220901695832128) (lf 17248821469) (lf 17248821469)) (node (lf 1007679) (lf 1004423676470984774) (lf 1007679) (lf 1007679))) (node (node (lf 221199) (lf 107215269134388) (lf 9003074048749571244070) (lf 221199)) (node (lf 1630403) (lf 864786790262095912) (lf 1630403) (lf 1630403)) (node (lf 132506789388489) (lf 1004392885984198664) (lf 132506789388489) (lf 132506789388489)) (node (lf 3375389) (lf 7231862342004387381256) (lf 3375389) (lf 3375389))) (node (node (lf 31338833174565) (lf 1080973874818842696) (lf 9002857885863061717048) (lf 31338833174565)) (node (lf 7315628045) (lf 1117024657037197352) (lf 7315628045) (lf 7315628045)) (node (lf 1974511) (lf 1099000914021089292) (lf 1974511) (lf 1974511)) (node (lf 3162439) (lf 1062977064535949320) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355901063) (lf 3539325) (lf 1062926485121859596) (lf 13355901063)) (node (lf 64325524299813) (lf 1080943082922737680) (lf 1062957271447437380) (lf 64325524299813)) (node (lf 104576584825608357357961242) (lf 1135043453861691444) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615675) (lf 1004410481391730744) (lf 8389615675) (lf 8389615675))) (node (node (lf 10805715085) (lf 95668450738216) (lf 127554355396644) (lf 10805715085)) (node (lf 9224227824150619963546) (lf 113254932578332) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990887) (lf 9150512912042392404040) (lf 1990887) (lf 1990887)) (node (lf 1958079) (lf 1062972121162809418) (lf 1958079) (lf 1958079))) (node (node (lf 1564815) (lf 878307492667850806) (lf 9003001993354556440618) (lf 1564815)) (node (lf 113812943986823) (lf 136347495333928) (lf 113812943986823) (lf 113812943986823)) (node (lf 16846266603) (lf 909801897895477256) (lf 16846266603) (lf 16846266603)) (node (lf 3326245) (lf 1044928581165465608) (lf 3326245) (lf 3326245))) (node (node (lf 12550758539) (lf 1008923977362178134) (lf 1044946176572997688) (lf 12550758539)) (node (lf 8781650092016033906830) (lf 8264979110216524578862) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255332403) (lf 891802892548751396) (lf 8255332403) (lf 8255332403)) (node (lf 3457359) (lf 6567788564747913576460) (lf 3457359) (lf 3457359)))) (node (node (node (lf 109960827576454) (lf 89619861766160) (lf 9002758795676143108132) (lf 109960827576454)) (node (lf 101717107957927) (lf 9150449830861283524624) (lf 1098987168514900038) (lf 101717107957927)) (node (lf 6510321755) (lf 9150666024534118629430) (lf 6510321755) (lf 6510321755)) (node (lf 68727329235005) (lf 122608163684412) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14429642887) (lf 131952334995496) (lf 801731999043043366) (lf 14429642887)) (node (lf 16980123837) (lf 1116994970222805020) (lf 16980123837) (lf 16980123837)) (node (lf 6778560549) (lf 8265105228598277226574) (lf 6778560549) (lf 6778560549)) (node (lf 17249050817) (lf 129755190755416) (lf 17249050817) (lf 17249050817))) (node (node (lf 319523) (lf 864793393975787578) (lf 9002857882564526833714) (lf 319523)) (node (lf 1477229061188665352) (lf 900825483422728232) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 139104396091621) (lf 1004393985764278284) (lf 139104396091621) (lf 139104396091621)) (node (lf 3162419) (lf 1044936277746974728) (lf 3162419) (lf 3162419))) (node (node (lf 1941645) (lf 1117015865977405536) (lf 7453367414664683094076) (lf 1941645)) (node (lf 131956429357200) (lf 9298167915131978907694) (lf 131956429357200) (lf 131956429357200)) (node (lf 13724918087124272316468) (lf 1098968476817285156) (lf 13724918087124272316468) (lf 13724918087124272316468)) (node (lf 3391835) (lf 1044932979480477708) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548871) (lf 3285391) (lf 8707709956493916209164) (lf 548871)) (node (lf 1581201) (lf 837748699420753936) (lf 990895278289256508) (lf 1581201)) (node (lf 134155184259268) (lf 981890277923356724) (lf 134155184259268) (lf 134155184259268)) (node (lf 16577880247) (lf 1098983323579875366) (lf 16577880247) (lf 16577880247))) (node (node (lf 9887580933094851559428) (lf 1134996725959720976) (lf 9002839860469435924516) (lf 9887580933094851559428)) (node (lf 35737953542185) (lf 95660598951964) (lf 1062977069502005330) (lf 35737953542185)) (node (lf 778319) (lf 8043681241621995257920) (lf 778319) (lf 778319)) (node (lf 139104664395965) (lf 127556502937668) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 33537051025421) (lf 1008901984982138926) (lf 1044942876830105638) (lf 33537051025421)) (node (lf 141300197728441) (lf 1117010363385823260) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638257863) (lf 9298276025712291807322) (lf 15638257863) (lf 15638257863)) (node (lf 3211529) (lf 6789032397843495747592) (lf 3211529) (lf 3211529))) (node (node (lf 30239724199943) (lf 1080969474624847936) (lf 9003001997752602951730) (lf 30239724199943)) (node (lf 1053955576127045770) (lf 981902372551442472) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8855513644349823500462) (lf 76972190007308) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3408193) (lf 9002902895471056437256) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1105927) (lf 3449251) (lf 7748542315054057996300) (lf 1105927)) (node (lf 1089973376620322978) (lf 8264925050528321617936) (lf 7748542345840383574084) (lf 1089973376620322978)) (node (lf 53332287348809) (lf 981902372551442484) (lf 53332287348809) (lf 53332287348809)) (node (lf 141303956283577) (lf 1004411580500721714) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 7600842263877932630150) (lf 113262784528412) (lf 9002893903664964468772) (lf 7600842263877932630150)) (node (lf 103916399648939) (lf 864786790262095900) (lf 103916399648939) (lf 103916399648939)) (node (lf 843877) (lf 8265123235300205346880) (lf 843877) (lf 843877)) (node (lf 2105591) (lf 1098987168514957382) (lf 2105591) (lf 2105591))) (node (node (lf 1319067) (lf 117660831105076) (lf 7453313361573549899818) (lf 1319067)) (node (lf 11953940559313576148996) (lf 1008901980485435432) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1117024664621465828) (lf 860285394489851912) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3490077) (lf 1044925282630533128) (lf 3490077) (lf 3490077))) (node (node (lf 1333096278779019300) (lf 963883583041880142) (lf 882806687940509752) (lf 1333096278779019300)) (node (lf 1695823) (lf 837765192095268910) (lf 1695823) (lf 1695823)) (node (lf 17248952557) (lf 860280998322323492) (lf 17248952557) (lf 17248952557)) (node (lf 3293511) (lf 6567779557548658819084) (lf 3293511) (lf 3293511)))) (node (node (node (lf 22541129293831) (lf 3441023) (lf 1062977064804384780) (lf 22541129293831)) (node (lf 11363716799950764785700) (lf 7379517363785671557136) (lf 1062977068562481220) (lf 11363716799950764785700)) (node (lf 121510733373595) (lf 8043645207327418089526) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599003) (lf 1062954527768805432) (lf 16980599003) (lf 16980599003))) (node (node (lf 3422740499) (lf 100066497314856) (lf 8707854084876131860516) (lf 3422740499)) (node (lf 35738222026781) (lf 131948911951900) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925315) (lf 8855401035659521736776) (lf 1925315) (lf 1925315)) (node (lf 8658067569) (lf 115455096979538) (lf 8658067569) (lf 8658067569))) (node (node (lf 2214830097) (lf 963877534855512118) (lf 7453313365971596410930) (lf 2214830097)) (node (lf 127007486173319) (lf 963870381587218472) (lf 127007486173319) (lf 127007486173319)) (node (lf 16040943787) (lf 122604674023432) (lf 16040943787) (lf 16040943787)) (node (lf 3326247) (lf 7305712368694143107080) (lf 3326247) (lf 3326247))) (node (node (lf 129204361715851) (lf 1135024764781297750) (lf 8707809059874974351416) (lf 129204361715851)) (node (lf 16175079631) (lf 9150449847353957941294) (lf 16175079631) (lf 16175079631)) (node (lf 16443662547) (lf 945846088077295652) (lf 16443662547) (lf 16443662547)) (node (lf 3195219) (lf 7453232280287582666764) (lf 3195219) (lf 3195219)))) (node (node (node (lf 2885902347) (lf 837759150552727568) (lf 6789203550022498926628) (lf 2885902347)) (node (lf 135802102669479) (lf 8043681215233716191248) (lf 1099005865715728454) (lf 135802102669479)) (node (lf 6241869853) (lf 8043645209526441345082) (lf 6241869853) (lf 6241869853)) (node (lf 114852675792889672658288700) (lf 1099000917242314812) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12416376969) (lf 138549404860456) (lf 6936804525309719674918) (lf 12416376969)) (node (lf 516155) (lf 963875879145439260) (lf 516155) (lf 516155)) (node (lf 15638241445) (lf 8265123242996786741326) (lf 15638241445) (lf 15638241445)) (node (lf 17248952545) (lf 127558113550428) (lf 17248952545) (lf 17248952545))) (node (node (lf 1368227) (lf 963877535123947578) (lf 882803389405626418) (lf 1368227)) (node (lf 15638012103) (lf 1008911876090232872) (lf 15638012103) (lf 15638012103)) (node (lf 1135039063399416036) (lf 828739303625916428) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3375413) (lf 7305757404690416893960) (lf 3375413) (lf 3375413))) (node (node (lf 1433647) (lf 1117024662070427760) (lf 1044942878306500668) (lf 1433647)) (node (lf 12470512451469747699730) (lf 837769590141796404) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712114419) (lf 860288695038050342) (lf 16712114419) (lf 16712114419)) (node (lf 3342685) (lf 7231952416195958210572) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 1138823) (lf 3457393) (lf 7748515293456293724172) (lf 1138823)) (node (lf 131954281660560) (lf 981863889644093456) (lf 1044956072446230588) (lf 131954281660560)) (node (lf 48934106587159) (lf 1135012667535654964) (lf 48934106587159) (lf 48934106587159)) (node (lf 9150697582724241866934) (lf 1004410480452206634) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1140973575) (lf 95668450738204) (lf 846766895805202468) (lf 1140973575)) (node (lf 12953526455) (lf 105557411561500) (lf 129757942218840) (lf 12953526455)) (node (lf 1827023) (lf 9298059838636526469184) (lf 1827023) (lf 1827023)) (node (lf 9445872513900345000124) (lf 1062972120760156228) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10478164982626875817996) (lf 1116999921649516590) (lf 1044946175365038118) (lf 10478164982626875817996)) (node (lf 17248559289) (lf 1117012562409111580) (lf 17248559289) (lf 17248559289)) (node (lf 16577781959) (lf 9298276037806919712880) (lf 16577781959) (lf 16577781959)) (node (lf 3244301) (lf 630578720528236552) (lf 3244301) (lf 3244301))) (node (node (lf 127005875364007) (lf 1135012670153392192) (lf 7231970454783723536440) (lf 127005875364007)) (node (lf 7315480645) (lf 1135024762163740712) (lf 7315480645) (lf 7315480645)) (node (lf 202317723713644) (lf 127556167761932) (lf 202317723713644) (lf 202317723713644)) (node (lf 3522881) (lf 8707773004689676255240) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4765048839) (lf 3187075) (lf 8707773006888699510796) (lf 4765048839)) (node (lf 31339638579237) (lf 819734300642934800) (lf 8707773037675025088580) (lf 31339638579237)) (node (lf 1549291054346977352) (lf 1008926169741606964) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 9445854497302812360888) (lf 127556168073266) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1224988445433233416) (lf 123156241842204) (lf 1044943976207532068) (lf 1224988445433233416)) (node (lf 138001394393243) (lf 1008901980485435420) (lf 138001394393243) (lf 138001394393243)) (node (lf 942187) (lf 8855446067257749012544) (lf 942187) (lf 942187)) (node (lf 2056439) (lf 122609103208522) (lf 2056439) (lf 2056439))) (node (node (lf 1826977) (lf 131952334995508) (lf 7305793452179133595690) (lf 1826977)) (node (lf 47834058006599) (lf 100059182432296) (lf 47834058006599) (lf 47834058006599)) (node (lf 1117024664621449416) (lf 846751503112175624) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3473695) (lf 6936723444023752441864) (lf 3473695) (lf 3473695))) (node (node (lf 1400875) (lf 1080977171206242382) (lf 9002893914660080746552) (lf 1400875)) (node (lf 12322920488879339945998) (lf 1008901980485484590) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 17248952553) (lf 828752497765449764) (lf 17248952553) (lf 17248952553)) (node (lf 3244363) (lf 7305649320498383061004) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9740061023700435124228) (lf 113262784528419) (lf 6789149506826970382372) (lf 9740061023700435124228)) (node (lf 31339772698647) (lf 7379535378184181071888) (lf 1044946177512521798) (lf 31339772698647)) (node (lf 138003407855771) (lf 9298023804341949300790) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846250203) (lf 882810542942093372) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570453523) (lf 107215269134376) (lf 9003074047650059616292) (lf 5570453523)) (node (lf 68723570860061) (lf 900819985864507420) (lf 68723570860061) (lf 68723570860061)) (node (lf 1597603) (lf 9298140907827865796680) (lf 1597603) (lf 1597603)) (node (lf 8658034785) (lf 127558315819090) (lf 8658034785) (lf 8658034785))) (node (node (lf 6509830161) (lf 1008906378532118582) (lf 1044936280565547058) (lf 6509830161)) (node (lf 8486430125394151096454) (lf 1116992771199516712) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9224444023324234301610) (lf 127558315212808) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3244331) (lf 8707664918298619166728) (lf 3244331) (lf 3244331))) (node (node (lf 1400973) (lf 1008926176385433690) (lf 1098979471933505592) (lf 1400973)) (node (lf 15101141137) (lf 9298059828740921819182) (lf 15101141137) (lf 15101141137)) (node (lf 16846315731) (lf 122606553071652) (lf 16846315731) (lf 16846315731)) (node (lf 3342675) (lf 8707610877302113878028) (lf 3342675) (lf 3342675)))) (node (node (node (lf 11476770955) (lf 900827137522073616) (lf 7748434241857140441124) (lf 11476770955)) (node (lf 7010591510958326464662) (lf 9298059812248247402512) (lf 990902974870650954) (lf 7010591510958326464662)) (node (lf 68725987057693) (lf 9298023806540972556346) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067245805) (lf 909834883244310596) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12416458889) (lf 819750800632234030) (lf 8117396146029278461990) (lf 12416458889)) (node (lf 1564859) (lf 1116998268757737500) (lf 1564859) (lf 1564859)) (node (lf 16443547845) (lf 9298276019115222040654) (lf 16443547845) (lf 16443547845)) (node (lf 3162371) (lf 1099000919389798492) (lf 3162371) (lf 3162371))) (node (node (lf 55528894308389) (lf 1080971125435793466) (lf 9002893911361545863218) (lf 55528894308389)) (node (lf 13490495625) (lf 927851479636181032) (lf 13490495625) (lf 13490495625)) (node (lf 7584211023) (lf 882810539720867852) (lf 7584211023) (lf 7584211023)) (node (lf 3408183) (lf 8117414143935113560072) (lf 3408183) (lf 3408183))) (node (node (lf 11142328850567594819598) (lf 79167521783824) (lf 891816086218522684) (lf 11142328850567594819598)) (node (lf 16309248211) (lf 1116992771199516724) (lf 16309248211) (lf 16309248211)) (node (lf 16712114405) (lf 882796792805621798) (lf 16712114405) (lf 16712114405)) (node (lf 3440993) (lf 828739303156154380) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1597579) (lf 3178869) (lf 8707745985290935238668) (lf 1597579)) (node (lf 63225878437907) (lf 1134986279256391696) (lf 1099005865044639804) (lf 63225878437907)) (node (lf 103367511432038939215052822) (lf 1008916274136809524) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13872528070710259515480) (lf 122606955724842) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 9731956875) (lf 100066497314844) (lf 9002857874867945439268) (lf 9731956875)) (node (lf 136352328261814) (lf 119852807553052) (lf 1099008067020685420) (lf 136352328261814)) (node (lf 12986944728738600517664) (lf 8855365002464456196160) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1056891) (lf 945864779774967878) (lf 1056891) (lf 1056891))) (node (node (lf 10478164998020239958028) (lf 100060054863924) (lf 1044956070969835558) (lf 10478164998020239958028)) (node (lf 581699) (lf 1135039055815114780) (lf 581699) (lf 581699)) (node (lf 136905372803303) (lf 860264503768612872) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457297) (lf 6125057697579801018376) (lf 3457297) (lf 3457297))) (node (node (lf 1035927981531652258) (lf 963880284506996808) (lf 846777890921480248) (lf 1035927981531652258)) (node (lf 7315480589) (lf 1135026961187029032) (lf 7315480589) (lf 7315480589)) (node (lf 132507192107241) (lf 1062926485121916940) (lf 132507192107241) (lf 132507192107241)) (node (lf 3227973) (lf 1098953083654438920) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355786375) (lf 3416479) (lf 8707809035685718540300) (lf 13355786375)) (node (lf 64324987412517) (lf 927820693310439440) (lf 8707809066472044118084) (lf 64324987412517)) (node (lf 1794139) (lf 1117015860944044084) (lf 1794139) (lf 1794139)) (node (lf 1153058410180968632) (lf 846777891391242296) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 9731956873) (lf 136350381572124) (lf 1044946175230820388) (lf 9731956873)) (node (lf 138001260044443) (lf 100059182432284) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990885) (lf 9298239982621621616704) (lf 1990885) (lf 1990885)) (node (lf 2023663) (lf 127556906377290) (lf 2023663) (lf 2023663))) (node (node (lf 1826971) (lf 138551552344116) (lf 9002893906963499352106) (lf 1826971)) (node (lf 98531217821732469624815622) (lf 117653515960360) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315742763) (lf 1004410478170505224) (lf 7315742763) (lf 7315742763)) (node (lf 3195173) (lf 1044926382142177288) (lf 3195173) (lf 3195173))) (node (node (lf 10994736881380117200906) (lf 1135020368882270286) (lf 8707755016679445807160) (lf 10994736881380117200906)) (node (lf 13893197967) (lf 6863008546213539004462) (lf 13893197967) (lf 13893197967)) (node (lf 7986913395) (lf 882810541331480612) (lf 7986913395) (lf 7986913395)) (node (lf 3490125) (lf 8117306059743079727116) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9740205152083120300036) (lf 89619861667856) (lf 747687704002871332) (lf 9740205152083120300036)) (node (lf 65424633159703) (lf 7896071233846752313360) (lf 9002956972751445442630) (lf 65424633159703)) (node (lf 9224371956933029675162) (lf 9298086854736732602422) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2072701) (lf 909830485197799484) (lf 2072701) (lf 2072701))) (node (node (lf 1237127) (lf 117658683621416) (lf 1044928583178731558) (lf 1237127)) (node (lf 68723570810909) (lf 900822184887795740) (lf 68723570810909) (lf 68723570810909)) (node (lf 7315693637) (lf 9150666034429723279432) (lf 7315693637) (lf 7315693637)) (node (lf 8657838145) (lf 120952655151192) (lf 8657838145) (lf 8657838145))) (node (node (lf 1843361) (lf 1116992774085738550) (lf 7453331380370105925682) (lf 1843361)) (node (lf 48933166964805) (lf 1008908577555300392) (lf 48933166964805) (lf 48933166964805)) (node (lf 13429788193594314408036) (lf 1099000913752653832) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359023) (lf 7305739390291907379208) (lf 3359023) (lf 3359023))) (node (node (lf 1351821) (lf 1135026965952036954) (lf 1062977067757174840) (lf 1351821)) (node (lf 123159128375440) (lf 9150548926545760272430) (lf 123159128375440) (lf 123159128375440)) (node (lf 2007157) (lf 127556167958564) (lf 2007157) (lf 2007157)) (node (lf 3277145) (lf 6789203536828359393292) (lf 3277145) (lf 3277145)))) (node (node (node (lf 11476885643) (lf 981874338628845584) (lf 9002812838871671652388) (lf 11476885643)) (node (lf 9076653868811560468630) (lf 8265105194513416765456) (lf 1044956073385754698) (lf 9076653868811560468630)) (node (lf 139103322218715) (lf 9298059835337991585850) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067049149) (lf 945863680263340100) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 3959660571) (lf 900815593925050414) (lf 7231970444888118886438) (lf 3959660571)) (node (lf 35738222010401) (lf 1008916274136809500) (lf 35738222010401) (lf 35738222010401)) (node (lf 1892455) (lf 9298140915524447191126) (lf 1892455) (lf 1892455)) (node (lf 3252619) (lf 134155989409908) (lf 3252619) (lf 3252619))) (node (node (lf 88255274414891845003001860) (lf 927847087293972544) (lf 9002902918560800620594) (lf 88255274414891845003001860)) (node (lf 6107553867) (lf 1080973869248479272) (lf 6107553867) (lf 6107553867)) (node (lf 16175194343) (lf 891789698409218060) (lf 16175194343) (lf 16175194343)) (node (lf 3522871) (lf 7453367386077380771848) (lf 3522871) (lf 3522871))) (node (node (lf 11745419407) (lf 900799095143366672) (lf 9002902924058358759484) (lf 11745419407)) (node (lf 1810643) (lf 963872580610506804) (lf 1810643) (lf 1810643)) (node (lf 8121147479) (lf 91265841168422) (lf 8121147479) (lf 8121147479)) (node (lf 3539297) (lf 9002839847275296391180) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 286725) (lf 3359079) (lf 846753701665669132) (lf 286725)) (node (lf 1433745) (lf 783705503087001616) (lf 9002920938456868274236) (lf 1433745)) (node (lf 1810629) (lf 900825483422728244) (lf 1810629) (lf 1810629)) (node (lf 16712130775) (lf 127558315458598) (lf 16712130775) (lf 16712130775))) (node (node (lf 15944059559947) (lf 1080971122617221136) (lf 8117396144929766834212) (lf 15944059559947)) (node (lf 35737953558569) (lf 8855419019271705673744) (lf 1098993765584666706) (lf 35737953558569)) (node (lf 794719) (lf 9298276008120105762874) (lf 794719) (lf 794719)) (node (lf 141304224522429) (lf 990899676537126980) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14698111115) (lf 963877534318641198) (lf 7305793449980110340134) (lf 14698111115)) (node (lf 11806492703664705601568) (lf 981902372551442460) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13208400242012120989734) (lf 9298167939321234718810) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3416479) (lf 6051162634893771505672) (lf 3416479) (lf 3416479))) (node (node (lf 25841275035655) (lf 981891934036115520) (lf 127555294920754) (lf 25841275035655)) (node (lf 129207314768011) (lf 1008919572671741992) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040911055) (lf 945832893937762316) (lf 16040911055) (lf 16040911055)) (node (lf 3506491) (lf 9002893888271801679880) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483134469) (lf 3252619) (lf 1044943974596919308) (lf 2483134469)) (node (lf 92487031319406406267060242) (lf 7600842263873569800208) (lf 1044943978355015748) (lf 92487031319406406267060242)) (node (lf 1108007568553951382) (lf 1080977167783411764) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905775554745) (lf 882810542271004722) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 11745222791) (lf 107215269134364) (lf 8117450188125295378468) (lf 11745222791)) (node (lf 67623924949035) (lf 95661001654300) (lf 67623924949035) (lf 67623924949035)) (node (lf 15101304993) (lf 8855401031261475225664) (lf 15101304993) (lf 15101304993)) (node (lf 974959) (lf 127556637941830) (lf 974959) (lf 974959))) (node (node (lf 188431) (lf 109964249595956) (lf 6936777505910978658346) (lf 188431)) (node (lf 1663171) (lf 900815587817930792) (lf 1663171) (lf 1663171)) (node (lf 136904835899593) (lf 860278797419986952) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391773) (lf 7305649318299359805448) (lf 3391773) (lf 3391773))) (node (node (lf 22542605918217) (lf 1117002669690388552) (lf 7305793459875714990136) (lf 22542605918217)) (node (lf 1495254456089526340) (lf 1135039055815114792) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 141303419347177) (lf 860278799299035172) (lf 141303419347177) (lf 141303419347177)) (node (lf 3211591) (lf 1099005861554978824) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13356032135) (lf 3359103) (lf 1098955282677694476) (lf 13356032135)) (node (lf 11363464596172608782372) (lf 1116971880478572560) (lf 1098986069003272260) (lf 11363464596172608782372)) (node (lf 104576584825608357357895706) (lf 7084387493895012302902) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255135803) (lf 127556168122424) (lf 8255135803) (lf 8255135803))) (node (node (lf 1187981) (lf 10939170856) (lf 1062939679261392932) (lf 1187981)) (node (lf 9224227823600260169882) (lf 117653515960348) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892547) (lf 9298086864632337252424) (lf 1892547) (lf 1892547)) (node (lf 9445859000902036996286) (lf 1098989372571549770) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1826959) (lf 900827140072210486) (lf 6936804531906789441586) (lf 1826959)) (node (lf 127008023060679) (lf 138546787024936) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906726091) (lf 945830694914506760) (lf 15906726091) (lf 15906726091)) (node (lf 3162407) (lf 6789203534629336137736) (lf 3162407) (lf 3162407))) (node (node (lf 15772115115) (lf 1080981571400237142) (lf 8707773031077955321912) (lf 15772115115)) (node (lf 15101190345) (lf 7379562416274619760686) (lf 15101190345) (lf 15101190345)) (node (lf 7718199347) (lf 1004411579561197604) (lf 7718199347) (lf 7718199347)) (node (lf 3490127) (lf 6789149493632830849036) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1138699) (lf 107212047810576) (lf 6936741473815424745508) (lf 1138699)) (node (lf 101717107957911) (lf 9298023783451228373008) (lf 1044956073117319238) (lf 101717107957911)) (node (lf 68725987057755) (lf 9298239977124063477814) (lf 68725987057755) (lf 68725987057755)) (node (lf 68726792364093) (lf 127556168155196) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14429905047) (lf 131954482479144) (lf 1044932981225308198) (lf 14429905047)) (node (lf 138551351550138) (lf 1135009369000722460) (lf 138551351550138) (lf 138551351550138)) (node (lf 15906709733) (lf 8855401038958056620110) (lf 15906709733) (lf 15906709733)) (node (lf 17249018097) (lf 129749620613208) (lf 17249018097) (lf 17249018097))) (node (node (lf 352291) (lf 878307492936286266) (lf 7305793456577180106802) (lf 352291)) (node (lf 13490512069) (lf 927847081589604392) (lf 13490512069) (lf 13490512069)) (node (lf 16175177957) (lf 765688908842614796) (lf 16175177957) (lf 16175177957)) (node (lf 3227955) (lf 8707691939896383438856) (lf 3227955) (lf 3227955))) (node (node (lf 15906349221) (lf 1135030262339436640) (lf 7748515319844572790844) (lf 15906349221)) (node (lf 1728595) (lf 9150666020136072118318) (lf 1728595) (lf 1728595)) (node (lf 13724936101522781798452) (lf 1099000915631702052) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 3473755) (lf 8707664920497642422284) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 155659) (lf 3375473) (lf 9002857861673805905932) (lf 155659)) (node (lf 1974465) (lf 864770297587630096) (lf 127555966009404) (lf 1974465)) (node (lf 1761367) (lf 1008911876090232884) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 1099000915765919782) (lf 16577781975) (lf 16577781975))) (node (node (lf 9664831626) (lf 1135014318145765392) (lf 7231970443788607258660) (lf 9664831626)) (node (lf 66524816023605) (lf 3489988636) (lf 127558113525848) (lf 66524816023605)) (node (lf 1843423) (lf 8265042170506912530496) (lf 1843423) (lf 1843423)) (node (lf 139104127525053) (lf 127558315704388) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 33537319477261) (lf 1008913530592428078) (lf 8707745999584586399782) (lf 33537319477261)) (node (lf 12953559201) (lf 1135024762163740700) (lf 12953559201) (lf 12953559201)) (node (lf 15638257831) (lf 9150666047623862812768) (lf 15638257831) (lf 15638257831)) (node (lf 3260681) (lf 6936606350433440595976) (lf 3260681) (lf 3260681))) (node (node (lf 88858040197222780681601030) (lf 1080971125838446656) (lf 1062977067354521650) (lf 88858040197222780681601030)) (node (lf 1053962173196812426) (lf 1008923970718318632) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1974385) (lf 990896930777956364) (lf 1974385) (lf 1974385)) (node (lf 3440961) (lf 909801897425715208) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1006706695) (lf 3473785) (lf 909804096448970764) (lf 1006706695)) (node (lf 133053122240674) (lf 8855220860888101011472) (lf 909834882774548548) (lf 133053122240674)) (node (lf 66526963769431) (lf 1008923970718318644) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905641238713) (lf 1004418177570586674) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1187857) (lf 117660831105052) (lf 7453376408669798318116) (lf 1187857)) (node (lf 103916399648923) (lf 900815587817930780) (lf 103916399648923) (lf 103916399648923)) (node (lf 942181) (lf 8855419045659984740416) (lf 942181) (lf 942181)) (node (lf 2105583) (lf 1099000917913403462) (lf 2105583) (lf 2105583))) (node (node (lf 1319063) (lf 119859854393396) (lf 1044936280028676138) (lf 1319063)) (node (lf 15369576645) (lf 1080959575597105192) (lf 15369576645) (lf 15369576645)) (node (lf 1080992019110461640) (lf 801715506838388744) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3522845) (lf 8707601867903835865096) (lf 3522845) (lf 3522845))) (node (node (lf 1333088032240467976) (lf 981897979403911246) (lf 8117450199120411656248) (lf 1333088032240467976)) (node (lf 61028197556295) (lf 864786790262145070) (lf 61028197556295) (lf 61028197556295)) (node (lf 17248952557) (lf 860285396368900132) (lf 17248952557) (lf 17248952557)) (node (lf 3342663) (lf 6789140486433576091660) (lf 3342663) (lf 3342663)))) (node (node (node (lf 22541129293829) (lf 3473791) (lf 1099005861823414284) (lf 22541129293829)) (node (lf 11363716799950966136868) (lf 8043600150440423374864) (lf 1099005865581510724) (lf 11363716799950966136868)) (node (lf 138003542139035) (lf 8265006136212335362102) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980598971) (lf 1062972119954849848) (lf 16980598971) (lf 16980598971))) (node (node (lf 5570224147) (lf 107214597963816) (lf 9003001990056021557284) (lf 5570224147)) (node (lf 68723839311931) (lf 136347495333916) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925283) (lf 9298122893429356281928) (lf 1925283) (lf 1925283)) (node (lf 8658067553) (lf 990907373118521426) (lf 8658067553) (lf 8658067553))) (node (node (lf 4362346525) (lf 981884785264377910) (lf 7748461271151486107698) (lf 4362346525)) (node (lf 127008023044231) (lf 981884780365135912) (lf 127008023044231) (lf 127008023044231)) (node (lf 16846250187) (lf 1004423672310235144) (lf 16846250187) (lf 16846250187)) (node (lf 3424553) (lf 801715506368626696) (lf 3424553) (lf 3424553))) (node (node (lf 8633913991695749628042) (lf 1135024766928781398) (lf 990893079266000952) (lf 8633913991695749628042)) (node (lf 15101190289) (lf 9298023799943902789678) (lf 15101190289) (lf 15101190289)) (node (lf 16443662515) (lf 1004418176631062564) (lf 16443662515) (lf 16443662515)) (node (lf 3227987) (lf 747674509863337996) (lf 3227987) (lf 3227987)))) (node (node (node (lf 5033517067) (lf 878304191582781456) (lf 6936777502612443775012) (lf 5033517067)) (node (lf 135802102669463) (lf 8265042144118633463824) (lf 1044950575827533898) (lf 135802102669463)) (node (lf 68725718605853) (lf 8265006138411358617658) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672121417788) (lf 891820484734795844) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1319049) (lf 138551552344104) (lf 7231952430489609371686) (lf 1319049)) (node (lf 516151) (lf 981890277923356700) (lf 516151) (lf 516151)) (node (lf 16443613413) (lf 9150566958536455831630) (lf 16443613413) (lf 16443613413)) (node (lf 17248952513) (lf 127558315901020) (lf 17248952513) (lf 17248952513))) (node (node (lf 1400995) (lf 1008908582051905594) (lf 8117450195821876772914) (lf 1400995)) (node (lf 13490512009) (lf 1080969471201902632) (lf 13490512009) (lf 13490512009)) (node (lf 1957999) (lf 1004403881369075724) (lf 1957999) (lf 1957999)) (node (lf 3391797) (lf 7453331357280361742344) (lf 3391797) (lf 3391797))) (node (node (lf 25841409253391) (lf 1135039058432458864) (lf 8707746011679214305340) (lf 25841409253391)) (node (lf 12470512453668770955282) (lf 864791188308672564) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16980549875) (lf 860290894061338662) (lf 16980549875) (lf 16980549875)) (node (lf 3318163) (lf 7305739392490930634764) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 882782498684698636) (lf 1335431)) (node (lf 1466419) (lf 1008885487810969616) (lf 8707854098070271393852) (lf 1466419)) (node (lf 65426915254343) (lf 927851479636181044) (lf 65426915254343) (lf 65426915254343)) (node (lf 2039929) (lf 1004411579963850794) (lf 2039929) (lf 2039929))) (node (node (lf 3154255887) (lf 107214061027356) (lf 8117414159328276348964) (lf 3154255887)) (node (lf 136902151184567) (lf 109955994943516) (lf 134155988795480) (lf 136902151184567)) (node (lf 1843297) (lf 7896134310629814681664) (lf 1843297) (lf 1843297)) (node (lf 9445872513899808129212) (lf 1098986074036666436) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10478164998020239958042) (lf 1135002774548742190) (lf 8707773021182350671910) (lf 10478164998020239958042)) (node (lf 9445602264933595545760) (lf 1135026961187029020) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16577781927) (lf 122606552866852) (lf 16577781927) (lf 16577781927)) (node (lf 3375377) (lf 8117197971152999383048) (lf 3375377) (lf 3375377))) (node (node (lf 127005338427527) (lf 1135014321366990912) (lf 7305757431078695960632) (lf 127005338427527)) (node (lf 5033730061) (lf 1008926169741606952) (lf 5033730061) (lf 5033730061)) (node (lf 1657395039200723052) (lf 127552744841228) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3547567) (lf 990866690986934280) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597689991) (lf 3219847) (lf 9002920912068589207564) (lf 9597689991)) (node (lf 64325255864371) (lf 837748699420852240) (lf 9002920942854914785348) (lf 64325255864371)) (node (lf 1549304248956297302) (lf 1080983764853276724) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 1153058410315284664) (lf 1098983324385181746) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1224996691971784716) (lf 123158389325852) (lf 7748542328248197529636) (lf 1224996691971784716)) (node (lf 102816351084699) (lf 1080959575597105180) (lf 102816351084699) (lf 102816351084699)) (node (lf 106994141370981130044981282) (lf 9150593972437638709312) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056431) (lf 990902981514461258) (lf 2056431) (lf 2056431))) (node (node (lf 1269911) (lf 131954482479156) (lf 882798991359115306) (lf 1269911)) (node (lf 98531217821735768226848834) (lf 102258474123304) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1925227) (lf 1004406080123928584) (lf 1925227) (lf 1925227)) (node (lf 3490079) (lf 7231871349203642138632) (lf 3490079) (lf 3490079))) (node (node (lf 58827831894059) (lf 1117005968225271886) (lf 7453376419664914595896) (lf 58827831894059)) (node (lf 12322920488879339913230) (lf 1080959575597154350) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1974505) (lf 1004403882979688484) (lf 1974505) (lf 1974505)) (node (lf 3260747) (lf 7453223273088327909388) (lf 3260747) (lf 3260747)))) (node (node (node (lf 9740205138888510980100) (lf 131952334995523) (lf 6936723459416915230756) (lf 9740205138888510980100)) (node (lf 65424767508519) (lf 8043618164838932889616) (lf 8707773038774536716358) (lf 65424767508519)) (node (lf 138003407790235) (lf 8265042165009354391606) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846250171) (lf 882808887433527356) (lf 16846250171) (lf 16846250171))) (node (node (lf 10109185075051814371347) (lf 109962102112296) (lf 6567806593440074252326) (lf 10109185075051814371347)) (node (lf 35738221977629) (lf 1008906378532012060) (lf 35738221977629) (lf 35738221977629)) (node (lf 8929278100447367282850) (lf 8855446071655795523656) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034753) (lf 1062964968028889170) (lf 8658034753) (lf 8658034753))) (node (node (lf 6510092321) (lf 1008913531129298998) (lf 8707691962986127622194) (lf 6510092321)) (node (lf 8486466154191170060422) (lf 1135007169977434152) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941613) (lf 1062924286098661384) (lf 1941613) (lf 1941613)) (node (lf 3260715) (lf 9002812823478508863496) (lf 3260715) (lf 3260715))) (node (node (lf 1941675) (lf 1080983768276009050) (lf 1044956072177795128) (lf 1941675)) (node (lf 16174882961) (lf 8265069182209072152622) (lf 16174882961) (lf 16174882961)) (node (lf 16846315699) (lf 990896932388569124) (lf 16846315699) (lf 16846315699)) (node (lf 3424599) (lf 9002758782482003574796) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13624254603) (lf 927831143100301328) (lf 801730899531415588) (lf 13624254603)) (node (lf 9076653869361651925158) (lf 7896134284241535614992) (lf 127556905533514) (lf 9076653869361651925158)) (node (lf 8389369885) (lf 8265042167208377647162) (lf 8389369885) (lf 8389369885)) (node (lf 139105067245789) (lf 1004413780731969604) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 101165808402568) (lf 837765199141748782) (lf 1044936279760240678) (lf 101165808402568)) (node (lf 1564855) (lf 1135012667535654940) (lf 1564855) (lf 1564855)) (node (lf 16443547813) (lf 8265123247394833252438) (lf 16443547813) (lf 16443547813)) (node (lf 3187075) (lf 129757942898796) (lf 3187075) (lf 3187075))) (node (node (lf 10773132748219717271556) (lf 1116999922454822970) (lf 7453376416366379712562) (lf 10773132748219717271556)) (node (lf 15638012041) (lf 963880277192015912) (lf 15638012041) (lf 15638012041)) (node (lf 7584210991) (lf 882782499154460684) (lf 7584210991) (lf 7584210991)) (node (lf 3424567) (lf 1044938476770263048) (lf 3424567) (lf 3424567))) (node (node (lf 11745452199) (lf 783705503086903312) (lf 8117459208518689669180) (lf 11745452199)) (node (lf 1089990970954113218) (lf 1135007169977434164) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16980549861) (lf 1004410480183771174) (lf 16980549861) (lf 16980549861)) (node (lf 3473761) (lf 8117396131735627300876) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 106663500660870) (lf 3195253) (lf 9002893890470824935436) (lf 106663500660870)) (node (lf 92484965266054652776169490) (lf 783705503489703952) (lf 9003074060844199149628) (lf 92484965266054652776169490)) (node (lf 103367511432038389123694614) (lf 1080973869248479284) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13872528070710259515448) (lf 127556168007722) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 9731956871) (lf 107214597963804) (lf 7305793448880598712356) (lf 9731956871)) (node (lf 1531963) (lf 123151745089564) (lf 1531963) (lf 1531963)) (node (lf 106390194929471084095537184) (lf 9150512907644345892928) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1056879) (lf 108858027212870) (lf 1056879) (lf 1056879))) (node (node (lf 270363) (lf 107214597963828) (lf 8707854085975643488294) (lf 270363)) (node (lf 614467) (lf 1135043453861691420) (lf 614467) (lf 614467)) (node (lf 132506789404873) (lf 630578720997998600) (lf 132506789404873) (lf 132506789404873)) (node (lf 3490065) (lf 6567779555349635563528) (lf 3490065) (lf 3490065))) (node (node (lf 1035923583015338118) (lf 981894683016511560) (lf 8117414170323392626744) (lf 1035923583015338118)) (node (lf 7315628101) (lf 1080987063388209192) (lf 7315628101) (lf 7315628101)) (node (lf 16175194349) (lf 1062972117002059788) (lf 16175194349) (lf 16175194349)) (node (lf 3260741) (lf 1044956068956569608) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208351879) (lf 3441021) (lf 9002956940865608237068) (lf 11208351879)) (node (lf 33538930286629) (lf 963849490866274320) (lf 9002956971651933814852) (lf 33538930286629)) (node (lf 51133398278219) (lf 1135030259721961524) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056315) (lf 1004406083345154104) (lf 2056315) (lf 2056315))) (node (node (lf 1187983) (lf 136352529055772) (lf 8707773020082839044132) (lf 1187983)) (node (lf 7010609527555859234970) (lf 102258474123292) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876163) (lf 9298276011418640646208) (lf 1876163) (lf 1876163)) (node (lf 2023647) (lf 127558315753546) (lf 2023647) (lf 2023647))) (node (node (lf 1237135) (lf 837769597188259894) (lf 1044943976610185258) (lf 1237135)) (node (lf 98531217821735768159698950) (lf 119852807651368) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449960491) (lf 891817738707189768) (lf 7449960491) (lf 7449960491)) (node (lf 3227941) (lf 8707610875103090622472) (lf 3227941) (lf 3227941))) (node (node (lf 12550791339) (lf 981902377450422358) (lf 7748542339243313807416) (lf 12550791339)) (node (lf 16040714439) (lf 7084369475098456277038) (lf 16040714439) (lf 16040714439)) (node (lf 7852679251) (lf 882795693293994020) (lf 7852679251) (lf 7852679251)) (node (lf 3359055) (lf 1044925282898968588) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9731907719) (lf 107212047712272) (lf 8117315080136474017828) (lf 9731907719)) (node (lf 93696104730989123407855654) (lf 8043645186436697161744) (lf 990900775847395398) (lf 93696104730989123407855654)) (node (lf 9224371956933029609626) (lf 8265105215404137693238) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727732084797) (lf 1004418178241675324) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1499287) (lf 119857706909736) (lf 6789203551122010554406) (lf 1499287)) (node (lf 12953559227) (lf 981886979388424220) (lf 12953559227) (lf 12953559227)) (node (lf 7315693605) (lf 9298239987019668127816) (lf 7315693605) (lf 7315693605)) (node (lf 17249050873) (lf 15570821208) (lf 17249050873) (lf 17249050873))) (node (node (lf 15100813457) (lf 1116999922186387510) (lf 846774592386596914) (lf 15100813457)) (node (lf 40136939708425) (lf 1080966172666970152) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104396091627) (lf 860277698176778252) (lf 139104396091627) (lf 139104396091627)) (node (lf 3457327) (lf 7453313342881852227592) (lf 3457327) (lf 3457327))) (node (node (lf 1941669) (lf 1080987066810892384) (lf 1099005864776204344) (lf 1941669)) (node (lf 131955221397648) (lf 8855419035764380090414) (lf 131955221397648) (lf 131955221397648)) (node (lf 66528306159669) (lf 127554355453988) (lf 66528306159669) (lf 66528306159669)) (node (lf 3293529) (lf 6936777489418304241676) (lf 3293529) (lf 3293529)))) (node (node (node (lf 13624369291) (lf 981891930814890000) (lf 6936804524210208047140) (lf 13624369291)) (node (lf 1515577) (lf 8855401004873196158992) (lf 8707854105766852788298) (lf 1515577)) (node (lf 16980353243) (lf 8265105217603160948794) (lf 16980353243) (lf 16980353243)) (node (lf 141304224719085) (lf 1004418178778546244) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6107144219) (lf 900827139535339566) (lf 846767995316830246) (lf 6107144219)) (node (lf 70922862567481) (lf 1080973869248479260) (lf 70922862567481) (lf 70922862567481)) (node (lf 7449927751) (lf 8855446079352376918102) (lf 7449927751) (lf 7449927751)) (node (lf 3285391) (lf 134155988795487) (lf 3285391) (lf 3285391))) (node (node (lf 10773348927598900822020) (lf 927848738507571264) (lf 8707773027779420438578) (lf 10773348927598900822020)) (node (lf 99740291233317385788735498) (lf 1117002666804314152) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194319) (lf 1004411577950584844) (lf 16175194319) (lf 16175194319)) (node (lf 3359035) (lf 882780299661443080) (lf 3359035) (lf 3359035))) (node (node (lf 16040452263) (lf 981863889643995152) (lf 7748542341442337062972) (lf 16040452263)) (node (lf 16443400389) (lf 1008908577555300404) (lf 16443400389) (lf 16443400389)) (node (lf 8121147447) (lf 122606687289382) (lf 8121147447) (lf 8121147447)) (node (lf 3162467) (lf 7231970430594467725324) (lf 3162467) (lf 3162467)))))))
set_option maxRecDepth 524288 in
private def p39301 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x121c2ba83b7261f1664986c8090f7d4c2e325864909ad4c262a5858ca60f05b40cf530580ee0e32629c16d18a54c0e2a7838d0712006c32884d6a6030bcc0f18316a5ff13a4317852ca5fb049405b52fb81fe111a97cc5770b314bde2bb818503e94bd603b838ea5e719441fa845ca5e3121c0ab92e909424bbe3c987f98ff61fe2976c2ef050e4ba2975c2e50d254ba60ab8308a5cf0bbc0c2857703ea049c13152e581be056c14a80f6a5c7191c08182a8a5c315ec36352df89220bd432c86c6a5bb148431952db8be61a5296bc5d9045d4b4e282803506794b3e0d392c9a0de0164848c73d0e1b20dc386480786ee0192381c4d923a213b427384eb09d242148e991ad23aa00ac1d18ff52122474427591ad09ce474c3a187030f420e548e0880723a213ac8d684e723a60e8c7fa92c91ec24b36061808ea593474427591ad063613b4842802b097e12ec964835f259a46e231ec64f0d8d18e631e86ad0c714b361dc838ca5971b8434852c989b20cb2848d2c3212105e60b18178a58f058c013817ea587058c959c24502fd42460f0919c8f3b1e74405c827101541a612286630bcd201e1ca83a3238201dc7fa47d18c26039c13c47b3819201923b3c0730ecd1e9e3d988350e7505ee014816709ca05ea3b3c0710eab03bc07481488ea7175c32c82308e93184c07384268e6704ac3f2883d0e651bf6312862b0d8d1bee326845c86d30c9c1b4469b8a1e09ac02181a08d3303c4259c0eb02910da62a980810719014632b82c0800f001c02881dd06d2008c0f284b325ae4342259c4eb09e243421b4c05103ba009401187d080a34afc283802500424b0a003c369012e01440278099015e02440039090831f12542c583c4800f001c0ee84b280131a64355869a800f008c01281dd20d21e9c3a986fb0e9242a42db8dc1031e001c82c816d0a1e14bc1b6808f002a01dc0cf92b31531001e2db80250046001c00080090322427c27e92cc831f008c01290690f4e1d5437e8767259e42a46e092d3100e063c82c874d152e2a3454c836d256707fc1e2474d80ee023a0c7c0250046063c834474b82e24aca382c7050e9900260048007000214140c8833b0e961eb63f787aca123424495f50c78d52166442388099092203a3d2c8350f651bde37b87a4900f001c002823b25b520060f290c68ea320d43a847d183ca42aa3d3c007000614f40dd470981c2052237fc6ff0fa1141e27c870686d302bc9658369257e12ce25992d7259112ce95f802309d613c496343698132014404b836925964afc01280230012001c001800120b242a4834850f0b6e0794855853d03761d443a986f70df61f6440e87a70a0e14b4297861706da427c852833b067212b4259841121460ff4201843b214e42b423a85e28a0f008c01280af012e0da496592bf20d2001c00181e5215614f40dd87550dfa20043e787510dee207440490a9259e0494090802109b24b4c331855d011e01dc8508399022a429c3928709100e00940118009000e00141fe90a5214616fc1f684b70bc617f420885730a0d4b6e15085c104491da637f8768a5b31bec3d3436986d2009401192cb257e4b64962906983aa41a296cc1d520d54b563da88270f9d0da604b804f015e0da496592bf031e4b2496b80250046001c00180010b6e0794855853d03761d4c37d8749032213f4282909f259b0db4297418f804a008c0038003000212f426092c909d6139c83890ab0a7a06ec3a986fb0e92063c128822ea593009401190a903ca4b1e868808f00ee42f41cc840721954afe012802300424afc7d992d71f7d4b0e0ef901ca1230084011802525911c1e0b581808a7f1b342cc4369812e01440278099024a0484012802300420024003800300020da40c887490e961bec38187530f5a06ec0dc833b0a7a14fc15081130e4e1c1c408859521224b0c96692cf258b13ac96b509185420774012809700a2013c01092c7258a0dcc593820916f912c627684f909e649321b4c0250046001c0028003000212c425984fd0a0a06ec3a987550df61bf43a48767031e094c96592c306d20a84112823b21224b4c96a92d786460dcc19852d5a102427c856836d0b6e18bc29952d389d213ac8565091a152102c8694369a59a4b3c27581e121220da4968c5b70a5d4b3e0f0908ea59b078484c52cb804a008c01081dd259305ac95f8180a58f076c7ff52c583b6402a961c0250046008495f8fb31f7e3ed4191836d06614afe95f8fb309d63efa3a3c8350e8d4b063b388270ea94afe27684f920354af605d92bb8fee1c7640b871ca573039400f52b781c6007a95ac0dd003d314e02381a0860f0bac1834b5598a60a3c140828d16a9314e95a8c5305062dc295ac28505222d22959c5cf045d4ac695891af072e470a958c39b074246a2957c0df01ed4ab635886af064a0c9c1e252aba556471c1d191a8a5570e741cb91b2a54b0e8c8f25217a3b609148435009a01240341d09216a0130e8c1cf9008a0df058c0bd506da0da41bc95251659fbe3ec411e900ea0df41bc84e823522c94aa635986ab038a0b12836d06d048208cc11f907ca0df08dc121906ea54b41b495252a7803e1344118506da54e08ec122906ca54f423411c9158a54b41fc8a3823d23494a8e01f804302914a86950904507424a42950c3a3073e410294fc1570609) (ReplayFast.packedGroup 6 0x59c0dd431f863e0dfa250c48709410cde18e8336867b0c7419e426385de098a0c8c165032107d617881f484bf0bbc12f417d82c605f20dcc167037105fe0b1817e844f05a4113422582d20892110c16904411e5e175929e860b0bac182430385d60c0a180c2eb06010fb619083ec86730c7419c433b863a0cea19fc31d067d0fa619083e887d70c841f544438912110a223c489088d0ed624683b48e471e5c39147958f2e1e523bec7970ef91d8e3cb87628e431e5c390412b8ff604aa396c7fb0e591ef63fd87bc8f8f1fec3e347898ff61fa238fc7fb0e3d1d163c487448e271e2438940138fde004a3efc7ef0fbd1f4e3f787d2902b205c40a47c5902e1f123d8c8170f611d7e40b875e81af20b406b4771905a1dc23ebc82d0fad208641e883a8fcb20f43f247bb907a1eea3c0c83d0f011dbe41e876e8e73212439c470190921c023f1c8490fc51efe42487be8eff21243bf477390921dca406c80d10411f7640687dc8f6b209c3da4715904e1c523edc8370fb51cde41a87368deb20d437a47cb906a1f2a354c84f0d51211e42986a8900b212c354480390a21aa23ffc84d0d511ce642386a8896f200c25b47378ffe12da39ac805096d04ae39b812a8e631cd409547238e7204aa380c7310255035e39180d680271c0400946f98df2004a37ac6f500251c9e0a8848709421fcc41e8727273d4f3e1dc8390a567058c26d92b285530bb415442ab85da0aaa222c4890889106e245841a883f122c20f441d891610721d9c48d07650ede24683b687df0c841f7449f890e127a24dc48709351276243849ca75f12449d753a582ae4e929cac2f527291bee24886faa6e70bcc9b9537f891e4dfa9bdc16d26f54d76249935ca70b05bc9c2537585ea4dd2990c51926414f360aa9338a5d31b74974535b8a824d6a98fc327263d0fde2ec83f6a5eb0c9c97a52c789be4b1a3a9c1710ea54b8e17692e2a60b0c9c98252d3863a4b4a979c49125e5014617a805084070be410143c5892a0f12198c32306611166248845887230c9c1c8438b864e0e2a1c4c327071109de17b827684f70bdc13d427d85ee09f2163c2f5058d0b0617a82c0857f0bd415f41a182da06820cec16d0339068e0b681a2845705c4115422f82e208ba9e5c32907ed066e0b6819a86af0c941ab442b892610aa214c4930851109e249842684eb0bdc13a427985ee09e2116c171045908c60b88230839f05bc0e74359864a0d621aac32506a90d46192835086a70c941a9438d864e0e321c7c327071d108e2498422884b124c212431785e60c5a255c48f09551186248846088bb124422e445b8922116a22fc49108bd4eae19293aaa7070a649d344d589aa4e0a9e4c4f70e0d1d262498748a5af05c496b47d185ee1f4234dc16d0d354f1e27485f8a78b314c0d0850f06f14ef62048407277a41929e1c46f08ea30e461e849126fd4c8e28c9322a77b4ef482c419f897213b49d6819ea78313a429693bf898a17e23a7c82d0e9d1dde41687768303067425c8180a77b00949ddc5e506364ee63d08822a76f00fc1969306a76b145c2878634a767057407b53b18abe159426b53af820e1bea9d6c03b008e0de29d5c0470a320d62196c0a70146007a18dc31b06594ea62638019260d4e9e17b860901be09e29d2c4870dba127a9d1c48109554aa608292a8a71303849c453a1829e0b349cfc0fd022d4e76083809d02914e6e2738530a73305449cbc7fd022e1cbe3cb872ea72b193c16044a3890e128a2bdc57d0af6135a9c9c2f701be09d29c8c7f5105720b4415538f8a1e14b281bc395074640da9c6c6ad0d6a1a429c5c6e10ad21a4a9c4c4930c1e0d1c214538786f20ee41ac5385864e154c26b5383898e00640d05381891e057437184aa85870bd4161537f82ba12aa3adc7890eb54df69bc937b807606829bcc5170a261b1a9bbc1bf0581088e0b48222a6eb193c16152e18dc24b829b9c6e5062d1c463f78710a6e3056407b536f82da143c0ce4809812e0bbc2bb86d925ee16643aec8090eb94db604b81f4858b0bd4162536b85ea193c16253698d961784336536782ce01a40dc53658b12161426b4439882210e29b1c16700d206f2930c379077e0d62825d24306be498281acc4118724cfc6225019a06a4d8c80c839520954d8e81a9363072640729b1c399206b40d4818839f20254d8635a86ab0c754d7e366866ca6bb0384213524b87360e5c925535b82ce01bc0de47a18fde1e829acc12d026e03da9abc5b50b461b1a9aac17101ba0684262822ea6a70e7c1d08f1aa6a3130c262865a98a71464629534f89ce143c985534d85e61bc40b08316a6971b9434b53498db24d1e2bb93458fee4d0e40b88150b314d062bb82f1012e07ca99fc6cd0c86156c235866f267b165c41d883d10214cee3688304a673121c36c84a0a66f137c29e816700d24b1c0dd87510e754cd698586df0d8d4cce31486310d8d4cc6101807b01560e32997c06f03751d9641a8764a65b4cb40d581a920b14cb687781a721014cae99584e309be4942995d0ab09b642b2994c4d70bd615b2130c2ef04c14c9e386879aa5d30bac9745325864a01040558358a64705b402381ff033d4c861328c52a63f01dc1c5531d8f164c6e424875ca633121c2508115262f1fcc98ac83d0e4d4c4e07080f6a5cf17fc97353118db2)) (q (ReplayFast.packedGroup 6 0x584a36546f8e7605faa36c6e3109d4f166208a47159e022c0a686cd0ab651ac5dc820518260b6c9e2941ca8d7025c2bb9386a8d303f41668118a83b0b6ca0e5463948e2b3c045814d187a11cca338c41041e304c36e84a10fee0824a31546788e6022ca32c14d0db24f343fb871d016e0494967546397721c74a30543b85aa50eaa30c097016d517e35e8202a8bb11d436784a0a8b70b6c0d9470989261c22a2cc6d128af0c1c33793fd90421e323d8c7b10fed200e3e3880298430f541e78c2127fa30a2a2ac1572779514e1f8935ca7ab1b649ea93cca8631b6ca185451824a50d2a27c7450f45513698d8716a897191c1be8446a893070c2aa5447a56e09eaa22c09b076d06ce0a781b2a8871964230544181f6045aa1fc7f7024a1c7405b543d87e21182a1dc0fd08ea4e62a1cc0df04f150062ba9400a86f025ca1ac30727f602daa19c57728614f16a18878d0d464f12a18d411285f4fe42cb54158ab61b3423b80ff0c860df43379415088d50b633793f58e5e2112320c1030c8e0aaa2cdc59b0c824fd461e53d782324f5c05b542b8bde1a42a14c0531841166e3208c3d0b36304c0ab8c4505922b3c0d9c475277906be0d781b3030609fc1438bf5284f037c13d542580764c1aa11c72d0ef5507e9ea84a08b37083c2cd52fda5fa0462320c2c90b361bb4320941f2846304c5a286ed091e0f641e983cd148e3084614805302a6026405c87170e3a4c6c3df879106020c1c14381a50d3e2fd441e83b5076e0bdc5dc837d066a160461c8c310c9a184c363542385ca507ea0f8c44a843143c983541f968a166c1ec8a4707a630841e68c2901322b3c02982c908ee053404580b30e321c7498a8791023203f460182df182650763688306a83715d41da54198a320d5aa0bc0ff08de503e32184468b37166ca078c3d27ea0c44379540f9882166c36486e30de2503aa0ac7891085503e6098c450ab60b24567847728221e34a078790a80b0544a025413903216629cec1090cb2117a2cdc641273a504c5678b451882308416482e51826053c36d94110f261e2c3c8871f0efe20542ca92f90b322ee435182e3180603f41559337040e291c02980ba8b2b166c34f8594a827310462286cd0ab6166c408881b10421e545678c41188a156c36682c908ee19bc3228c0328220b7c6095411829e50329cecc41273a30f4a088c4527eb2b3c164815108e64fd2a08c6d90592156c23894110942054456754118fe61fdca07c821102a502a9cecc41273a2b3c16493eb148e053404593c30e3a1e44a068c1302c2213aa06c6db060d502e33794098d46165a9fdc71f0f25190656793fb187a11cc32054078dba0c1a320cacf27f630f40a8864105924fd2a02d3cd28074c5c08c53f5a7ea4ef636e93bca80302641da53e5a7ca16629ffc119262e12829fec575066a0eda9e1c3c7278602da9fdc15d0956120432053f98f2a206a9fbc15f09554fd61728c12a7d7057c42753e5a7da128a998c03900c919066228acf26622b3c3208c45168a0b249f58c130da2053c18387930f221fe438f8815094230f49f293f1148e4fce04580baa7cb014c9f28a46a7e30f641e78c4118524fbe2ba8598a7db1fe440c53eb968a31145678641041a291c0a68053040a083c5dc8c41012e1b3497c937d01714fa60b084aaa7cf1efc38b53e58422081c62093e3a5f22ee29f0c20917714f7e2bc81f4a7bb02e49be8598a7b7046405d93d78e3a1caa9d1c6ff0f3d4cbe16f8230a06b190c222464198424e8c9978c450c822b3c81a8c3d0d9e11d49eb53d9827e03da9ebc48705920b7c1068205041e300c5238bb918820bb407e93cd0aee1fc439c877f0b860aa29eac66f27a720843f953d1a79a4aec05c53c5904219ba81acc21206a4e8e9d18c12a73b31149ce8acea06b3084164816120694f0e04c8c28a7774eec182532fa65e304c9d18c20a77b0c1c9ddc7930ff212829dbc4ed0e0d4e8e6228acf26621b440a782c9060e1e4c3fc939d094230f2997c1db265d4e5e39c87f0807300dc01c81488027004c39a537789ce14b2997d32f188a30845679331273a30f49bb8063272e291a95ed2bd27994e7e0958802a72f054416482df041e300c62080fd272e4f329bbcc45159e056c99892e501ee03749bb539d878e0f4c1ea8c291882291c04c85750116156c366814d270f02dc2cb937d8e42206a9bbc20517ea2d145dc819b030a417c78e8409080e4ef483284e126594db627093baa6ab139c9c7532f8616308460982c9188a2b3c998932ea69f0d04214533188c64f0a997c27f188a1b44998815d265d4cee3218816a66309fc62286d1206a4cbe4298c3ca653026405c53198d9e11d424f5303902a165a81ac4ab08f60f1c1e98c29188215d481a52fb8bb208c2978c66d09b619ba976c327270d4b862779328a5bb05b49e2419f82da067a96dc16d26f94b3e0a89318a5870c9c99852a785164b9a94fc023259d492e0b693b6a0d3138c834485385d64bc2428c171254d213e24793a2909b12449ce484b873a492a424c64b25c120f6178936c90770be49bb483781be4d5241ac16d269d20b6175933a904f1504997481789124bea3fdc4e325851fbe36e92ec8fd30c9c981437f8c0a4b7210fc6df25b505a60b4821e82ef058c0bb430985d60c220f9c2f103e506f60b381bc8377) (q (ReplayFast.packedGroup 6 0x73aa96c7430e22016aa94cd272a520be417b84b9033954a6693833129fa0dcca94552b8dfe1eaaa94c6c102821acc09982f705e603dc20586330539549e246809b0255549602d873d8e1a1cf483755238fa61d0aa90c2f705f2146402381a2aa3f391c76f861b1df9547617b82f926dd546e2948632aa33151c97a5517802a023aa87cbf5022d542e2db83daaa0b008c27283632a0954261dc8368aa0b2d140bf54ff807a0d5a9b1c5470ad9202e405855c8007000c00281bd25820892398c75f0e6138361668c049c130a84702c53d26c51c5638a873e9c030d8c18d4abf95822afc1678ad09be71a3c1734ded8d661b0431d4de9805653226d3c50d06ad358e2e380d507d9349e17a82f729fe54246d38de90d660bdc36082f31ac6383411e8bef166a349c6f682930c6e06ba693c2f705e654246d38d631c1a08f42e08e05053a03cc30b8d270046544a6f7c80d0e81358ea848da705ee0bcc6b182352a0a37b26b1cde92a1637bc0f081e31ac638241d183a51be61014700550b85ee0bcc5f782f517da0b3455e5501aa0e0a72702d5011c1a138c2708e04aa0354046d384e5081637caa80c5071be613740ef8e089c0b369c2838df29bd3543c0798de88bcb17042f24de985ee543ca848da72a16185ca8082f51a4e008c1158de91c0a18bc706951589c61704a89c5e5104a1d140bf550faa161acc36086371bda54246d3950f0356381469382f905e60324a88c5b70429543ea8086b30266543c5a084090955543ea8595010be610245478b4708ea3802a86d2bb299d542ea8082f705e606bc14e8ded05120a2c59c55098e0e13b470255078d661b0431955018d660bdc36082f32a0637a4a838da72792383411b8ded0e0e540414e5507aa0637a417b82f3046a08f46f68e0d2a0b0a743178e04aa070bd417b822aaa0313b431954ff845637a2a7ec2f705f253ee01d819aa9f315dc2cb54f785b220b2a7ac2ed0c8a1ce2a79d4f3180e0b3c5fd54f385a60b6463554f1859e036c30082190502098441687730f1553be36d943582a650d261cc5d7187153b62ff8219050a097aa75c6450cdd53a6045814d0231539e27a8330a93315242b64c4581363112a2ec4670c861b3c0a8945d05ba5262a72c0230356138c12194e380b642440be54e18212196422e54df8dbe17cc31b549b8d9e526aa6ec6e90c6d536e04e809f003d4fee9fd8308a9b303f432282a8a9af0b8c9b554d58c2209f2a69c6cf08ce1282a68c1551771533e0aa84a2a99b180406d8262a85b11dca1654cb8f022012a64c4e506354f4e9e98672a85b0b54a1654c78fea1fdc41588150c461a9c2c854c58aea165aa01c15101fe11a4a01849ea9870fec23054c1a3ba186c94e442b81ce10aa93fc5fd0c4148c680c884b24620e8c93f54bfa4f241141cb9244962f11c42398465162d52f61f88422a5434a8492054bb86ee14ca9dcd3b90bc5525606d9494a97308ac836548b85561e043c6540782ae501aa39c4770ab61b340a8945d2916507a2cdc14d0d9a022c2cd45358e7251ca299c533097214d297ec14d0e3e1cb497e54b781160534a2e94b5a57602daa59c1bf058952c606d860102561dec1305479a8f202daa57c3f1084d52b627785f8a9570544a2e54a98c8619baa46d48d022d529e23884771631529635a875304f11f163e287f6a947183411852e384324b8aa50c2190551527e0738428a93b0384214549b893e52669e9866c8efb1df4423541f8d9e507aa4bc329064e116aa4ac60104c1524e3f884a08e471c8c3e45491846209e2a47d3f5023152363968786a85b03f4322942d0231522e3fb86a32605522623a8726a90f03849a75485842e09e2a41c3f10e9151fe35d8696a89f00e400f53eb8dc64faa9f8c7d70fe94f8e40a85949883128495d9460987b1f943f94c29852a4d32610c307182704645fac72d0f252ee604c80b6968b513c18d459b8ab651aa0d7c59b042206ba567c193003d06be5678c4128fe304c36d82eb0b3630f41e78c290aea081c5dc8b4501364fc44098819101e206c3a787c726361e5461081f525ee0c2461881a9034a2fd430981ae959f51fc609814f159d30f661e859b27c6055c1068c12a90315dc97b875d0b2d4f8e6208c3d159e1b642cd847309421fdc40a820727c551fe106859aa8fb014c2ca937d017551ee0a48271040551e638e8730a8ef1f943e05473901e165aa31c6f1095550a635686b50d2d4fce9a393cca7d31b8c3278696a7c30df43df83b4a78b182c36353c386fa31162bc83b49873174c3634c038f261fe42514a478cae0b1249cc3f108ba1ad4213459b948e2b3ca3189390b7216c41e68c2927c205340458099016e1c743c887170f7e166c2bc83b506fa30e41078c13283a311449dc64d08fa1a5a49cd463148e2b3c045814d0b363104601846308ee11b46228c390dc6193434b86950aae13bc2f793c317720be42ab86e3091e24ec49c81d70ac6135ca3b93790b12024410153c3a8d61b6c9f48c129807518c5238acf01164f146229473040a304c0a6859b168a4f0c38c931528d2300c32781bf058a03e408a53c3829a4fcc9e19428a8ef02dc38f947590321652a39d463278a31143718c41148e2b3c045814d0b362ee404b80b70e324c54a398c130db651a4a358c030aae193c2408696a8e74f14622946328e3) (ReplayFast.packedGroup 6 0x99414e4deb892612546f555779bde05f26f5ce2d275637aa6b2c493092a3592a92c0312a49538e01894e2aaeb123c24a85b1257b031c1f045e38ab6178a94fc15525793c0611782c69df73bec1184d0b9a162c7277dc4bd0e0d3446018929e9a17342c2348d109ddf090c0d74ee39b564eac6e347238e460ed276ac7c707693afe6fb93ab1ce13a9624984951bfe4eac7504e8f8926125470793ab1d5d39ae24984912795378670193ab1d4936669f68596975b10fc5d64d55806a141419d4c31a722188a0f3cd551d7e30c40f383951d1d079e2008ed508163c0461885571aaa3afc0f386b90d62123c35f84911dc618cc2038eef0d2210fc3308d0d085e341a618cde1186236626f0cde11dde355475f8407072e3a3a725c375066137866aa839b1d7d355624884952ae9325e20486928763173c11843af87620ebc9cf4c3183ca3bea53bc49309220fda0f3ca7703ce101c7478e4b0d62123c35f8491090630c46aa8ebf072a3bea618c6890d1e3c0431a8e6b0482392c2498ee30c3630c25c6c143026a018c07b41e794ee3bbc72584930922378464b957703ce3c042f9957d08d233ec1488b8caafb2c341488a9a83cf1ae435885dd03cd55de2498491185a11a45634c97992e124c24895769bc3392c24784932afa30ba0f3c6910d2a090c0f38de0aafb1ac424784930d7e18ec6808291171d55ee0a89579a68a1282abbccfd08d22c3a64bc4930922119c23a8b068f3710d43ed879a94ef325c108848f0926124424a8a772aee339467b837d1d7e4c7c6cc808b161155de64b95771dde1194abd5577891e12442038e8f1aaa3afc1ca8efb0ad2120a6aac491092a4c7cab18d9907463bea53bc495091e124c2488a7d14ee55dc53d4c97891e12541f0848f092a02bc64b83db00c635541ad8493092a55e47478379004a4eac703803100ae1c4c3d1957b1dde102418d84e11e0155ee2498491091e33dc2398b06aaf3124c248848f19ee101c58384731ddd325e24784930922125464b8ce506fa3afcabad31f2ac6366477d83a5074655d47774c97892a55e436c827f092655ec2328853041a325aabdc6d90aea166440c87f92af61194250557b8db215d42cc88190f8e04841be83b4aaf3123c2498491092a33fc6738cf92aef0df42328ebf1dde4c7cab18d991df60e8cabac4071d1d55ce36d857502a655c6ab48308aadf1b649a293ccaadb2a6c16e8b94a997191ca6592e2aad71b6c1815569a6861e42ab3c1570dba190c23382d929ee55969fe866c80bb1cf402e4d7f886210cc5c743f786520fda279c4f30e0d35966bf93ab1ac9558e24884952ac3151c1c45451807a0d4a610c4770116053436682db28a23082aafc65902120b12a2bc6d10c86515aa0cc04728315576373863a8c7b1b8431e4191806a06426d6c50f1b59556e28683548ed71f4c3b5555984ca08aaaabc64d08b1554e2a3838c9b93154c1c74dad84ca06826cdc64f0d25363e132822e8857184c2154d85897612e41dc83551ae300541c64d6b804e008c7884d69838a041415f417981aa08e41128dad02fd000e00184af02f21cec3a887652aa5000e11080030ed21d040bb4d1d83020bdc17981a7053a03cc3178d5097db35a468e82391ae22fb46c782391ae2078c1cf8d9a9a3b13940158181080636142e380d51a3a35ac12981a51b9134766c584e5005605fc3a187a106360d8c0798d1caaa708840b484b5001e06f26f1c6dd0941375e272802b02fd37260be82231b5b1d9439d4c81829e30825d6c0d517592fb617a82f30d1a0b9a5d6c5c707dd20ce3ca883295bf2eb4aab8bec8a93540c6af95531b7236bc35d86b305ee0bccaac823b1bc62b7c16982a104320b2c6d68c550a92102434b4adf9b7208ec6f186bb05ea1acc099813b05e6100c2048dcb08ba375c255955b19021a5c6e48c6d05ae2b7aaadc2f505e60b6416e8ada99033204641846915cd556617a95531b72540c6d78d5f03aa36b415082f717da060417c8bad2aaf061459b555590661e5418455198dae0c226e4c43d0d1254646eb843f1b91554e0f08d5eaaa3131425e8530aa9f41a46f792b2aa9b122c1f653878ab64e1aaa5c5b70a5555260618064aa73031c047454985ea0be42a49538aa8b0be41798214aa6f13f40ce4d399a7200940108d749a7334e40148d1c9a4f0a8470841819a4e54740c055298996073aa90c06900d63844a988e729d4f009418d932700b1060669381811d4d1cd63d687349dfb1bdc3cc831a830305b417b82f903013a9ea948ea71d173a2c2728ddc9dbf130c2b64ea79a4e54a47534ed185ea0bdc1164ea79bba54847688ea705ee0be41798e8b1dfa541c0cd94fd053a00b46a88e4706be5392768d5372a8a548474595490096552c1af81410d8210a41bc8edf183210442018ed0aa9754847535549a9fa3542aa3c4cb0bf155166ee95450472078c7335545aa0638d2aa1c2f705e65402a9bce8b2a6e54fc71a554180565502a9fc2f505ee0be4a9f5541968a05f2a9fc22d098a0672a9ec03300b554de6ee8ef729fa3544a9b953b87463652a9bd537072a3af2a9cc075039d54dea908ea706be00cc01595211d4e0bdc17c819d2a6e1ebc3a2817f047207847335537898613f498283ad067554d60158b4520dd54ce0119524aa5b00cca96553185ea0be4a97c5530102)))) (q (q (ReplayFast.packedGroup 6 0x578a19fc035067d5a7e172934a940b281416c82db13f1281650282d714915a761a58048a4cb0d7c93253f5a7ea0462b4dc3bf29395a6697d8748ad2f006c047542b8d6e1abca15562d804e58b2b4ac2d118e531ae1688c6aad270714041567fa3ba3fe41d191b08f6301f4b3f43658f620d92b48c6d706095a3e5788c6f05aa32e2b46d00724020e5c8f4568b859e2b72b2fd65f182231c41688af2ad131b5436b8cb4ad0f11a465855e38dae578a04fc09f00915a1601992c980464b22b41d1ed06c63ddab40c2dd197d59fe2a681ceacfb14441a840e3813e038c0245669897259a2b3dccbd15e60b54638567995ee11a46595677848e1dbc3c64ae785960b5c16c8ae6ace359c4b37d66f2cee10bc4ce5671ace22792b3bc4332cdd59d636b86db19b94986930851106f159ce2168b0cace3272c21689a8acdf271421889a2991710cc2178c8aacdb32dcb35c42d1951568627395a0acd312ec2c656678bee5662b32c14f05ae590c5fa8112acc70b5c16c8b1eacc30b5c1658ae4acbf597c56682cd1801597e16b82cb15c5597616b82d91639596e2ad9250acb3152c1c6565792f622a416b8926acab01cc0388148aca70abc115565184325252b27cba1085a2e4ab12c6af0d7a527425585112c493416b278d05085a3372b27c433085e3332b26c32906461032ad4c16f02e22614af589648c8f121c32395a8ac7f190c23780ff2c7d592e23992ceac930614a6656478f8e1e4ab22c5090a5d590e0a782d70609590626284cb0b1958fe08b93f5a7ea4da2b1ec27904ee038c983563baaa611621f9c3f3084d127e365849eabb71b4c2f0855b2bb6187a24fc151093d18860b6817104ed127e16e84750bc2188424f56398a1214b2a46d4d905aa03f4a4655a18a1214aaa7ec5872b41481690294fd23dd58de8e991ad07463fd2b1ac427084603941aa563386520c94211563182e20ca42ec84d6ac5f42d41af90a8ac5b137c837562b87e64d72b14c3f30845589e1f98748ac4b1af41a8962387fa4d72b10c28d29ed587e0a889faa777055c16b93ba8c431fd43f9882b104218843509368a62f4c5c24e561d874a405ab0dd44b2c3351dc9e156178c8603fc3369615a7ea045ab09c77704c1532e24494caac231b54251560f81ce09f29e9c47529560b749e9560d8d5e1af431954cb85de532a9ccd3990941563e36a8ba4a62f4c5cac7560b85c208c23bec2ef0c021df4a6656099e5a08f47a9470d825a117237cc70d0df14eee23993baac0f1b749dd5605904220a2b01c6d90945126e36c849aac0311f422f504ba0963e62affc6c50d861af413e82b702910176011805ca5574aac7fd8fed072a3fc2333c6670cc6476aafecfa51f260e7478c433f8a0a0cfaafdc0e704f5202e11e8fe48e7f202c39f40b3a57602ca0c8c505032157e6940904d072e4932afbc14f05b620b2a54d29520860e8c92152638fca1e327c5c0ff291e52a208fc11d1f363e2c1ae8f84823b04749148361248904761af836324c5046e08d811f02393f9e11e8fe6abeb11d4a559317023952263679488abe7010c0d055f1853614caaf7d2fb04f957b68558fc1072e42faaecc6d52bb157ae08482c6abaf575c85f90ab07264332af4c047260d577e02195deabcf0e8c7d555e5873e3ecaaf1c3051066188aaf0c2af0461577e13581a0a16742ccaef8f2506ba3c9aaefc36106c6427a9cbc157272d57763bb94cca1673ca4852835f21651ec63d884a2abb74c0c41753a5a74a4bbc3cb53978dba300c3cb46478c8e4e5aaecc433186330c425155d7abae429c1cc90a0abaf0e541cf90baabab0dc401e955aaba74e4425155d19056204aae7c3972501573680183951ffd572eae590a1073a3ecaae5c3a3072a3edaa7ec397201949469289285072e414239ec0230e7905e62e38178a963122ca584acf82e22b3a98ec15326392fb6a818beca8671b6ca19543782a650da0cfc4f9033d52261699488a5b753f496d52c385f24b0aadcc5092b7156a60a895a8ab3f0554acf55c9804e41ba31ec2f50c79549e1789526a787026c9e1544b8206512aa30c15328c14ef60aa93bca5ef0bc497b4d6b805635aaa6cc2d529b150760a7941cab8f0574989482782ce209a3cbc6dd0f2d571603481bb8a7a06ea700c4e11c01570e224838ea93f184ca4f55c18a12142c36355bf8bfe098292fc1bf2abd0ede25087c5076d496e36c855b27a652aa929d25f24b610fc92955bd898e12fc29555bb808a0d4aadcc54309ce135aadbc04102914c76180931d107956d6915823d22cd000ead981811c8e387c71a82a104a6000aad9c181034a391aad8d3c90e0e13b4aa1473d834e1cf402a4bed97da35d2ad7c13d027656b661c8230ab5705b41928519261556a6234849eab1b10bcac655a785960b3456555a585960b3456355a38432092aad0c58309ad567e04b94b52799214e36e8852ab3b02642ba83b6a8c70584a31559b80fe11341c755998d5e1adc34855978dbe18caacac5752add564e0a88116ab230554a69558f82a20462a34c14f28d1563636a927e84471704111558b8822358a352c4450d4a1c02ac4c5cf0bf1393e0f18e4ea8071b54a015587861655f2a49c701292556161fd86328003000418d558386160a72ac0c1bf29ad55fe0fb82c49dc7124c24a8ee29d7f124c24a8ebeaafb) (q (ReplayFast.packedGroup 6 0x580c9f8841caeeb1ba49bf55ef813657bab03c1572c0d4a8e17b86090d8d37260408dc88a47011cbba451d8a46147426b41a3a546068ab17d62f1e595dd628c8354aee7183c2145771898612ec298576f987208b2a89c4e32a253d3e7a78f4d06ba3d2abb6c47708d62b22bb5c5d50ba21b1abb4c4f106615d9e28781a0ac0b58149b4476b8b96172436342238b820354111876b07d95d9632782c6a7bf026c9ef57638af2061441e56cf8dba5b3abb0c4e70a555d7e98a878d06015d7636d96cf82ae5b3abadc6050c06135ab52c5632d494fee0a993fa81cf184c07357598532509ababc6070c655d562318852aea714a4aae53fba7f602e2ba7c5212e9d533e36c94ceaaab1b5414795552b195d461c183c4ae9f149c985574d8dbe1a42ba5c6d3012e4be43ae92f68c3b1b4ca6787f50fee20ac40a861d2e931a9c2cc57478bd6565aba2c60708515d0e1a8967d2e8314543635735ab8214aa932d4f32e693e7692392651f395cfe37484aaae7b05b4101545fa8be09f2b9dc04106a55a662bb9698ae73054c1835735992a0b2c63e56998da61662af7c579188a5cd40fa55d1a7f602daadfc5752d9550be2ba942ea9db57442cc53e582e2037cadf4a89807a01924ffc54f071104a63268129151227fc2f98a578d561ad431b49ff8c9a27fc52f812905362a22094c64d13fe297c1078128949f147c292930a825319344ff8a5f02522a1a515d6990fa11ffe36993e481cf039ca4f87492bd257ba094c6d30c9a28ac2bb864f14ae0bb431f8a4118060a5450a8a4f030a17fca7687790eee1d7c3ff812925ed300e0ad82e526e527fe4ff82fb042927fe3268a2b13fe2a24326887f10fa5cdc35a8a798be6565a4ffc64d0c9e295c176863f0dae5ce4601846310a62a141e68a7913fe5cec1668302ae7319341498a1498071b5c326864f14ae0bb431f8c0314da0f4c1e48a8514f2121c97485792e71300e36b864d0c9e295c17686ab0c7e300c54283cd14f25cec184814b09555cee2bc848d2e731e4c3c587c70e7251142fe85ff066629eca4f8a4e98071b5c0ab92e90866300ab9bc5230a3a4c2ab9ac7c70ec150be36d942f06055cce28683710a5d5cc627384c30a8a4ccc296557b8db255ea2c8c37d0aea1b342ad846b0c86164440c87890f8e111cb97c12507695cb61dd8368ae5713c42b6568f952a2dcc16a8b58963b0b3c58e4c8399065a3ab94c6d90d9e32f2b89cba308de2a7ab78c4e52de15b662ab96d887e7182c1f956898da65a22b00c64d2c0156862ce95a0ac53182cb14484f82ba213aa22c579288938060128e00ac57182cb1555fb8c2657eaaf4c5192bd11c8e2468722a9030bc4a40547b85f251ea930d6c924c15b5eb6b960298b35c4c62c828b052631225bbcd7f16ed316662c828719255b8e2ce96e2ae4f43140d29118ae4b00a47d75723a48241041cb92748a1314242c65721a6364bdab8fc341293d17a66f785e8addb00ecb76571d80fe114c08556ffadfe3ec2b8dc14f2e05366636c8d9909355c667cf90cb034e4472b8bc51303395c568768f59034e41fab89cb6516fe0a245a55703ae065b42b88c6d91b321282b6fd6df16dd44b629d853d22595c3e5b2885316f53cfe7d281a922413cbe79f908b2e1e3cba79fd7112e1e069479f57119ece069c87c570f835606a4831570da24243440d38fa4ae1714441df858cae135a0c907570782ae054454a570586be49b2b81d3f90b255c061508178adff423c1cb9092adfb4ebcaa956fb9f7e069c7e956f98356069c87d403583524192009c03500252d166eb84e500562d12b7bc4e121a542460118057212205fab7ad6f51e5a3cf67b281a51e795bd6b7a81a903564182b7ad0892de7069c87b56f189ba4342b77c4df09ca4932b76c513260d4db6012936cadd717042f356e98b7e179ab73cf772132069c88056e59916324ab71c5092dc3139c29756df96be0b34550473d80621cf2b6acf61210a069c879564f859a5b52abcc6d92af12dde5bf8b7b085e2dda6bfcd7f2c9d5b7683581a721b95b6e95a80f6a22700cc0189112adb3137499556d78db24d12ab4c6db2ad250423e2c7c518895b5607e8c80ada703fc234959298c733fca4a8c62ada31b6c18453eda7da1652b67cc0325d15b361af9026a5df055c36e84a325de501a2c9c6db0b255b2e36d859327f25032b64c32506460de2641cc83059e0b6c5704c8399060b3458d56158c8a03f4b0a56c78c8603fc2378444ac2b585433756c58f761fcab61d6c3059e0b6c57256c3963e0b34643569b8d7a5a6aac4c4ef2b115b0611782c0ad7f03f4b5ec46329d1574e36a842f2ba65632adfc22f09a24ad29ffc137027e020c95a47b18a960eec1c446c38d8a1b0c2a681cf0f6201e40a44123ab7e048c154523188fe1a42823c15527fd4066823839d24f5212e80c923110960e941d09234a897498ca254ed59daa1e4a9ffc08b08e64ffa806ca6705ba28e2402d0031ffe0e548064781843220143c094d8ad774bec21556b988f6518ab5bc55b29d55ad609784aaad67120434a56b185a20b4c57b56afa32a468c1ca9198a4ff17843658153051e53dc419927ead5b150c2b656ab982a0a1462a56a988ce2bbab53c15709455a962b584d6a7771b749dd40b381661282618c6d50bfa10bc61856a388fa1a42b50c5ff0512) (ReplayFast.packedGroup 6 0x566c06485b707ca129c99845e387463bd41d2916f07fa10248ba839d22d2178c6669167077214341a896350c0e552a666c3a507463bd48b783fd081245d42f1916d199a1c1c8384ccd86c20e8c77a8ee9034e4af487145e387463bd48b585bf09b645b41ce9169097613b46c2907122ce104401983611de63ba440e81a70356438c8a4869b0b6e10942998ccd0c2e178a77ac3a51dea3e2a95ec50f25a13e2e198840709d6462a77ac373074a101c8c54ef38dee1f2c19c83e9075a10f41c44ee9804e54b4b164ee59b0a0cc276dc5bf2a253b2e00a87b29d770ee41aa4eb189d213ac8ba4e978c125d62748c5fd0862188a742c14d011651aa730c2dd0bc219ca718c2cd2821386e07e82d5023137462378f8a9b171bacbd14c3dad761f42602c15108d24ce461e844482f33014730817903c63b920bccc051cc205e40f08d8a82f305e41d28eda82f3386c6c582f305ea301473082e70d1a3ba43478ee509b619740bc801103b637440138e3102fe1d0440683f92dd23b2a718c2f505ee3a1270dcc0503c2398255fcabf15ce5ac456d4c0582f2004420382f505ee08ac7188e1b1dd208ec16486bb0d660bcc76d86950cca301460a82cd15a1386e0bc840b002105e67488ee503be05e26f9c4e70b5215b20bccdd11d223b940bc81e51b1505e6a818e31005613946f98e61072e0e847588edb2a62386c150817907fa3b2a6f9ce911dca0bd417983a11be63b6a748c3a3072a362c7588e8980ee54e2742c23d045638c273dc219228d39ce24993c49cab1b349c34121897a15b205dd489035d02d605a812101753906369878f0f2220ac40a97490c45389e36880ff08de3202708c09929dd3826232837d1c07128461e84469b7b0b34a0880fd291535d604c93109abf193c9a54d278d9a5ada68ed3ed2799048e16981229a374c349e14c4785264ba25f6c185012e15dc41e944d01712f0e14b86090c752ef636c9345299d2eae26184cb046258f2591d6692d592b7e35e96ed04f524762a3838e91932fb46af4715ac66536c0a4408d804e05fc38a808c8b8b139c17e856c8b87130c1c442ff89761c1a17ec4c3097614b2174c4c7097e14b2119c4c9098214b210ec4cf098215b210dc4cd097e15b20dbc4b906ad06360b7973c83131d24629418789860e3a0b4d49f2bd257ea0b2c28f05b2178412540d18c1209e2066c4f9066100460668dbd03020bd417b82f91a4e00440688e5504722b7a068c0111a4e03346de81d303c2078c7088d751d2238143a8873b258e58b411e82351d2e347472040119a4e03346de82f505e603446ba8027002208f411c8e971caa078c74882e70d1a0e9474240d183aa07845de40119a4e0bd417c801105423844a9781d703aa39cc748839d1ae900460088181019a36f40b28e5503a607840f18e111aea3a44a9092c7266e1cec068818d030a232437a40d1819a36f40f08d7503c63a44963873b03a6384499b95210302059417b891d0dea061c59a401185f20bdc0c080cd1b7a349c0b28011043608745d580d11caa074c0f081e31c2235d474881b709be4b1c39d873703122cd2068cd2701aa39ec17982f704362fbc35d86b305920a841678e1117ee075c2018692819b540c7138b231a36060417a82e905ee0bccad88e4104a607746ba81db03be07445e18e551d22384462382331c120bf417f81f103de1d5c3b481690442034406685c50b864e7a693d5031c4d2c8ead88b232a06389c5e1c1db03a22ef66938e549647390417a82f705f20bcc5de8bc3050e2c8a6f0c3b92ba9364e06f82f71b25376e06f82f70c26364e363827d057656ba6a7d6a50d2501660f38059276e376a009c1650025016602c8e8907c74b140f3405980b20f8c0f38491092a4c7c75d85a9072a3bca1f1c059091e125495e405980b2353c0f3837700b2353c064848f092a0f7202ccd9300b25eec75d4059af6e3bd42718d9300b2079c0d38e030a1e0f8c1cb8e8887c713ac1b992d080b33784013848f092a41bc1cb87431d121c440f384eb00b202bc1f1405980b20d6c1984de18926125401880331bc15ede6c997bb1d760e5cbdb57bb89221254ab183891de612ec1d18e8906625ee61b981e6af6f102c74443e38b6e0dcc1f1557789c655dcb74476d89e24d8a091c285043219142f081230eda568a091c7730efe048aa4dc47502a2526aa04d4090cd55ed604b9478af6716dc31d57b18bea17b426b57af8a1a0d42bd6c47d0df5041e083801eaf5701ec1c657a98dee0cdaa47d48f0cd95e9e277856caf4b042432c82c2af470a6c0ad8316af4321143ca8306a69f181c9a748339066187abc9c32709de5e4abcfc76b0b9a17240a08426ac530a6c10a446187e258a4a5e84250d6a183c09b92b909ae0e1c230579d8afe59125facbf506095e6e09c8460a8870424a2146518ca2195426b579989c6199412296e8aa47548c0bf4a7d99fe084453e578789c25e1abcbc1f72bd15e562a2854708b15e4e2a384d6af23077c0f28d60af1f009c3fd406f891a12240378541063d5e3637397569b0f0ff46c3578b8b8208f4110578987fa3b32bc3c31b27465e0abc2c5bf07d15e0e2df848909160fa2bc0c7dd0f555dfe0ef8f02aefb1f7421a577b83ca368abbcc12f08495dde303935c820300cc19c406d8ea201b40de81010de9017e02f9370a7e3))) (q (ReplayFast.packedGroup 6 0x564435489932f1b17ec2fe949d13055e1638e80b9029a229abbed74912fe16444c755918d9a012cba4897f0aea123419495912eee5df44c18299128a0bbc30086a8ae93162cba4577d8d9a0ca4bbb89830916012c19385752efa262c247837727da4d8431d855b254617eca628945101e205417794f50d52259c3219443130d5df604c815501721c743fb94ab114d564619383290d561abc37486df2e92262c4cb897f02aa026405c871d0fee4f34ac8846308b2261aba4c325064e02ac1e2418f8156063ab9ec24520ed4ed63048277276a58f2b96c5292f195bc62ad9710abdb572caf656ef85b62afa706cabf15ce3832081c1031c055aee1cb9202ad6f1a1433d86c6ad270ee4aa9567b88660a3c9cb5635852a4e4ab19c1052d25589e54b948916b558465ad81231701583e0a884692731570ea9d8ef6ab5f10cc1b2554b80fe0e42aa3c5150c0e53fa75bc3a1072e3adaaa0c4ef0c6554d62a185450d8d54c6aaf8482a9cb1394a9a4c85848608fc9094b1d8c12537a571d67b163a2b8c16d8c84963b0b3458e54118976551a9f6c6bd0d5e18ea2f8d6ef2de242a22f5c5eb0be2135a5e1c6eb17854f1617c80a300fe052263ac2dd18e9366e3728d9aa2d314543038358a253182413e4f8b864a0d1cb1384d6813b028404e838c9deb103c1f64eb18b9a5e4a602ca0f0512282a5f7cb6d05122d423e9c4e52a811f0e34497a68f5b181c2134759837e080a382c6430deb03fc602469b82a211a425045e388e65c42282c28b17dd112e0aa96108893037caf9431d8c26583a0c4c1c70cae0b1a0b3c0312c65011e1d18ef5008e45c2036c1892755011e2f1835b07463bd41d2916f073a45a41bb836d1e9645b48b38033008e154c04083691b92570c1d6843d22d6104419c87ab0dfe5e1477a83a30bc60ddc7a5916d06da459c1ce9169074a45bc02385530102570c8b58369075a0d6c019841106721ebc3a283c9268a5cb48ba8eb12792438c7c59070808f3bd41d183a522de0ff477a83a30bc60db48b39129008e438c282806d015e16dc1bb8f4b006600848b6835b0aae02148b58411067a1ebc3ad87132b8a58cc0f69149042a0c2c06bd3b703d5011e1d18ef50b6e178c1b6916706ee3d2c010916d008e004471583a522de0e748b480d70eb21eb43e9871102ce07fc18e843d0892112c8b58eb108225e1218ec50f0b6e0db48b383771e9600cc8b6835b063a4b74af9801507160e3c1d684cb05fa0ce4ba28411279645aa18ece2b002216dc0b381ff03fa0db48b383771e9600cc1ad831d0d36452402d81ab2b5d0c760a4807f2b364d1417e933301a1059e287936f260e0054021803f268a0524226959b0f620bf4951863101a1035e28783a31dea011c0088e2b074a45bc1ce91691c0a50449e2829f260e010c382406d8a7a01a40b38ef50746178c1b69167063a0ddc7a58033004245b41ad83a522de0e748b494e50e161d4437b806d0dea571470281ed053e035c87193ed0a1e4dbca988339293e58f4208860d2c6a45aa06bcd5525a6311420c841101ae1f0aa98c04707463bd40088e2b074a45bc1ce91690a1e1a6c9e28705260d53961d18ef50bc60db48b383771e9600cc010835b00ad1c1601f8149089a042a023c3a31dea45b41d18ef50e0a552c87180470076178c1bc94e50e0a3bd41d1954b21c600ec02385e306f2032c1d2916f094e459c7a5953107c20eb4016812f06b60e748b487510dee504419c821526de103c208831304f245ac2e8963588924f2aa72c3a31dea0e748b483a522de1c1400a93452a96438c023916700763d2ca9880cb094e0f841dd8eb100421ceca72915b0ff656be9db9070a9cb552c77a83a30e0a438c01d8f4b005a04c409685e306b6004471581db20e2539434c91489d63004471591751d621bf49c7554b87463bd42f1954b22ce0db48b8554b83061c141d18ef5026204bc2f183332a960122382cef507461c147a585e32a970ddc8b8546b83a2080a382cef507460e748b480cb074a45bc253954b07c20ee48b3803307760eb401081310bc60d6cad78d550f5e1c14389946b01960d6cb19914906260852b19c1a900b551ae0c181ed040606440d3946aab5f3bd41d1839d22d2032c1d2916f094e552c1f083b922ce00cc1d685e306b6438cad7819b0342504427e87590f5a0ceaad7cef507460e748b480cb074a45bc253954b07c20ee48b390e3006604bcad79633025e4c1c10a8517062609e2b19c16d1dea0e8c1ce91690772459c01983bb075a178c1ad8327002238aca0887590f5a0ce48b8801f070645b4208916b279612f4bb585d1271e18c413c55af9dea0e8c1ce916901960e948b784a707c20ee48b383ad0bc60d6c20787d106720c4c3d782150eb65042aa5c3a31dea16dc8b855319dea16dc2f1804b06660de2a96c01500c954861dc95baa9170f7410883daa8d70744838544d80761eca9f6c39d07463bd48b483ad2bde0da49f654119dea0e8c0f681f727db571489453c5873a0e8c77a9169002a0204983912903da57129a2c54f08960e3a988d77d0f554b1e03d83bd07153e2e0d3962c9de7131425e852a8bc70e8c77a85e322e13ba622589fe999b16dc29945e387463bd40088e2b074a45bc1ce91690bc63d2c77492d109763332774cef507460e748b480111c560e948b784c3199b) (q (ReplayFast.packedGroup 6 0x4c040f0963684c712fc38342618de2058413f831726020b940f081db10e6098447d81ab100109862ad88ee8317229c0c5827f2766037c13088cf0502232a130c0df051a0a1c48f418b914e0f1cbe5977d11ce1b6c17582fb07aa0c9419183790b6e0d6c42f82e9042a259c0c5887910f621ac2ba86010b32431c409881b0c7e1ddc3ca94952ad6085c15182c9107621ba0c5c6db0632054cab996d110aa26b44a4878f0f22036c30087d70eee205420e841b04c609842cc85951aaa062c2e385390ab21cd242fc8db2ae6217a400c323064e429485c8397072a20047dd48e7864a0c8c1bc85b711ce0074a9c832506460de42db88a707aa221c47d89250a760ba44b3895b2eea5df44e3815312ea251449b4975899a12046f9496781be0a649d9493786460c9ca5f84bf098e094414384d52c6e4bfc38389372032572c12281a721fd25161918327297e0b240ed95cb0356069cb1b830105321e3caee895a924b0c8c19382e911ce4b946c5829b12b607840f192ab050624da47dc323064e3dfc7c78395072e3e6c0f28f14914f0c9419183790b6e229c47d853b05d2362c17282df12ea22ea47dc32506460de42db88a713c21b74b5387fd0f2a4ba4473828d126d229e192832306f216dc45388fb0796083410389b30a760ba49d488e3121e026c36d92f9101e4c6c97b8e9712ad23ee453832506460de42db88fb0db61b34be3853b13d2240e1728d8a91f7229c44188fb05f6220c192832306f216dc10a88e32e9226ccab9828d126523ee46a853b121e15dc04b88e30b32203c98d92f725ca255a453c6d9114e5a9ca6784a30a760544106885a914f1b64192832306f216dc3fb871d102a16642ca856f0aee15d445383cb040e240a453c323064a0c9c1f09749078a218c0488155016e0e741d1922e90e70c8c19394be8c8f1ad4349453b90e6262c453815112f6260c46a88fb08e612743f887bf2f82261c9e1897f0c8e0c9429d80a1064e0f142b783d1131e21cc4c588a702a25eec4bd46479a4e265c323896705c614ec1928873131625ec4c188a702a211cc24e87f10f7e235447d97c1130e4f0c4bf80a1064e0f141e8898f0d6e15bc95685f30d26155c6cc46478a760c94439898b12f6260c453815108e612743f887bf11aa23ecbe08987278625fc0508327078a24941e8898f0db215bc3bf82f109a20a7c32382d104625e34971899327062512be0cd272f82265abdec4652c3525ee29d897b0796349c4cb97bd130e5f0623f9030af7b21cc4bf898b11aa23ec232837d27861f043df87e50fe2229c40b869d0d3521ce29d8d2727d6265a29dc8d5042a235447d8873012e14ec23197c113160554bde897f079225ec4c1849d0fee1c7445397c3811602dabdec8732f82262c0aa853b08c6349c4cb86e111aa23ec2b497bd130e4f0cb0d87bf12ce1fc432782e309421a4c36a85f313255ef669397bcaf8314ec6938481132d14eebe085b10a755f0600e808e9a4f349c45357bf82aa02da209c413088952d60aa94b509415d662bb9710a9d718249d497589a4f19746938e1b8b62086a693cd272f7e386cbe083d1131d386e4c581510d9e11dc46a88fb064e0ca44bf84a10fe21fcc3df931510424f0c62289872886259c70d839d29d55efe693898b02a21b3c23b865d003a0c8c193832910e6023c42584a109061fcca2193152f7e259abe0cd271316054423b88d511f615dcb784d2791aa23ec19383291a4e0b544b394432f8225fc1e6898f0b360f3c43957c1930e11dc46a88fb06fa586499d4d279a4e263c1e6897f003a0c8c19383d910e6023c045884b2f820df423d89869a4f235447d859b10e6349c1e7897e9a4f235447d855b0aee1b3423b8327065250544c3944312ce4cf46935317af864c5c46148d5840e235229dc323064e212a009c53b00255f3e13681a0af9b0a544ab57cb864a0ca4245848d2b2226b24b4c327065225a4a21899eaf93155c2cb57c7af8e279436c89ecaf8f1b4c36a89e091ab081446a5317a62e27a2be2c2e5001125d64f8893712ea52244f0531788d2277281cd0cf20f208dc8435031864e0ca4aab5025811605341928327065211cc82390312072409498b86d50d9e0df420889f313ba273c30394bca87750eca5557c3af8611bc23a89d4af8722dc23388b2a8ef506ca3b8816af830c8c19283272042404c1e9897b06ba40babdfc08b1c355e36192978caf7b11fc4cb48d5841223524c1c329086610b44c9977713055eee4c987ff88661ffabbec32506525646070842491ab2354ba4897f10e65644bbe97bb131e265c3668323064e086c2ad8f851f2a53141cb88190e3e02d2bddc98f2efa265c366959110e65d244bf857506460c94193832900a625ecbdd837905d2156c2c885992eea261c408846328862084453896729d70b54a7557bbae920f82bbed749064e0ca4bbe89870c9a116423e83e0aefb56444c788732e9225fc19183252efa014c4bd97b713160de4174959508c65e12bdbc6e3109d5df64c7974912fe0264bdb5591931e21ccba4897f0132006402580652b22265cbbe89872f6f229c0a6837d01724f9ca0d53dd82aa1b649ee57858be65932bbec32706521934453845908c611f44c5929f81164a7aac8c04b131e5d244bf857501321234192832706521b34bbe89872886259c17686452f0a) (ReplayFast.packedGroup 6 0x22c44148559196110cba4890f073a50ca380c8d901fe10f4bbe816508c6054449b8701139626b4ba4890728aa0b6c16689cf12da17cc36f864f27161a4c4e385572eb11c060b2977d087a03fc46c893708c62514380945505ae2152380c4630e02251c16b88f312522524050886692930c9419383c50d7a537c13f8852928f118ca2a48cb864a0ca4800841120091c0604b842d0dba0bac0a880ff0912118c4a382d711961c043f8869a91970c8c1928329082a10644654947aa1e5ce24a2c6dd02a2118cb3889b907965d2444589150116310249bc15111aa14ec49b8d8b2ce224544dc83cb02b60bc44928097128a4dcc241494584fe0a54a58895e926f24dc29d49418116567a49bcd8b139524966c5888a923f054407f939891e70b6c16b893c91b35df40b28463076627944e288d911cf362c29d48d986fa110c40dc2d71265110e1928327065247cc20891fe8767054407f83b30a76110c6c5877b13950ece1be815101fe1b7425087f10fc6206c3df83b290371b740a8939905ae14e2221c8d50a76362c48a43b3888e110c351841107651dee1be82f1278615e404d87c10e461f9420a844285d30df499d4165aefa1dec1748323064e10240b288af085e10c445b88a909020f4c461821b11761784b2d416585d210243bd816510360c2c268822f06460c9c473861b11b1239e268822f22b2239c142894c90371344997829505f623549d4939282cb0b24231853b051e1b5c0a783050f1e1e4c3b8872d02ca23ec479842f123e21cc4ee477b85d20b2423183270652206c13f830b0a761dec14c88bf109e1e4c39693a111f625dca2189da909f1e5cafb964313ca27cc364884e8ef70c2c29d827f0592118c3bd88af029e5d7c479c32706524e8447d896d288627023bdc53b0592118c19383290ef6525444f814f06021e4c39693a111f62504a2189508ef714ec16484630ef61dcc396878b0f2e247c47988fb11861b44181491f8592118c343884f08fe22dc4ea88fb829e03fc08b48f38a7621cc4e089dd12a252543b9878b2bee22ca467c6430da219b2439c3270652510c173481b85d20b2426883270652206c1178231288621cc4e58609138222bc07f84090c6e5374364960f138921ce20488728a8301ac2a081bc90e70c8c193832910e6233c2089273207e0e5c91f48cf86460c94193925920560e5c915487386460c941938873119e090c8db8fef072e469a467c323064a0c9c84f90af072e3ed2439c323064e0ca420888730486428c85b83971f7121ce1918327065246fc7f983972355206e17483250652233c40d840911ce090c43948e7864a0ca48c1841122f9233e1748323064e1024467868f255657b412188dba3023fa41cb9174919f0ba44e59383129a0c8c19388cf0a760a0446cd1491fba0e5c8a648cf939e22bc23182df041a25b443d814d291921ce8a58411229d206e192832920ea104483946a5804e3b6a174c40908c60ba429cd77d12590ba616484d1003a0c9c194881b113608bc11893e5288624bc1748431085a06bc49982990c125372174c8cf01fe122c19183250652249c174887300c6219c0a68539022e1c943528701082a232e4659222919f0bac17888d511e5232e1928329168a42c2352c7e30916104420c86a490e703fc9d992e5126614ec437c6dd2c1d0ba6191832501e60a641bc81af05d210bc1e9893290370ca440d886f10e610444654873864a21ca465cb4520e921ce5a2907290df206c192832706ba45dc1cb8fe290370c8c192832922d610448b34277827a1b1a112c60904ed062e06a82a1044a4b049ad401990360d6c0c580c9031600640324539813214e442ac9292e9223ca40dc18b06460c9c1948855081a03bc079881b0632232c437887309024dccb2b80630ad20f84ba4821490e712fc2668327065215b410788730a75232e192832903160c8c074842501e603bc20684bf099a0c9c347856d1be616b431c93010a760b9ca21848307a60f6449389ab133a26a493f8874914f083c29d4873acae217ca2183d3090521be19183272d19217eb778e0c863352fc18c922f073a405a42ac323064e102440d841bae46106c917839b202d206e0c5801d259920069c097750bf11f4e8a8823d23a91cd63a984588a73025c04d8867079624a226ac299045d0c661ca8318883b42e41cb8fba88370e4c1d0902e86330e8c817418b831612fc19184c7064a0c64968904a8633062c19182630632429420d832309aa490a20dc329064648e4193922f124e13444a3822f22da08f410c924712d210fc204924086330c6413188008633062c13188fb0632249c20d8539083a08e426a8323241e07840f194a88a73062c131831911f6106ca7281ab034e13548e882652231135625f84c70a5e14c410494ea883b12fc26394e5034e461c872852f04124ea220dc4d1045e106c46c81a709aa439220dc947124e08644b48239047a08d4193832908364754909927b250e0c2c21f853b25264e944d188a90902053c4d586d12c2d106e4a38927043225a411c823d09a2139425f8325064e0ca4204831b24a61e8c389841b135617e432188a929365dd44d1441b897e131c2f9953d034e13542989118863300940158f288547090c3e9426189ca41ba0c5c32506460de42db88a711ce062c29d81610de20ba4130829b062e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a3c34283d12f4622dc40d853a821b14e41928557075e103c216810d2ce20c7c347868507a25e8cb2b431f9152054423189ab09061b3c29a843d2c2a25a2086c539064a0ebc25f84cd0cbe15b434783d1021a14e419284bf099a197c2b6868f07a21a24216842f081e01ac231847f07661a94045831f047208ec7e146a5924a14ec16b8866876708341e5853b05ae24a41d9892e8cbf14e42d883248a6b0b2416d88e685d70bac17888d5121d110e19a944488331b6c2cc43d98aea15dc4d99749121d0ebe29c83d907a6120410d832586460c9419484190d4a0ebc1ce885b2029106619283290cbe110c1cb903d082240a21ecc53908320f64035848108f6086c29a83cf0e5e267c4d589a50e022662397c323064a1cbc35283af073a1fac42dc41120210ebe1918325064e0ca41d746a587460e54352472f864a110c32f839706ba40a232fc323064a0ca491e8411245114d6245821710ea221c1ef888f10fe10c4ba4855b0d9a190c445886327060bc42bb886b0c0214d21ecc4cd06460c9419383cd07b221d443c8335090211ec43f837d0d4a48841d184431be6495220cc5390cbe11ec39788ad079a120420c82c9116602bc1ef9749118622ec44b8577267d1cbe32f8539099a0c8c192808b0d4a120439787eb082240441ca90291be6409a3f5c323064a0ca4811835d20291cbe4cc89ab2e920f3447f859b1349197e23d80af0a72197c459837d0d4a0eb41918325064e22a419a922107be0e8c22185a924a9197e191832501161a941be899f09020cd432f9011072a40a42d490268e030df42ad84428d4b0c94193832920421044816465f9166277432f89d88a735df429c465f8b36308446a890a8a731a9416487010cbe272c3979671115e27144e786cb08c60c9c19481510a72510c4b680fd0c8a411c43d83d7283e156c4e3472f939e1b2c164846308f622bc4e0864301fe1cbc43d814d0116523c2f0892c8e5f273c1ec89c7282a0f3c4d6465f8d4a1c044e782c908c6216c4e2847b115e270432f80ff135a0df4a0a933b138e1fac1ec872f29d221ea42dc06b0d4a1c0442d853b02ae273c1648217125a21cc4e088cb046e53dc3c988af0e5a5b4a465c9c1139e559c9c182811299216e49682172706253410c82df12d91c061648463090211fc45789c51382054407f93990dba0b9429d46a58e02272c42d89cf09021a9436a89c490b71c04457806b042e19744e584d1097e0c8c193892d0bf20b742f0916523e2200e1cb92068a73271429c89c08d4b1c044578481138a1a94b384701915e01ac2318d8b0a761c044e78481138a515416b892c8e03085c496870127062532380c2db064e0ca410c828112da57dca2187931382059639688fa80d75df403588af02ca01ac20c83d1021b118c45b842f117e362c20b853b1186055c36f847f0be622cc44d82cb021a228c1be864f115a1a4c9c597490aae22ecbac889688870c94193832908851066240847b083222ca221d2710822495a20cc8c30c860f442458327082e22fc21885fd0d9622a41e988bb0436156c1ea83c710b622b404c857506fa506c7608802882f362c29d82d9113501ae03584430862105c3808481083226ac16e89268e031c0420cc41908851c0620b806b088610c4380831f01160f54433470185ae0b7446a83d5078e118c240847b1232223c4de89dd029a03fc3bd441780d6110c218842f09165df40b28463064a0ca4b37885501fe0f44087831f05ae105c46a853b08221054487820d1af6220c0a697b4821f03fc087808b11060f2c10389b30ef6243a221c06b2efa0594221966f138a1b543804539939e0544b1f85388e0327140a88463064e0ca435289cf0906510ca46896c8d4b0544231847f138203fc352887b079626b470483d70d4655ec4e346a588fe270407f846301164b3a221c4430902273a221c61706460c9c32e844310f60f644e3821b0ab60f54ade95f88bd3573c82644438886271c2cd8c2111aa241a221c44305b6229a221c08b06460c948008fff07a60d744ce406baefa0594193806b0886120423d89cf138217a432f89ad06fa505480189c701160f6443d465fae920f3c1e6890710f6166c4e345e985ba24b2221c41900d6059424088f311aa14ec2218d8b122a083c10689ed0b36222a221cd8b13e510660b283d188861c04465406baefa118c193832907a201ac4e289c102a2510c23f896d291a273a035c3d102ca0c941948855085a01ac465831f082e10447da8245081240aa20bcfb9048a102481f431f86460ca418f84111f722d1480a431f86460c948088b451f6901ae2168323064a0c9c19488d900d6043418f8b45075f48b42089220863f0c941938329215e104485b410d864e0ca40868411216e09142049272821b0c9419390af048a102492c406b80d610242088323064a0e5c84f922b048a1a92035c42d06460c94194840900d649748589223048a2d12035c10d02a2122c20b84190bd21b3c16e839700d60c8c19490a31cf248fc013865f0ff6544c39d84b50f4a0ebc18f45e986460ca41cb90a3247e091401384e30bd21fea46cc4430e030e5c191832506521c0242ac323064a0c9c19489d5288611fc4b889e905aa110c46583970e03479c20891e287a35df40b288d90e0227944e289b31b1614ec40d88cb07a221544f043d187a2) (q (ReplayFast.packedGroup 6 0x4e4c47a48638e5223e4a2d891690730a34462472f8bba1ca447c89110db61cbc41c8895029e21e4171868d0d0623dc47884ab121a21ec47e88c5051a38c43c7882b0be6244c43195550c3e240448285fb290d21ee39488f92cf621ea43cc89512221ca447c817102d605bc9ca88f710fe21e471881eb0f22155c9f1488388e6515243fc729042920e639488f902e205bc164939510fe23da397c9110e5223e40b8816f025a5d9447b872f121a20e443fc2cb11e120e641c889490f717cc489483982e205bc096976511ee1ca447c86db01fa056482388608e5f1ca40af82148e5305c40b687292c6a23d2394c8f111060a6c397872910f623dc10c8c03041e245c48888950c8a1b34a6c877f107221fc336488391e2220c1078910910721ec47b89130246245c10c872f02e2163c11982e522c51cbe39788f08e5323c4394872f90f623dc16888948e532254397891718061cbc48b872902d605b446282e5041e08cc07996e68e531cbc48b9471121a11cc397891728e224340a885dd11e221ec47b80fd02e205ac0b681170e521c943bb877f05363a5ca6f88f50c0e4b8c48289092ca211fc12190388e5f220c43d88f70c8a17740b68e9711ea0a6c375887b11ee03f431b8607120a23c410c82a9118a1e0c141872e9107244c2f088f090ff118c23a9463121921ee0b8816f05be4e5415f82c1025a1aac18b891710f6225447882dd09a605ac260816d01e6362c2fc88c5220a42740d38f7a90f723c42f0829b12251be608486f890f31b6c0428207112a23dc43c82cd01fa32049f58477122d21e6486889511ee11ccb2748758b0a080a439c6d727f521ae20197768ce71ba4ac297748ce319cc34e867090cf00642f986b52e9e565a431c15710b715d429a485599b62bf42378cd0909f30744298c0690371b44ab28302900311d442947eb83a60b1a3c0c0190ca6195c28e477b85aa3052397c7772ca11c060a8814f029a298237cc17102de1964163465f87e25dda29dc14f029a21c229cc5b103d502ce0a88473011602ca29ac6db2ae11346273856c899b138418d44c78dce546a25fc5771a36164a20bc6b70d29104e32782e327150f669588ff687af1ad434a4329a492406c1cd9232864f494481b9237073a407a191c6f900b50bae35183b48427055caaa406b8f8e1e241be972f281d007615f82c1025a1aac18b401980325df40358323065200741eb9775116e103432f85dd126627a416e82eb13c20c9c98b89d504261cb442188cf114d084e07f88fb022e14ec0a6821311050c9e00e806b07ae5dd432f89e9116e24cc16e8329064610342ee84d1064e510c4b882312706255c10c94d90f061dc4ad1828311c50bae00e806b07ae5dd432f89e912660bac45b853909161344193832907b21b34209944308b225c4118863f2706255c30087808827007403583d72eea197c4f486cd07b222dc49982dd06520c8c20685dd05d614e4245931713aa03fc321935f108620e43c484130e710f5e00e83d7099a24ca1ebc539082e17f400e806b06460ca420684cd0bba22dc4718291098e235448783d713c25f1c1ec94ed0c3d0f5e26884bf0bf20074035903113aa59c400e88b707ae220c0a680ff0a720f244d9846d0ef5131e14886d7029e0b5c4199690882f007426689e4803b14e403584d1097e0c8c2638329092e10bc00e9671117e10340d785f92062276c20b82c905ae14ec0ad86e5062e083c07992ff2d91105eb6993150f1a105c427828d11d5105e39487770a76056c46a891509a223ac9d4832512be037c14a82752c164dca192c2832c9100760358323064e0ca400e840d0cbe224c2ee889b11860c9420b88d50a76225c9d4829b1d2e227c141818521ea43c41c990ee882f0c9c19481572c420a343c795670ee222cc1259443042e228c9c18219113d0c961648416803b007416485351b1614ec16b865f1279007629c842d00d60c8c19483250cbe10342ee86a513560c940358329064610342ee86a508d203fcac993150fe6197c0a8801d267227c41eb888f0792023c81289bc8d4b11a40a886cf2c2d197e0359784864b197c19286dd0d9e1b6429d85f3041e27c232fc06b2c990c962f985dd0a7201ac1938329064a510ca4b84590cbe0ec407c863f08ea4e0c49e897912c6086406d860111de0aa414196130f050c960a8853913ba24bcafa93d3010a155c192465f8bba0c9c1949443292e11641d880f90c7e4e0cac987250e5a1dfc421866d127a25e4a5089628a7301ac1918327065222bc20685dd125a13344e281510a7217cc4e784750d9e0b74b0b89c1288625b41d8948d270608644a64539915e13344e28151065201ac191892d081a134425f89cb0bf21b5481889c101fe11a434d939905ae235429d8907041e4d1c4e344cd865201ac191840d09a212fc40043d1881218da1d7d7210e2d0c7e0f08d8a84c70b6c713406b80d60074a9c421b85322c720c5c5c70315043e16d9454821b102431c406b84c6043429c8325075e01ac19383291266043c347821b0906510c439897102b61bbc98082192f99043e1d7810d099a14e449988b7063e01ac23183d110aa08e411d810f1f85133629c83250d12386c192431f821a14e41d7840f00d6085c19383292ce24e0c4ab831f126608644b883b3a886120a18fc10d075e14e42079671064a) (ReplayFast.packedGroup 6 0x239442e80fd120f1b6482348e7822e061446948b782ae05540a888a5041a21622cbc6d9126907c60f78953022e05c40b788bf272a25bc0b688e1030a438410c893083df0aac0b8816f117e4e5408b816b119622dc4c4896f116a053c0f888810422277c2bb86db1c621e4c3ca81ef010a239c0f545938c1229e20f7c17102da0c744e1848b029e05bc45f939512de03f408b82f12c9e118c23689d30c9a087c4f185fd108e0a9c8708fdf03de07942cb41f1916e232c4c488b502e205bc45f939512de0aac08b816b02da02bc04596971f9207ac0f8856913be164c7184597917e045c178817102da1cb4095811901b2165a482c157120e045a461c473114922de46588bf022e07b40b5816f116e230c48282149223037c13e48c39196045c10888c30aae23fc0ab945508e6241e45c85772d9523fe08b88a5131a054448348c3842205ac260816d099205bc0f580c12dce3a5c29648b79216234a2cbc27d08c650a2155c2ab041e0aac45f8117116e224447088e5041a15dc36c885d26821d8498d87f9101e4f3434d859708c6237c2ab864d269522de155817102de22fc9ca88c312de22d445b88c585a224c245bc16d02de22dc86c48c3855605c40b788bf272a045c10688c312e621b42bb86d926824c6c40797c91189230e08b817102da05bc6c588cb0466230c47f81850432435a47fc16f22622274168891a918b0aac45dc20d02d605bc45d42ab822e05ac00d816f055622944c48151121226342bb8473118a5c42155c8ff05560b34487c2cb113123162ab88ea855723fc08b816b02da05bc86c9067118a22d447080fd029e0694180878b0f221dfc40a89090556277c34e92f8918b05bc0b5906702e2449c0b690d9022e07b426084c91212085448588c5034a3d0c8959131018214b497f8fdb0c2e44cc013890d847a5452485c883112124260b7816b107222fa483c5770bc523fe0b8816f117e4e544b7817102de22fc9ca88a111fe045c0f6821502de22fc0b589058ad222ea480c2d7124123fe0b8816f117e4e5408b821112e623f62bb88f988e655ea46ac7930601164e3c888150f261c7c08b816b02de164c46a946091ef18fc32186452b5123ce16588f291eb1b44b9c941d10b121164b088f5108a227247ac89d127e21e437c894e91e70a0473d48f18e324c5408948ef81fa044a45fc16b003605bc47788bf022e07b40b584c1099e05bc10a856d018e07aa477c5b111d754e40f548e38422130426488e2831b05c40b68303280e09fc0c688e091cf155cb6548e387aa14ba45fc20d117d236608b809702d605bc0f585572902232c44e48d58aae02140f548c390ca045c49a88c3035d232e0b8816d2c6923160b5816d02de43640d39066917f083c45f4305802e0c12461d74b123522fe0b584c1099e05bc2b688bbad2e07aa45bc8e1022e05c40b681852c6a254a459c15b26e50636143939312a5045e08b8207031922be23988b8915b5c9c8e848ab83524172454d3931199229e2db852c914705c40b69392913f0384ba2469f8be618e20c6c18d0412045a0c6c69f022e06341f0489b88d2515244bc0fd208d22560a996d0905f4f8c417487f852614d234fc117041221fc34f489382d605b4447d6fb1e3121fe26084cf2f6e15b2430cfc71f5e069c786469f840a081cb4b818d02d605bc0f582c9099e006c1c6887f110a26d44c688b90132054c04580b7286a1c5c34f86d10f7e27bc1da886106fa275a43fc16b02de07ac16484cf00360e34431886110fe21dc446885910e215d42ad943090ff21fc45588c1114a156c445c1532b7d21fe045814d10fe15d404c8e111caa265243fc9bb184225f2431c2c911160b8c44788630116053443f89bb135e389c4be488f90ee223443e941510b1222e445887710fa2164438886d08da14eca25940c9117218c045814d10fe26bc4be896b08da1b6cb27487f8aea026470880b7130a4f8438b4863915622c4452857501320df40a98ed528192186371847d0c9a212c22c882d87fe1a420c6c0ab0b160632394c37d28ed045e44a872911f2045c4168916860b0f4c0324117860a045c0b5816f107315a40f582112d2d045e182821110c62254430808b1072245c44a872911e20b9c08b86f9121120e6164872911f222540a7888711ee23c4a3488392ebd218e44a847308ee2434bdb8916860b0c1444a472fa432425c11e9160860b1ca447c88f105ae053c48886db10720c143c5877f0f261cb4431888711ee03f49d0887f055218fc39784731219221e0b8816f05c64e5243fc72911f223c416b814f12221b6c41c83050f261cb4431817102da4e8410c846311ea11cc48686e30e5e1ad4b5a827c8e5f1ca447c88f105ae053c48886db10720c143c9872d274221fc23188630e5e1b8c0f1869090ff118c431872f0e5223e4441846d121a2424371887b8c9a1a52431c72911f2245c44a882d829e23c441687930e5a045c48486f910c623da08bc72911f2053c41687930e5a0b6c07f846f022d218e39488f908ee4e8241cc729107223e2397c72f10c5211642287952839218e48b85dd0e5223e42698171098205b447885f905b2218c48686e9112a053c416878b0f1a1dfc410887912121be423d88f70956536410c812f225223d243cc46f119d218e4318894905b1ca447c82d902e205b4416827f0502))) (q (ReplayFast.packedGroup 6 0xd5c48a83c51312566c4619718860705b40f7830b02e213041ea93f706625edc20482e7053e38141d187572222438c3b4978a831b08440f781f1061609fc1649689060606343c987c7122d0c0e0f781f10616018c08b898d12fa4f7c3ae93ee844b0844119806302d605b483041f1844a05ac031816d03e2415440383031146246a181c22502d6018c0b681f120aa201c14888a312b907c60f781e300c605b411284150606201c87c81e11f8e07c411990f683e305b4260801b099e0e741d190f121de07c41c6480785060a2c0d74415844a05ac0b6890a8607228c112806303de134c0b884c102da2574181820f05ca08cc48d85f921ce08f414891de8607045c434822512ba07bc03182c902e205b44a1829302a60c0436b90df263a1e3c48d86a7105608f430f422582e205b41128303120a243c4038414921f0834487441590d21054487c943051a246a20ac117012e05ac0b6817100c6414c6d482f103de083c16f8959123624fc44e8577046e03f40a6883d20ca1d84201812b2eee416c82e84151295201e0318171002e05b40d5891b046a0a3479990e7128608344034905860605b40b882251236018c0b68171044a0c0c86f816b20aa08f487d85f3081222744b090f52eea0c1623a8952860707bc0f081e300c605ac260816d06063f1c87c83a321de0cc41ba83732de90c0e1818283050e219410689228607018c00b816b02da02bc1818305120a243c032837720c1243e0b5816d00c607bc0f190632dea3c740af837307464cb2482c0af06060c140f781e300c605ac0b681ab120a5bd4797815f06e60e8c79b4905860a07bc0f18063002e05b4032837722420dd4298c3a322190c160f781e100c6005c0b5816d1f5606ac78488071fa50c0e0578063002e05b4181806506ee43da181c1ef03c6018c0b690f903c23f1c0b596f502be0dcc113c3a321dd057e26084c925a1018e181806303de243c185890503c6057c08b81ed042a0c140b584c10036133c0b684c91d2e0f4c298970d11260f34198838d07460e74919415f80c60c0c0b6817101be09f435683d511c6057c0f7890f0616078c4828117030a05ac26084ab01925c34484889306625edc1fe82e7053e0e8c70287570ed2089c492c1a71f05018e0f7890f0616018c4c489250422263436c81170aee05b40b88303063a260413f80df1d2e09f44c885fb085e53b4311492583de243c1858063131205b40b88303063a260413f887102aa3a5c618899080c70c0c0b68171121e018c06f827d0d6a1ab42fd8e97063a09fc493888102ae2492493c1ef03c60b240a983010f1e1e4c415872d124a24c44f186d70c3e17742f089e7110e1a4445a896f08c64e82492c1ef05920c043c7882b03c61b74a2a8463124224ac4e4861f0bba178434889cc924330c423988bc92331bec173491783de0b2408b83a5073a581c62289b080c708440b6817106060c740f7890f04fe078c482801702d6132474b8233122a244c03183cb11265c341ac8379080e0e94b8c49139226269c4d0842f133524560f782c925de277c4f18e412ad5244e4898433085a2722489c9e30862270a181c1ef121e0c2c13f8117030a0b244a1830303de243c1858117030a250c13f82c910d2054c18087930e3e250c434889d022e022ca30490f822e06140f788a31236243c4348915051a250c1078912922b228c08b8185121e21a44828915113a022c7fc4915822e06142db8869022e07b40f7821512272564172889d0b362582487c8a3022e0614106894312360a340f782c9041a250c181c21112b21b6c1818791102a4be408b490b842208cc06496f4921305b40b7816b2dba3d12113c17102d6428c83880d50b8e089a483c1811c0e052213bc13b04ed24060a9830890f30b6c43c42e988d60ba220cc5770831217e17d885e91ff1b4c74848eb89265e7a473c64d2461178e2f18f3c9013057440442618056098246cc6dd2d4d231627296f680bf037402f48bf8c065d1a45dc6dd2e5122de1b38ee4865b00640f681170659228616896be907305449cc4809ad3658923bec48b0ef91aa6238925a8bc706acb79459785965ac2152d173008e3f820f8c3c9066107be08b81ed03de24240f8821483df22fc9f581ee84b71b8c49d41f1917e51c40f7c17102de22fc9ca81ef04b607c448481ef02e205bc45f939512e622e4168893483e30a9445d81f0854b22dc0f8820d022e15dc2ab971103ca1b64239885911b222420f8c1f103de22940b8816f117e4e5415242ab850e214a153c7930e3e5182152c96505a2248a12dc96f118a22d20f8c16f117e07bc0b8939503e2243c45041f182de22fc0f78171272a0b3448041ef83de07c412d889d054a220c4a142a582e205bc45f9395127e227407e820d041e21a4483895884b707c40b8816f117e4e5408b825b1142220c4b2820d041e21b44b9880911a1096e45f811702e205ac0b6816f11ce438410c825b0aee20e449a425b82e205b447390e104320aac15382a5022e07c445b848705e223ac2f181f504b6165c107892284b71d843af812b04b61aa22f1c1f1116e22fc08b80971216155c2b488ff10b2178c44248ff841a23fa485c16b02de07ac482c01b2a7123ae0f8816b003605bc47588bf0aae15a4441890491cf07c448988e7022e06144854913822e0614106820f1122) (q (ReplayFast.packedGroup 6 0x5af49c6466d81fa045c04b81ef05920864154808b0d3a50d22bcc6cd0ab653e2281c6070c6d026e0b8816d1151004e043820f00c607bc164811710ba234c00988e90dae224404594368027004c043885d11a6026c36e83cd11c1026e46981ef05925ce43c68821013617cc476409b91a617740f7865d05ce1be446f88791121021e043806310ba045c47288ed0b362242044c46f1229021e08b81ed0a0607ba009c1ef0592045c009808904ba026c043425d8db215dc987408784ba004c0438089022e1b642bb8579282516f623989408af3045c0f7857913760b944be457982aa025c38f80b70db21fe4250839b2801097604381ef111a097417288708a770fc42124087811214ec42c808710ca5224436453b8112004c08b8577099f0554460425d822e004c04481ef0592026ea038791102a1062044c08900c62242044c117002615dc04484cf10ee2204436809b2f6e2234366825d022e21944658869043253643c2875f25ee217212ec0fd022e026c24681ef059205c40b6853b10e20c1c3c9878b2a4e4c6ca7a80d903ea17ec12e827d10d1133e08b80130b1e07bc0f684cf0a070b9410a44cf8026045c031859b11d9022600986f903de0b7c43140878df221f407f81ef05920b7c43788708027021c1078013126607bc164945500c611cc44840138026018c47040879172004c4ef81ef0592021c4f78089131a22bca2a408985ca07ba043c1ef059211d4a2a898d05be24d4a4489728027133c4da97b7110a22e4009808712e6022c07e814d022e025c0f782c911e202da043c2df03dd004e4f788851172053408b8579091a215c0f782c905e20b9c4c686f90da223d44eb94370f261e2c3c6864308de021c044872d0f121f1c98d88210e7219b4337944125e2505ca2293df0a0616f400944cfaf6e0f4c267493186ba409a267c4cf00360e3449b847b1276018c10789311122237c499893d8116098a49bc4c106625a5c49b81ee9277045c42c8877111a21f4b0c82e8926f078c425493380c6234a498c06311d924be2bb8534828f050c0a38048925b0114adb492b8a4e14840f8492981164bf2493c6cd0bc20a3c33593fd2ad5248e118906c92434de428781e6923702a400f491790ce087a489c91329bd245607f903524c657da489ca790be64ccc41a9598921f03fc0a88e02921705549e8460b8846527c305822e92130824a9749078992143c28689058092007a47dc13d1bb523de15a82e6918711ec255812f295d230623896f08bd71444ba04019803217aa45ec0192d4922d600c97b0916300646a7465180321942230c01908c1041e00c8106914b0064ba748a380325cda44ec0192eb5226600c944691270064527451d80321472444c0192db521ae00c93fe908b0064a7e4835803256e240dc01929b5201e00c93648eeb006456747698032513a3aec01924951d5e00c93b08af700642bd46a5803220d2339c019266919a600c92e08a63006498544d780324ada182c0192569089600c92b8803f006400f41f18032135a035c46b0aea156c366864300d6210c334418d80321bf42a897b080c707bc03181e303c207c413f830b031a094411285dd053a189c31785f3060a17740f782c905ce1be42988995130a11bc352875713125334339977713011d5e47b81ef0592045c3ba877910421d7c9af866d27be2634367897d079a2622298c5dd03de0b2400d84cf029e0c043c7878d0eee2084a66853110f2273444f977707fe0fec9e7884a8a6321ac4df430583de0b2417388a51132230437c88b12ace190c45a881b08c65dd2112c18d04a207c40f7830b053a07c40f781e103c6018c0b8816d044a0c14269cfc5008e43a2182c61702d605b41828fab20c60e9482f840707464162182c16d121a009c01180f31e1108960f781e103c6018c0b68fd7224a0e8c888912306e6057a0c6c1ef03e20c2c13f81e3031a0a641128305128607bc164889d029e0c043c9872d09a61b7cbdb88e712a65b4c4a744d3913a250c0f782c912c2134c17386610df223ec4a744d3928607bc16482e7053e2112182c18d03e218bc14c816b02da03cc20497190be65dd444e830512c108960c681f10532246c0f781e300c605c40b5816d20c643a411e912501e618bcb86418d831a25743ae822500c605b40b881ef03c23f140b58fab022e07c413f830b132214c43c5931b27be26dc18e89c909a613040d7823d1fae17e42048fcf2f6e1d5c7e8475d831a045c03181f104fe07bc18589910a621e2c98d93df136e05b40b8895d063a27240f184d302d6130483190e9035e08f489285f90812446cbdb911f0eaf1d7445e89e30e022482112c18d12ba045c03181f104fe07bc18589910a621e2c98d93df136e05b40b8831d044a08443ae83cf122908963ab82248ebb0f3c1e589128a6307bc164956b060227ac0a98211111106360f781f106160a740c685310eaf07c40f7830b022e07b4a88453183e207bc0f1816b02da14c411280f32e1914c60f881ef03c203cc449422580c6006c267816d044a0e341ce9114882b102c3484303873a0e8c884422583de07c4185811703da085403184c102da0f241988530831b05b40b8831d03de07c4185827f03c2078c031801702d6133c26482110466089406f815904fa1ab435e80c91212224cb8680bf120e0c0c0c683cb1226) (ReplayFast.packedGroup 6 0x104419c83ed07d210d406996072b2a583c585820f15d9033e4a8885900b2101c0a3893b06660e4447889530286121471c8db11a3238bc49e8e2b10de16fc01180331c021e643d1879f0dee1f2c38987dd067a0ce41f683e900ae10e421a84ff0a02026406780d302aa18643918441273d051e4a8885900b2101c1c889530286255c44088a9028e24f4715893f1bd522a674d8d5d127e3a3a440c35b03ce24cc6a183631ce1051e271885900b2101c0a38d3d1d7e0ab601181a72a49051e27188af028e0ab449f81e7128a36b46fc42ad9a8625140f3414780560c6c3cc875112ba051c4548d42828f24fc6b281e7055a22040a342ad827a22bc249849527560994115936f053e0ab40f693671c2d25760f0813c92af254442c8059080e0e4447889531bce373c6e08d251dc638041b187990dee23d40f3439192a237546a6885900b2101c74183911d4a3a8449f835b1266079a49fc023127e53221c8c85900b2101c7418d4d0046050c719813d115e124424a893b29921e643d187510e2600c46ff81e704ca36b4115822f26de005415684cb03da38741c888271d69254607988ae927f4c9c018413d92a604f242ec36329c904f642e88771bce079c77581431c7224fc457885900b212542038e9b0056255c09e8d5d2baa3abc1ae94c90f321bdc46889611c1d04f642e88771bce079c0a18e39115e1ae409e81a712ba383a42ec85d1cca22bc079895092c300ec6d6495190ba216402c8951080e39624a8c85d03ce34dc1b18e010f461c4c43b8dbb0286389445786b9027a00c44ae8df08063008c01881a700b521760f38877048a0f8c6e081431b6222bc6ea89610f321bdc4a88dab0a1e09949bd885c92c322bc70080f31a49257e014831a92a321dc1228dd5127e0f8c6e0849510ba57546e3835d11a1217612288771a4a24fc1f18dc1028636c445786b9027a217470087990dee25446d5895d84ca4dbcabf822a92a334941b188f492933494700879f0fba1e8c38987990f961bdc1b1802511ea250e68b85bf10b21214771895b006610e41f68339086a015c30c80cf01a602640aa9492927f21dc4788dcf1db2091472f48f190b20ff402c48af826a254c72988af1c7e091443b8db6915f04d4727813510b201642038e45074607846b74143828608ec11c8953115e079a395c3611285050e10b8143026a1cac47881db1b6d23c642c80590812079c39588af276e37549db885900b20ff46e780f31a4a0f8c6e08e010f321f2cac588f0915f4edc6f3472b847a216402c8409026a394c10b81e11b4a24fc42c805908121a3c782840707463a6a0a1c953115e21dc6dd413590ee254c4a48291050609fc0a186b1091e124c35f8491092a18dc09a82c90e5625446748cfb1a023184586827b2da6060c392931b27be08145ee495184fe2524148885900b2254420383fd12be373c6e0895b12ba079a4afc243034a3b642088e8e8e5704d4164895904fe252414682910d7e1ac431b89510096123c2498491092a2bd46548c9f196232dc0a896d3085a1cac649871d171a4ca453241358d7e09fc358885900b218dc4a883fd12920a441468143092604d418b8b55195209ec0c1895b048608fc736495b9b9e1044771495984fe251a4a4c95310b201644ac8de712923b8c1fe8dcf04fe1ac424986bf12a218dc208861b172525664a9885900b225241218e8f12a2101c74d835d29c9252613f86bf12a61ac44a8863704fe1afc0a1818304f6254c4a481e712b2379c6d882410456256c6dd495d828604d424a80f72baa371c1ae88d12f0210e24adc2df16a92566121895790b201642038e9b29ca0d6c1ae89331d5d254e42c840900b1254677582431ba9253e9d681a0929b303460784671829252e01181ab2aed021e043847508ce2b224a2c493092a25124a4c237046a379a4a3c143026a03da4a2c50d06b1250e20888d12a56358a49dc93b1a9a0d7c741494185360b9a457c8af1cda08e471c493f8d7204f418587eb8fd60b9a49ecd5d047a34c249dc36106ba34f249bc50f0a5d24d62d593769267124c24a97ae9237119c54e49158406085247ac8d111e322046e348e99a9a34a46a488d188224b4a466c0272a25232e1fb840c9173020c00f48af847a091471248a99102079a446c4e3047a5baa443ccd508d22c0a442c433085e333a440c493092a14341b6835090fb16ec2df8e6b1b9d21de9db81e68f0b1e14581487183a6080a437ce2f082238b2436c5fd0da6431a42ece651baa0914775485990da21641f1885c90d321a4247849507b521b6434848f092a0f6c1c9839907365ee474a95751af1216624884952ac621641c4485d90ba39dc76283a12aea360a434c5b703cd21960438c3e90c716fc2e08e7f14ee38aa42ec39f073239da42cc4bb0922125498f885906625ee442cc8591d2a0e946bc4859873e0e846cf4857ab663772399c0ff0912026439982e88f0b5a2c574475f88e2581a37cd5e9293d026e052891a810f2b2c2378c348027018c4638087002609fc031820f12660a0404d466f88e25152336cfaf1ffa08f47ee401380c6021c00981ef0592083c49981e310ba22440a983010f261e2c3bf866d11a21be444388df127a23b2336c72d02a6045c04b8063112207bc16482f102e205b414f80fd05ce19b4466831d11ba122c09580d904fa)))) (q (q (ReplayFast.packedGroup 6 0x1b4c31149f389c21394b6c90d493770b1c32989ba93e301dc1e241a38a1e068a4f7c39324f127b6685847508ce2c4a4f5c6bd0d5e18da4f4c653058d278e35a89e293cf227431949e588ea5aa24f1c5551361278632c95ea93bf1bac46849dd8ed652b24edcc95180e178464949ab868226aa4ecc03106ad275e48f819a93ab1ad4158827c91d323a442549b58cfa26d24e9c9b10925273e80d96cd1e31273636f87229397037402449c9924206824e3c26d0925182e96b860a938b1ad4aa085450ca607c24e1ce730c1e07c24e0c125016524c6498901a937f0e5c85e4347868e146a4dec3c9275526ee32b81f093730be42f59324936f530494a49b58d0e124a4d9c5eb06a926c6308860d03e126be23f8458935b153c24949aba8c60f824d4d1a1243a186c90749a7a3da0d748fc49a5a27244fc1af8f449347227431a49a18d2a1ad428d8530933f145cbe7499da27a45041c9914493371b7c34949998d6a1aac31a499796e210bc5b445a789ce18c42d3938e932b227428f49938cfe1daa4c8c3c507c103d607a80ed1051263e07a80ed02912636aae863909de22724c5c0ff0c86523a4c4c289035d261e03f8148930b041c22e4983838e15524c0c65108b125fe3e58bac92fb5384a97497b844a10920a3c147035d25e645a843892ef01fc03d86fc92eb0abc15b81ea92e71ae411749718d661b0431b496f8b4659124b6c45504ed25ae107829c92d3044455f4967857a073a4b2c64d02151e0617a87810925051e0a38963886610c4617496185361bac31b495d89261a4417a82e692b711d42338afa8efb06143be4959820a007a4abc6370c0608ba4a9c42d181525467b9835f23e9252607480ef1275251e03f838e928b139c9b147c58f8a52aa4a1c2f701be052249ec6d502aa014cad7465587021954bcd83c4927720a4047493388f652bc35684aa925b0cb4101491f808600fc0a449138bb2363a02cc2f905ee01640c048f580fa0522478c64505aa526a474c38d0716153c22e46a58d4a1342468c6070c7522be1b7842891532d5459a81af05122ce2018c031125917ae01885ea910300c4489418d8062063243ec031278921de018953490df00c4b5b471580621c52434c0312edd218e0188d9290b300c4ad6484980625cd2414c0312ca91dbe018976a8ed700c43b5476980625d0a0d1c03103451d9e01893308eab00c4b98472380624a8a37ec0310ea91b1e01895c08d7f00c49ab463d806218f235cc03118711ac601887688d3300c4a3d4039806200e2339c0311091186601892da8bbf00c4999451f806219ca280c0310df913fe0188766896700c434c4495806212ca249c0310d8d052601881488923053c1668bf52741123e7c88f7d07423c4a220c0312ed64f2a21cc89d0c6d079e018892d06a900c622081e7087200c2220c03101e61ac435f89530c6d10e62db94ba87c700eca104391830a57ba0dcc4c5097a14ba0a3cc1d085e306202ccc57030a2f42018c95900b221a401897b91d0500c60a38d4d10ee375401180310e861e84a6440318062375a09ec4b90661016609e88771a4a00c402c83e3168a34f202cc85900b206e42038d3c83730cac1ae8880827b051c09e88770062216402c8409080e11046f3414381fe583a09ec85900b2101c4a381b9092a079c0a38877028604f421c8dc11c021e6437b88f51b5504f601884e3027a13fa0a1c2c900620e440d7885900b20ff430c814710ee060c24784910286256a248ce7f08223afa247c03110b2123c2498491185a30bc48f8ac6892b251c0a3803103ce124c247850109c604f442c8495185e13fc287885318160a54102819c89ff00c427f44958062251c0dc8391091e06bc2178acb03ce177442c80590d721ac424884950d26120a280c85900b20ff443b84391292370224ac9350aae123c0188495184a147c61d85752e360f841068c0e89ff2d146fb44fd83ee07aa111c4110445121625e852c8873216402c83fd1b9d0e4630b814700620e44317843900460dcc242814310c6544a242c03108832d1474d4439828e21dc0188de710fa4db41f18dc087231ac435f89530c6506e60a3885900b21ac435f81b90722102431943918062123c2498c19183a0cf621781ae8373123c24a950a828f123c24a835b2a16079a0a1c031168904f601181a729c504d61ad8b4481a716dc9c740cf98160cd46044031827a076c1c8895111e2254c42c8059080e051c49d80cf0062379c6e78dc11a4a1384012831b0f321e8c3cf86f70f961c4c3ee88d1128500c642c8059080e24ec4a988af01a63a6c69e8e7f006610442df803108721f643a886f70f96234419e83ed1bee13f40078265033a08ac0f681f7053e06e470a4031827a22bc30b81430f5e1c4c01881348287185c09e88af11a204d6ac38df681a7216402c84071276254c09e82c9028604d401584e506361e643cf86f70fba034c76c824b1aba104421c876f006610d436a8829067a140430f40d389ca00ac42c8059080e24ec18d879f0fba1e6437b813d115e034c6a488e90872099430b958281a71394015831b0f3e1f743d187130f321d4409e88af006624fc02b81e701a610e46fd826504564dbc0e9829f03da078470c93671b11034e09e88af0c2e177c30c80d32b0e37ea069c79f0fba1e643e586f7027a0b2409a88590926) (q (ReplayFast.packedGroup 6 0x414eb1e936e9e77414c79581a51e75414e0d581a920bd40fe274852ca03f527c80f50378272080a81ac10b006140c615b810a9217069c876446788ce534c48587f1024a1f8c81a4f9983563e62815d3ab06f134c68f0908b047a08bc8ab48ab9a6222aa812c56f2add408eb7c908ca03f314caf99744a0335064211c74918a6108c21285172be53d761b1835d1eb9405e304955ca00b05a40cd95e9033a0394bb94f298a1a14ba455c8ab1e513216642909504824322801d085233a09148ea5001aabe4bd2643c2d105ba321a7f8d6d106125a246874fe78ca60b027bfcf7f18e60b5465f4fe19fc2325416e8ae89fc753841734fe185b20b5c5814f739ee60d5a7efc9e103a65e927edd4f324ca308a25fcc1b180e2ec460f84bf182d3f5e90d9203073a402a7e8c87709a13f3e2df916a9f933f8411e901e9f8341447f38fc09f8b011c8b94fbb820e360a7dcd633003d3ede261937b10e93ed613382af0291202e405904e8bcb17948384f019e0205227d5cf8f1f37091411c91749f1f42b411d90709d2b158c74a418ba2da48e4917818b226d3dfeb618af49ee74d442f54f458cfe19d44e94f438d7a278a79ec4b9277d3ce6118964110b10d1e1a385309e6b477c11e91549e673ebc84083a120713c765a5961116fd3c565648ad1158a16445664ed58d821acc31a43d9a5620f6476a83931fe13c1676291d09e0309f408283b09dd721dc76f4ee5935a0e22771cb392d9e2d026b2c6e51ac93b7e2f997a6935b152c4d64edba8225e9a76cc6791cf1364e39189c8917f22fc4038d929b1312e476f462d8c5a362276ad2b11fd93b168d8835d2375268e2b589a29d8311cc5814ebf9cf6134275ac6a328b13abe37486329d4b1b7c34a49d385ee274a750d089168a46c274dc8bf11793a562b58d929d231ba41f04e8f8da63a12741c2b72a5208b273fc611284939ee26184bb0a5d39e635a86ab0c6539de1ed83c51ce73724bd2952e9ce31af4736c6b70bb62112242c4c50909364e36f8d929cd74f2c20641218996048220ecb45083939967328e6b214e0e6c7d94e6b87260e5c7de4e659f6e42841d090ba9b13189c43b88b493db125c4f64acf87c62b3a3c0c6e70f01252e121894a921f11a448746a58a8a1a922ebc5d71b1139860a893188cab160c32a48e391c6004a68cc5d71a31397e1ba97688acb15942af8211002607c2490c1831241396628b84929ca71b54ad74e4f8da6531a722c0c91a9d38fe36993ee8eab1b2c73045438a861d5271cd55f07ed15ee10880130af5389e03c807d0df938967128e2705b20b6c5654e11848a08ec83c4de79bce0b5c16e8c8b197d276e16482e702123844645966b13b538ce473847f08061162310c2790c42135a1d3c3a72d8a1282718d68115e9276e4ed8c8d15d2517464a4e2f9af22b041488af49c5b0e241c584c31c5700549834e27981e0b745784e25963632e416b8c3e9c3b09d413d81711361226631088988f3b2ebc5fc8c0d181e5ef4604455d8f3a157270dc361234d25c60e282c68033265400c89709c330e548e14e179a16052270acd2516f6581c5b24c4985063122708cb172c0d383e54b8b8105b62d92706c1051e01382659d8a9716f64eec5b24e0795ea0a2c5694e059eb60e8c7b34dff9bfe381460782d118dd3816ad382d717fd37fe57895a715c137566ea8ac2969b053cb5095e30bfa2d326eacdd5160137ee57e8cd9191e31dc36b84909bf31b2c2f0861e9bef2d045d182dd153d016602c8b7a9be3120c1fe86510bb531d6b4a81ae889f113c241477b8ef62fe22cbc59718e937ae60a82e91819379e6f384332cc62bd26f3caf9085e2c0253bc225084d1e16b03878505b60b3463e457b8af629da6edcb65178e06146244dd595ba2c0c0918ad498f72c04670948918f5373e6e38f13072a3c6a6e3c3a3072e3e5205dcce1160202ec63d4dc180fa073a6ddcac3180e0b6c6114db7ae1236c642f968e9b5b11c42398af69b57227c07095d501ed270e4e184929b53228c2ef4da5913a29e26cfc6e10d2d366604f801e9b2722744f3867509253626158822c9b0701fc1c54d7b856221626bcc28d052606ba6b7d5e92de91d5e45f85f314f21ad430287571759359632684929abb1adc34b4d4f9f3244640d390c49a9b35340d581a920ad353679181a51e6935268d0909903563dda6a1d099234206948804d33830234cc0d38db89a7b250caf093929a6f4cb47ad473f8e7e05fa698c1ab034a3ce2693d6671a4d34a60c1819d124306044904d27a85615ea443d5bb2bd253541a847758dce168c31487808df31be418e42c38586072c3ba485590aa256c4434d2597022dec23a8a969a3711942398a9c99d311c46744d19857608b268bc9730581342e08389469a031b5cb274cfb972e11b454f4ce988ee2a7a1a3c60f068d2d560d291228a0b2d542824ccf83de00643494c618be65d3262bcaa315220a2454a4045808a03841ac4c4585ee07c44d886b92c79306660c95cc988310244254c3996762d941408b4a985b2e8c9778b7298330e7495248a9a3463fac1d19194827b04f40ce4505915206bc149850497eb142c30a4bad8dc21a4a5c6cac308e6307259ad54707892c4e1b183612b692c364d89438959f056c17992e526b2068a53bc55503e1194e32b86531255293e36392fe8c47) (ReplayFast.packedGroup 6 0x12aa8d7c3cf2357418410a51a9925a08528d3c3a10651453e8a796d0a33b5ddc3a4829ca2e7038421386ad22e546369068f75212e54148f55183a49241241cb927ca2ef193437d93af08b2041c09c969300913c7ea9f8f1ea26f085489b83e0a15b42b47c381a7222138467088378a2e71ad435e89c29c230d0c1f0472f9c221cba78fc19d13ae34644904a0d9e6208ec78f42d5943a0b54506516b9d0a28d49738a1ea2a3022c05a4bb1958628ec6118c1f0b362ec272ac5751ca93a165048e851641453e9fc8594a29b4534116964110d1453668b9641045d257e462895ea29717bc33a85eb117945162a3959aa1830e5c860514196862d045048b210b7a2a3a268c54309a144fe3138eea9c23384486782392319425684a913da27a08ecb9e513da31208e48645095a426457c11e9094928f151c4a35137a0c2314c0c74e178a8e0ef470b5133872e0e8c9404a8b9516022c58c5131833a24843278183030206740cd89d7124200544b2512ba6a63e141d28f10a25306ac8655127966e2a3c1668b38a24b3e9cb82924e98af5aac65f4ad995b2315a81ac47f1b91385654a808b141d381e7078e1495b3381c149828715b13dce7b980152069447e81983952035446e30d904ea2330e044d85115981e30545608c090f8a2eba884ca4314c20a3c54551018a621a4a87fc031029201e400f50f7860a0122878c9b1284d36ce6d98e3a91eb01e447a50e9855e09d286cc35713b2435600a810aa1630d441a98d71898635c2831d0431e320d8c80d505d9ed20d8c8da500d9c363fde7b08ff72359388e1de81489b6736cc11c8e228ccf199c8f0866523b11e0615c90628af718142bd40e58dce0844009878110b102a607280a89f030e8c7c049f180e227c2804c24523693fde1af91b8815302a4b4e4fe1940a40344fd4dbb9fc236ea702ce051e193cce03d838e831316c40c44e1980f605224c6d0f7131a0e841d191d8931b3fec1cf8ff6923740247ff91ef074a47aa474c8e921fe0e7c70c48e9a36647641c991c68cdf11d448d43dd8b5615844c641898cde06242db8209041e57a447483dd1e66412c83c4f3387ba16dc0c4820911d2083c337818303024d6484e8f3321a90f762db8189041219bc0c1818126b242741ee8f3382ba250c4eb43dd841257a410885a507ba0f143a6967e93c700549a2497387463fe2474c6e727da4d843918d288cdf06242db83790b870824af445238bde17dc0f841898b6e083c29186390b864f24b7a85b70c721b9c31d935927da18149b087230422004c337874b116a17cc0c48c3905ce36da337c5b70dce18e49ac863b0c0e181433745c38a461b9c2db863b0c0e181431c820f23a2170c7999359216219bc5b28b7b0be63494429466f84220f2482e80152a2e23a2291c20f0a4619bc480d359213a05744a185048cdf148c37685b707a6083c10885c323a23ccc5088a9702ba5edc04584ab08f643a2153c2a71201170e4b996f48a47083c10485b70b8619bc86a850520f2509c0b4904b0c22148c86c83b9063119be2e1820f0cde07440ed93590a0a509c9c986b5058a3bea05cc83d035202e2337c5b7079216942e1820f0412084400996f526b2141485c9427272605a4308860d0462417400a951711d213ec20989b1038e07ac4f182c906f619bc9778a9516e62c943e28b668cdf42e459e8997051e19bc5d445c3841e16dc2e189732dea47447048f33a3620d8c7b24d0196f62d9454b911b16f1170e2db85c312e70774b3f45c38b6e082410885c3284e05a4308905d2a2e59fa474c409080623a22e1c5b72dea04cc9ac83c90b7216941bc835b12e6170c680840d2232474488090f7215e53947998b3c9a0316dc2dc85a5041e118cb3f808503c2075488482bf035e2ce459b8d01151d170e2dc85a5041e08443b584090806170c25d85f7222a4aaca8483891fc607aa2e1c5f90df6446487885c32555446e2348852a233084488ac74d220144260f0906d220f540c4b95101abae53948d990ffa35e0e648d450f18422004c2c785f903e2197429885370d2e078487b94e52e4a43c287bd1b3235e0e947f650f1a9ca137484550ed80f602b2874cb79152e2d941318b809bcf051c6f38e24a1cb41c411b90aca1bf437c12182371e3d437e7ab82351e614366108951706ad435e86b808e9ebb4524840823d2369386e7ae8e1b1eb525464a891e8a1af01dc0e485548abb278424144dd89ba157418d5079a0f22d9459d828f16fd43562828169028e2ddc148828d2cda41e285ccba116da0a3c5a04905810621ac4824f7fad863dfa85bc15d080e12aa858c4092ee942be1f884211dc93bbe30d8eeea0c7154432d45238a46418a852c4810011428e4d88195284d400e93090a2990b321480150a3a0b60de2719c64d1c65428602283788ddf056c3778316831b05bc0c641338266050407b457b8d6a180c2bd509d82624f62602cc0514352cf659e81af085e2d02846c50d13b141e66bc8c930522301a79bc1a51e6d07360e68202a0eb124c363858ca0e702a4a1050678d8e07c2455c8ab2da94196275938ea0c757ec1a895bb0a2a09ea30ec5dd0c3941862c590609f3347447cc90c4a0c302ac101505fabf604fc992861104f526f64de8378a0bb0de41e48358a0b7124c2f58614a0b30054085891ea0ab06a41b08363220d))) (q (ReplayFast.packedGroup 6 0x250c20d841d04fe381c241955f1b6d1076703841d242a5a0c220441d9b6237dcaaf8105162e24748c1441b84de0f9406580bf041a0a744a1820701c60484a568d8926ee0f6c07981d703be078c0f2855704fe106c8a2841d2dce118c2418e252abe520cb2f8f7f1bce393c24d441d88c60a7413f957d2bd2527c1e286b7058210748258dbb2d1910766f381472e1237ec3c28c8b18f5106e106820708360d16b8c96e7083a0d1220dc29d2afa103437c93cb08a6106c4d28146883b3894aaf8b1684df09bc10380e30b8a03cc1bc95e9083a0f2c5918121041a1bcc05f80cb06b6075c0ef81e303ca52b414e89430906451443188fb2abe09a42278db12d1a5bfc4118b3c889f3914b73900f10be3dfc641842f181510760718121295a09bc071820707962c8c2e2820d0de603cc20e444199d230b220ec35b06f2081caf4840d017e032c10681d703be078c0f2829d2a8603ac4a1886311f61ad41348441058221341a28db1242a12fc7ff4345ae325b9c4b4888e84df038c2e280f306f209bc18a82f301c6113c1f083c1068a0d0422a80eb0839115609082f3052a400a227c0f306f209bc102831505e6038c22a844f0d6e2772227c2f3089e1af44ee445581e60de41378313081a13842ea82f307c226ac1e093cb08aa1252270c205062a0bcc2f5844f0ba2108414a8614889f21dcb85849284df03cc1bc80e303ae1bcc10a82f904de47946c493ad264607f4aef899f0926107622780f1029109be07186f304de52b410a82f90b92173c918876a84df03cc1bc840d04de17540f181ef03ae07941f08341279611548ea426f842a0be407186f301e60de40eb841d0d7a1744210905b137209a4136826f28bd10760798379042a0be407186f309260efc1f040e3af6e13841f283db019602fc2f381e303de158c2b580e30dbe17cc07989e7083a5e74794821f078a1aec326891d00fe12522f3c1e301c613841ed83e5040e08342b1856b03de1b7c2f989e72f3a3ca40dc85e70cf61934206889f2795179e36f827f043e177c39184631bb5138607181e303de1b7c2f9837f1d36158c2b581d709c207bc14c8d8b0bce4792270c1e303de038c36f85f306fe22f42dd8867043e11fc74d835b0c2e158c32e80f303ca081c1e595610b1a177c0088d3909c236822f3d51d26de07fc4ca434d85962b72194d4e523d9062e114939481c75edc071867f0cea078c0f785630a46248407981d7065247946f7818a865319fc33a81e303de158c29189210ad6083406580bf053a0bdc4d880df1e02452c6cc418b9c220f92071c5630ad603cc0f181ef03ae077c0f297b701c60d6c1f283db040e083414e853305ee26c4b849063031621bc1fe970b108a45cc892962f209647fc2dd89631199062e106829d03de26c4bdb840d082e0d32071c0e30d0a19ec0eb832903164d549bb86c70a66418417983cb04290ca61ed83e1040e0834871829c8317038c342867b08fe118c2b1856b01e6078c0f781df04fe062c103820d07960a7468089b113a65c2c42283fd2b22176cabe82291a9e37ec42996e48317038c342867b0ac615ac32e80f303c607bc0eb81df03ca0f948f983791c220bcc10283bf0772470c45e83fd0b761ae419491410316179c69f90a88653403c41196ff1f1e0ca48604e39adce02368fc808d065308ec83d40e381e6078c0f781d7081a0f5c20b832926aa4ddc28684850a6638e41f0820d019602fc14e891112864e24071810707ed38e61e591e505e63594a4393ca904753947cd91a68653078c20b83d7081a158c2b580f303ae077c0f2834d07ca0f841bc8e11077258c4194408d811a487411e9162865339944d28b4506510d360f78207041a032c05f829d1046250c1ed8e391222218c97d96312552146c1a6801e9c730994af493952e3a0f1220bc6af082d208e14e81ef06f23e2caf48e391221179e4628b452182179c41187a112be38047834def85e61b1a446cd6b09c605fc6f7888c9c7338e497d4cfb9a3633ea7cdd4e51f353ffe7d894e51ffd0f5e35683d685ab0b544fa5231842a07fc488c911053948ae1ef93f707b548a6b7e9560a44715dc2ba8b2892df4494b178f4f1ad6243220ec1e303de15ac2b1868513ce22744b7852f10de143420e5213802205e41b18d50a3ff4494122962e9d8f3b1c8fc83632c1147e6b73808d21a5388eacd8e229bb7060402cc05910a6376a807d6e7111e02344df8ec7a34e42b411d90709007200c80744e1899a13849dc4da19d8e0e5c6d051f5959a022c5224f2989ce3ca2871c2f701e6078c0f7856b0ac619ec34289b109265c2cb1c8378a0e33d2c87181a720e13a3e5088b7d152e2dfc7478b26a217142c4374d3f9ad6273c492910a883b00440bc836306ba34fa0c5c41d031547ce1bc91c323c947ae0a997029b730044a728db8a3d33f440a091e786da01228f2c21520c20f825bacb7d16ca50bc5ba418b8316483a8eac34507820ee445c51c398a64c8c4e950c1a1823f0a885d0e321fa442cb8090daa37f1b1c9bb51b7824208ba8d9c1ef0ad614c434a51a7a11e456c11e91f08577052415d823089af135c13e49cf918a138c92744bf87360e84b4991e4868f1adc1a3406980d212fa4d2c72f1cca02348d39164811b08e4122919080d3273cb179125134a01a4271808c857f0b0415f86ab025a) (q (ReplayFast.packedGroup 6 0x290a5fec473158d2fee236847719652ec68039201073648325bac4c50c92176c1fa896e96474aa400f4ae588d62bba55fcbfd2b4a302a549c01306ce106c1f04a779302116c0cc810693230d9c4c849cf882e5ab214bc2970539271615782e6937f0bdca8049a7934e483a4dcc6c3078923164e788c5215126ae3a88747104e44d40c890da934b09a4158849291b7091411c88da92d30b9c17a896890e7025c439430d861a1bca4cfcf4f22da0d7c8bc499d9f260d8c919496fa0b24c1a4b4c14911ee124a4b1c31d110d257e15c8858924b53947e449139f0e08f47a543458ef60d1247dc46d1a0d212633a867f1091233687b801e91731784035485f9702589c5bd42d3990e2c7c1698ae489470544251482f97522e8423a8aa2847741ec84c823b21a5208e0458a8c90071a249c047859546022c50d462da0165aec8f6441d984611dc561432997f6301c1668ac285970b2c54942bb88ca11cc57d429793622442071c8bd0a62176a046c137055e09f202ac2f706a2221c3b495bb06a6131402082ba808b038c022805528c6362423d83150626078c0eb80f3083a0ca4909835b03de077c0f2808d0c2e18b414b97571cf2583468b88691ee658bc825912512de35ac486862786c60d848b3408d81e6075c0718045083a0ca402a820d0242362418a820503c6079483181df0aae52b41ad946307be09fc614822f033a02340d791f50b2a204c40787772636189c5478abd25ce2a9a313c6d3011645aa16acac7011628fa046d709242607bc8ff808d227a0ff41df878508620b5468b8d690d6a29dcab642d589360b54034c08b154901560f181d701e6038c022841d06525c2490981ef04de01542528d8900d218b44e28eaf2c1a182468b406983c6075c07980e3008a1074194970900aa04846c4826f03ca077c2ab94ad00d115061338269057609dc0a44069aabe5c241ad829d07fa1d242a080af040e0f3c1a8904b23fe06bc034843118160b6c6194541853a07bc1ef8215235e55f40c9848f9ad2007a02ac0f301c6011420e83292426078c0f78d890242015431694ac80ab078c0eb80e301e6011420e83292e1209bc15f840d25ae557c1fb949f12260794831835b03be3624137829f235e0f7cab08355015e399401689cf00aa3c54088918280ab35ac122899d0bce41bc39d87430ea21c442a08055091d107675f84d107aa5512194c329008a038c20e86e90c4e44fc3bdc2f305ea09ba313c045083a0ca407181e303ae1ba431986092c1a39e4a838d171b1609ba24dc2dd093510760718edb083912fe369882f0c3d107625f81af065201140718557083a2d0c59d8b47151e1b4c1ea82db1d0a081459c441d81e6038c02283291b1212fc0f181d7083a1dec23d81df03ca155c4478803041a08145d883c72ac2189c5a289252219200e13f8dbb07aa08547f0808b125a2b04566856f23d51dee3bd820d040a4c1c9d68bb08b2f598c71844bf81c63624194804501e6075c0ef81e303ca155c20e847b0b2e12fc40185470f62558496183c7079e3a3a401c8030c4e3efa401c24529ca493a3c2cba905ba2a8a25fc4bf0ef70a746dd826d2c46113a25fc205097d165e02281e303ae038c194841d0242362407985968bcf09147d381a72245165e23d81df03c607942cb8dbb078e0de4ab083fd00da223c2f38627937e42a22f3c245249e3e9c49f91228b2f081461484bf045e023220ed46302ba36ec13784ab07aa0afc35782152afa24b2194c1e303be03cc1a280e309a20ca21a2cd331b710ca6022832901e6077c0f183450c4e1ba420e8db91dd5107631386e91a663baa1a2c3291cf20114374960d0e46541c0eb81e31a2e21a430b81df03ca107424b91a7212a45944af879f0fba10ea194c0e30b8a038c09094ad008a038c07981df03c607941a2820d040a518c23d8d890aae12fcb738e8f078e558419496fe897f30a40ce434583be078c1a2841da1322d148f6434581c6011407981d703be078c0f2829d1b12155c13f815d068a1074b7391af16e91076abe875d083a469c8b28943228a11561d09214868b05741e383d506f208541968345128645141fe96ff00da5b9c194444f878e40aa1a2d21509561abc1019321234e0e848b2426f89c22afc42f8596808b09bc0f18d8b008a0d6c0718ebf01c604846c481e303be075c079826f008a0d6c1f28207068a07bc227822f24265c243168e79058213846d88ec72129113e14c826e868b36241a2404584de078c6c58044807f57a40cd9717007e0f12022c04501c63afc022826f01c603cc0ef81e307ca081c6c4827f068a381c6dd96e6868b0a640ce404584de038c07981e303de075c0f2844f08aa02fc6c48121008a139c318862909a247a49b1813b117101161e5820d03c607bc0eb81df03ca0de4022862d2f26004446484091d6d011605f80cb04fe011425f8e2509c2557c2418b17068a17564298b3889c3217c3bd8abe897f5b9c25f8b392eaa2d02022d5071cf20a64022822f02920b04270807f2d25138620e900f1b61115613781e31b16115225fd6e7242a2d1c5a08475151d126e1698a9288ab113c0eb91e4889f09bc07180f303060604268844186f20a64629441dadfe45948d38397100608f48ae441b81360f12137c26f01c603cc0eb81e303ca09fc6c483e526ee083406580bf053a) (ReplayFast.packedGroup 6 0xa72742d2df04d25e92741c37907920da485789bd12593996b8c8e59911e0e94b864e4f864e57b46b58b452a2624347e74e319302165a6e3cdc71e15389e7c28f7d073a3c42305d49f0c1538667d591a69c2f01f424a4e078c8632b26fdc4712cf136ce2c583e09a272bd4578842f15d90076347801c8abb15741734ce5a36a08f48a448eb91d606ba622cf2b1f4608f47a84b23890e122c2468ce4963f078c0984b1b8dd64c024e0c9c1208d2c5e31793c0962334cc56540838106303a2cfcce90b3e2a922cbc597162e2c6c2358b10816702cc092964a93bb0674b8b93511cb1265eb03899692f3529c58f84731a25251617b877b0a0a38ea475ca43085e28fa3afc4731b5a10bc3af8b0e8b5f11c423b8aca8b3f11cc5d145619c4e007a098c5610262083c022840b0ac2083c6c5801c8ac316c42b08131081601122b0c1310b62088a1fbc563132900662a3801926c50f768948f9e8483227431d852112f104c60988241041e362c6018eda848304c427781df002609042d782090ad215842cf85ab07a60f74ac48f3d295a277462288eb02f2215c2828db31679090609881d700260fdc76d86750cfe200c12088bd12424792120c67f042a0be412043f7826217cc09897a70a8a13bcb569363024207940eb8b2284831dac0ff91e4826316c409841699c0e05a4120823f219d04c6009801d128a1bac09885630ad610e2098c01d128a1bac18b8131269a048431c852726c60fda4a2c01d002625142b1856b0dbe10e24a2c121003a07940eb80130c7227ac52b892b128a2c8e10a8013065a24b44358b231f6e4ecc89b4b238c1250e43918193164608c2167cb37168e0b3c59c4def95e211945774d9ba39e3fd41d091ac9af708d48ca4d6f847e40224d1c5630d0a268a2cbc4730b2d359603e8e8293431aac4d048d18dd223426a7c2f31ac9073605181cc999f0b846cd4b6388c6212a586c171003d2396009821111c92596327896490db122c43649b1829a4f5a161c2c30589262e237898a8e670534399492785b2249a458c1ef1161268635b8d7a8eaf1b7c667473783de1d5a2b8c5710ae61cda4a3c243232924765cd84691741232e117906c917f1b944d043f7802620d41fb487b8dc65aca279c6e308fa21ea20bc9471c32247215fc8bf23ad05a684b82432431020e0aa8a38803b007404184f3082d020e04182bf180500760ef81d7010608142798045136204845868b63003a557c117848302d2232a5b1c23120da4502586c9b10b8a01140ef8083040a0bcc279801302b64c04357885101d201841f0836f1c2e106a4d8c0451806020a20bc4f1082d22fe8d883a11ff121466b783788937126c5b182d115490fde1f083a786da0f12041c1df0105062e239929e81c706fc81b94d6810708541fb84f31a9e158c1fb840101c613cc45f84f1080e273c1d381e503ae0be419585570026037c71890f1161a0cb4242818b0d72064c42886c9275e26c46fd837526b203dc041814b06f637ba4d8c9b1135242246fbc24523bd26c60d789a9136237fa071c4f3117e0fdc2788407074e07940eb840100263a141eb89cf1c9e24b4836939501c64e3c0cb81af1352007c6ff93af136334cc8eb43a789e2101c4e78401065622fc2ab80130a0a0cb40eb81e504064e3c0ca8193003e397c9ac80830eda48a41c191b326d61b2428280df26b203dc041814b06f60e9c6fb8def174235e465b43a7835e26a46ff8d33074d0fde10a8e6509e622fc00989b10b8a0fdc9c98a93275a007a1fbc1210462497c241840d07ee5c7c1f049b185ee158c2b58e31136243c458681ff0bb221bc2064e8f837e08c2732c21509e607947328e858a0a22fc09085c5045e41b40d78ff9135209bc7f08e2524be2c5c0458853158139961ad84f3117e14140eb80130ad6393c8368e65100e24b49c78ea09ccb12147504e4f8456376c722d359020a018400f4e318ac615ac85188bc9c230554b0f4e07a42e467a6fdcdff15163faa6fbcc850c3626a411f90d29bdf0e9c58ac47308ca2c526edc22f04564dac0904db788fe21bc2c395609763022c556405180a209ba279c4f3057e4d32279d7b70b8a04846c48013044613cc0ae80f701be037452584f1003e1c1c1178a92949705741e389fe89e701842798013003e2a4c1188ed1020a292a549d06d1ad209bc4d481ae94971bf4196821493ff428407b48fb85260a2c52542bf84460c2c15f459788ee23ea15fc0450446101ca3184f106260c5407582bf082f1db4b568a92857f101ca3182f30026158c1eb84171aca1a54549838f13fe005470b4223808a088cbb442518b2e06ba111c8bf008a088c203977484470a740228db7117e075c0ef81e303ca085412884f10ada5ab43b6855704fe101c2009795125a0d9c1e3957d057e09bc5d882230e5e36e68b2839b190f4574903823d2125088e643976d22c2482490c822323ed2b965fd8ae515ed36debdb88bf917e0f92043c087186522fe02288bf0eda0d9c6d0c3e1031e08526a7c4f12d5a1db469fc01307c2026c4c848bf842a0be42b181d703c6004c02284f106e6479445f840707ae55f414e81950802038a699c46508e62b22683c14d011603fc9eb4c8798863054a178c2a87670ecc1734bfd885e2ff24c8c99107c9320e54f8aa3085e2a6a01fcc53031e00fa63dc9f908e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x540c0ac84950416031c28380f304220cf44bf89cf08ca48a474a957d22ee33ecb73888f0bce0e6c85e433d8a0e3c02105c15904220a54105831512f1014607c840700ae0cbc200840b03de206c1ea850701d60564108837307960d9c1eb9543092a014420e884d0b821194aa9955680a35644108872f03ae273c947820d242a0cf4028972a867b07bc9ca8e95157e0cf46ff472f8a0e09fc004820d040e170490a8e2510a6302488a837d18190f5eac880c703de206c283815904221cbcaa184951302273c23283d7052a082c18a9131117d0f5e10881d707ad11966c4876d1c610f5e4e7872f212a07bc1eb9229272a3a54488829d14ee36e42328dfe9303141c397897f8012165c2e0d4e1018e07bc10381eb06d23704261898088cb11942178b1481f3015c2008407081625fc2e081e107960c2c8ce81e3040e0f5428380f302b202fc1b99543092a03e420e8fdf05ce4e34326959708b206bc488837b03062e1c5fe9295074a410a588cb3d1dc503e68ce82c904fe4a3c7639719030603e417394e1162120e66088853187503e607c82c904224e34acb81af2d122c44326845906f62e1c42988391a252e1e5da95ef18492c466c18eea92ff015c0f083cb061610048ce81e3040e0b2420383d50a0e03cc075827f02b208440b89503010e206c11595591e7212541b983670532027c364810712fe396467d497fa51e5c644cb8c8311bf2db42488b5c8b83101c0f1840b00ae078428383731aca17041d290d10efb4a7411e918e8e17320c1d2847316da2e1ca178b9e8b83202c7df4499a50a42fc11e917e883b34cc588408785ea05c4157881b0965015e2838401080e03cc13f840b02b20844bb480bf018e10740f78009010e518cbba83cf06624674299829d097212ec4a18351040e07ac6e0849906d201f4a708d05003e00b402b8fd71dd63c5446f8bfa80af02bc397823b1da235a4011836100ae36ec3858c87241625fc8b14087883a031c05f97690a0e100420380f308160564108820d040e07ac8ce84991e223cac004827f010e17040a382991e962d045da8c3f185e30ec61a8bf10aee1b34321877c9e97214c4a945c1a30a3e5c94892932082483486185c10042553a24cd503093230cc24a4f118a0e1074bb480c703d6081c20084071e223cae7ef952f08b611642a88dc09e231074283840b080e1cbcbb480090b2d3c06865929b048a4852619c07d20611c3e2ef85328933538411884bd0661107606380bf2ed2141c200840701e6102c0ac8211061646741038499092e51b4bba83cf09560cc41738533053a1ab425c84bb097a53844a1808d260e0d44aa595e1005a341438781af1dd61074218976d18653bae77590488e1f02bc6b28d691da24afc1b080570e1e1f7421a8411251a0e9481d4ed1ac123e9a6b4d0b524da08f48bd4d199e9a08f47c64d05a51e4a541cc927697bb4314497d297047a461a24cd769040e0c2c8ce82c9018e03cc1088d19053214cc6b4814716ee14cc283827f13da341424c8d652afa5c6224cc49917ba11cc689892f155d2f76219842d17ba24bc6544d69a0864a541d2928e9a33056405f820706164674164850701e609fc108829d1a320b9c17a94e1092a594c47b8ed11ad2021c763813d2e313bae94c839d24f93b4627596450bbd35a62cb8d65a1964a6c11e918a9a330c2c14e97691a31254e4a98c069a1f2a7c5968b6d1a1e2e7a68cd38d2b2e33fe2758330985b0e941cd927897b72ed46078c3b1a1e2b2a5a6c00912ea09ba4bcc8d31a324532476c8ed2e0e4e5c5b48c3116e123b65d08a9f169a2db246fc14f05b6310c4978bba8723326c627839117951d7e6d888df190623b44bc875f08ee2e8a476c99716da2e7c5c38737285d237e9088737185a4e5c2ad8b6e91a735940a4408980c6224446988df011223b24f6cbdb19fd253686581a52239219609b82e7058e05bc0e2830490ab35a4137408790ca2154043894d13da10b4bae4bdb97b63adc2188cb71632343c5f14eb795fa2f446878c8e97b732945848bdb1a1f15dcab44cff99ae33fc2188d0e9d070c2ca144defad0e2bd2588cb1108da30d2232c47308ca2c1a492c49708e637ba39bcb9f0ab62e8a2bdca190ab62872263c46f08ea2e5a036c4c70dc216dc03685a51d0501b6079820f163e131c00983c906f2169403642b3924a53947e2406d8dc2239c4df806d03b613ec1598691271a3b64ad58910856703c437083fd0cfa26d48ce85eb06b20054018838b02160acc2bd406d975a002439b86b507fa01b44884e83aa06216488382690c79131e2638e832a063adc17385b90b4a26948834eb78616131a741c4c7163e0c2c0f080f105ce3f7c17382f507a60f242dc85a5076610343b78e6b137a212a1d9c3fd0aba0da41d949bda58e360c38444c7963e0f4c1e480eb01e2131ca81893b2a0616e42d28859220e3a1413484831dca212a316c5a5220d131e10784c7081a03cc2db83790c5a5cb421085c3122118b607580f1041e16dc4df893b098e10342dc85a50ede03cc1bc83c9163e4f2cbd2884b1d065c7431644c787fa131a316c4b3006243b2263c3d309065e9407580f101e6083c13783c9233a16dc4df8379137a24ec75b84c70c5a45a2763cb3928aa2d0275bc9bf053a53541ac862d806211343164e9ba8aa44522bdc57b1e86) (ReplayFast.packedGroup 6 0x25d4483801f25fe14b401684d911c257b446d8b452122389a00dc017011a081c1088051008a0f2c0f5801b05ce2c5c17a808707663f7c735840d090a5904318876e80370844028804503d6005c0ac808d06da02fc10383cb06b60b8c0c38617053218bc36f862926de08ac00d84950d8a1aec0c0801102f234e44ae813b07fa24fc6e18dcb0e5636ba00dc6df11ce185c32e835b015e360c085801b10ce5d341fe95ed064e393c27182bd03320aca0c3c21100a201140f582e30cba0b2400b8159011a0db405f820707960d6c075829d090a0bf417b89432bc2061ca10850f12de005423f838d1095061e10882fd090a08cc13f80af013e0a5c7dd810709b213a47358463030e57b41938199057b08f44464199abda134c8388d111b8d061e6878997063102862418e6a813b219c4cd408d802e0f2c075805102b208441bc80bf275602341b48045040e074c0508187013a0a64470877b04de234c7ef409d84fe0a7404e894312ea3f7a0c3c4831095028602b8187053a24444a1872f056e4bec23f8734813b1d7c13796e6811b005c1e5805106f202fc0ac8211008a07ac04680a105ce0bd40438fdf013a1252050c2e30be61b7c53c89bf11ce45a486a8494811b0844028804503d6005c1e580bf02b20a744a1808d05ce021c7ef809d9b062532046c29d0422014402281eb0592081c00b83cb06f24eac1ad80eb04fe0b8c04694d5013a0d64346802d1cca17c410894a9190606644cb80a12d122e820ccc211015e44ac38592c91d4e3eca050c99711bd023614e82f704d23ce4357808c813b4eac13e94d50d5a0d6447390d480b3238419382452bd9005e0ac8207042203ac00b85331cf60a649b7805902de206c04e809f003e1db41ed409d82de369cb858015039e0bd487f82bd0bbd016600b82110a660a640dc822f0c5e014402281eb00b20b9c7ef855d1cd50166075821100a2011400b85330c5218c43178299037208bc0f5819902b2081c9b786171cf609fc4738e6b08c6028404e959b092a060400881791a7204ec1b1805881430844299861700a202bc1ed80a1078a5e7426c89191a0257b41938d6b121a22fc269873d1b8d24668598d6b064e24347a7873d09a522fe838890d2159066610885330c2e39ec0ac820700a25ebc286970b017e0ee44b48e3305c643640c0801102f234e409d8363127e57b209dcd2d1ab22434690401782b2081c0758211017e005c0b781d302760a640cc83db0eda007c04f81832e2e06044698e768edb071404089b8833308440288045002e074c09d81870532056405f820701d609fca0c9509117e1dec71288d32bda0c644258b631e96102446d418780ae29e209dc01703a605bc0ac8051017e081c108804501d60a744a1807d003e04ec04f957d0332061c73983191bce23820c3c16f04220f6c73b86af0d6e160c291869282770a740ac820704220144022941902761bcc02a83b9117e379c18c413b82b20a744a1821107b654241df80571222218c39782b725f61aac4d740578d5a1ad464b9428802f014405f8211008a03ac0ac81eb00ae005c24a86c10d661b1409d401780ae0a640288017017e1db4108804503d6081c075965307b624641738fdf020a007c04f819d030e00fa48cc2e30be61b7cb0684fb11ce279c1e28385021517be831811f073a267202bc0bf02b20a744a180170422014402281eb0592056410380eb04fe17bc17380871fbe157402b8597251e276c4f645ef84220f6c3b6804503d617bcaf0957d0996027c68588d68bdf0a7417b8211008a07ac48c85ef0bee19e43418845138e258a48cc211008a07ac1718139053a0bdc10384fb12c609b45ba8845078a26d448c4963853a027c13e8297003e0e144b140178422014402281eb01d6056405f8017092a250c36086b30d8a0a7409dca7912d1005e0ac821100a201140f5813b002e0a64b2983db0772253417185f30dbe39e447385eb21b125360f5855d1095005ea0c821100a201140f58207053a25341dc83bf011a18444b1801706ad023614e808d1222218c17383b125f61a1c20649639e86310427d494da832258c1a884c52bc12466b8e840c91db506410190612cf9238660c920491bb237480d904d073e412246ec8dd249a0e8494c48dd874a0e8c92448d7abf21d4e88f85e9873a1d4a258c5e90961231e805921b074647b242fc85f167522feb848c19109b426c8f78f79127e440a3b6c06302be238446b88dd085a412a3a9d13324651cbe61989428b8314144764141929a475a028c0c90b820cbc383805102b203dc2e0840108160dcc31c840707aa037c0708141026e081c10689d70a0a5bd4588872f119605a49798cfa8e5f182c67d91d68c17538448c45c180a2102c0ac80cd080e0cc402f9371262612e425e84c109d6083406f8449045e007c31c96f50a0a1c0c5bb946d09562a4c355886481f305c403188d7118e057c07c8bdc809309940244465853639e4ba682e687af2b442398c3e80af107402b433d951e11dc2398b4728da2d02105cd191e4d03e676883611ad1015e0a3928e80a303e40f7881b02b20144a818495080e015c1ea832f0a0e100407980eb0816031c1b983cb06ce082c19e83d7083a1d4c426963b0b810f5e30581ef042248545a6928f139e0f5c14c8e95236d0f5eabe971916790cf607581ef1036)) (q (ReplayFast.packedGroup 6 0x3afc44e886e8723308c2ad8c1e869f1abc35b8692869b1a8430f427584ea39fca1c434589f6279a194c64f0dc61a4a18ec31d29aa0d6207cc32901f20b5c1a64051a1662c4c028433d9b9e389a160c91d15450ace9c8862282bf0eec0af4277878a057e03f815f04ed08ce34489a28417193c4cd407d80fa09dc2a8896683931324260852e838b27cc99541a9acd259120ccc07f0719061e1ee91d682bf115c1c7415983fe271a099c2952726509c35685d31a7a0c5a07ccc6b15d1039e359947e802f031c00b40a9941a08e41228f56811316bc1eb406385020a3c632405f93122fca028cf4f2166244c105823d06ba3e7200cc39f13dd005e03181ef1036032400b805f00c607bc028815904224d64989813301ee250c00f8089040e08340ef81d713ae21ac2a38ddb01520f2c1ea95610032102420193af2f4d00660f7906d01ce18e44f584e70a420062073c35b0a0a2c444288d37090a24d42e28b4517ea36dc7d783a1210d02a62a3952101ce102420197a71dbe51b437d80a881cf07bc83680e70a0a14cc7828ea081cf18e42738ebf113a537a044c06303de005c02f801f02b24d644a18051041a02241e583d5017e07ac0408c4103d6071411581c9010207bc07380f90c72295c290892b0a4e266c3018df125e609bc2cb918c81f3141495540bfa76e02fc3834089802e4d640ac894300c607bc02f801f262601440448409279207ac040884a811308340f78211011203e49db87070c7212e425e850506ae08bc782848f1fb6468207cc20d03d6071404080868113015ca6f808881cf07ac0e294b8817f12e44ff40638192005c02881590422018cbdb805f01ee037c1ea820d03a6078c17380892eea03e420488e30372295c706801e811314cc282967e80c7078c106808901ce076c00b8159040e0b240288211015e02fc02f813301ee066c0e980f902be0db41e585270a42061c23184090332295c4558f2f00c65b64435837b04660acca2a81a9058208ac1718e9b05062efc6258c550f8a2b4a160c9bb10ca437c23f879c83534cb40d581a92bcd0ace5ed828d0721061e164818700c621ac3f493090a025d3420692d710c9061e6878199067a26342398a9505022a420afc0170112039c05f815901ee03e40e9820700be066c099861703b64c4c1648051042202bc1ed81b91cf6057c846822f003e21ac1c1818708c6102424186870c6e227426c819911563cbc11982b305825154624895285833adc66b42b3a16641546b588bf034a0e8c78442339c3634dc1d18f0d1f5e34447e341999a1e515454a8b2511fa2dba0c3ce6b0be6165c0c38f3b1319061e68788bb28aa04ee54a814316d503e631c93610be61d2c43240e7802e056495740bf83b6005c0ac8207059201441088505017e0f2c02f80f703a6039c119848505fa21ac11783891fbe0b9c23f898c81cf04cc282931313fe0de493084c50a2a08bc4c689b5076502fe0ac801726260844299801700be066cb7a8b770b8102a629985052dea3c14680409f86324aac1938eef2bd902360d2910c811303249ac80178192083400b405585a2532a00dc44d1b05005e00b816b00360f3c0ac946d103656c424a8707097607440ed81df276e03ac0288055126646741c483fd1095015627b84bd09760154acd808880ab39acaaf826f118d006e00b816b10360564ad88495040e1c1c27b84bd097607440ed81df276e084400d919d07fa0fc40048055053239e411782c104de165c90a4055853a1bcc37c949f0c2655f4b8588628037005c0b5881b02b256c424a87070976077c9db801b2b360152044c7530961015602888d6803713dc25e80511cd61034229884a802f03ac02881590422005ca3683cf008a081c00d805511c6206c1ea8ccd1cf65ebc14c977526de11ec04f8389003e58cc173808784de238200dc21100a201140758159233a006c1fe97750539015600b805107aa081c1088045079e03ac04381ef03d6015414c97750dd2102475789bf09f639e444e8d290ed207246cc4055802e0f3c1088051008a021c0f5836907aa0564103946d053a212c18c88e1094a36ec02a85ee810f005c1ea80bf02b2081c1e7946d01d60b9c17a849511ee041404382992eea1ba469484090ed2027c07c801e810f01440ac801728da0b9c0438fdf040e0844022829d02b251b417380510be20f3c05780bf07aa250c44381051b06212c20480f9003e00b4af68319064e17bcafe9091047a202c023918e802f014407581590422005c1f98045040e467420183fd0112006c14e822f113e181c318808d03d639cc425408d82b2081c0468211017e0db44b48e7b2e15023617186910d7601440ac80bf0e125c74425401b85ee006a044c051002e46741f8840307ce05641038211008a03ac1f9827f137e13ec00d829d2eae227c30386df01121c5404681eb00fa042c00f81c7069e07c2046c21104fe014400b919d07ce0fc40ac80eb008a081c20189bf00360a74bab86df0112227c1f995e91cf20ff40e984651c1a007c054834907b5006e37c80e70c2605c44ba8714802f005c1ad80eb00a20564108808d008a081c1b680bf003605bc0e9813b053218bc29386310a424dbc880809f068a385c00f413b8036074c00b83cb02b202341b4816f00a202fc1038211008a0d6c07580af053a0bf44a18dc1020a) (q (ReplayFast.packedGroup 6 0xe641ca924914ee0e7482484df018e019c0ec926708022a4c94441d9855a4474025840b253605cc1b3851908024a2455f85bf1621019e011804b08164a6c26f817306b60d841989267097212f42008abf251241bc2df873b0e821d443e5880d20d248540ec808f2a2e450c03383570e1a103c3a4829f1ac608b48c54b11804641bca99873b001600b43e58ef506ad2afe80c9718952717a41cc83952492102c94d85bf14ee008c1ce904900660d84208837d0e764acc0f0921494ef29dc2f4839921960e641ce81dd20910df637b87cb06720df41f44a778bd20e741ca84072152077480d494b818e545a2f4c94b20660e9493e8557080e17a24a5c94b14ee48ca548c0e1105254e253cc5a507c929de00b894903ba023c7c99277217a01cc0388ebd10ba12cc0d591c492973af4205840708024a0c93e926f0cc2077485e80171292023c7c9807300e2252c25991c4922b07bc48a491d8a9a2472431c0ab10c504ce0ad81329293039c4a444ff81ce13fa4e3c6e3138d23f635e88fc80cb03240324a6b85c2357a4d0c0a52ea125c608289708acf1aec4d044538ace114a0e6c585039928360ab80171c2127fe9748ff093e72eac9b749ef85ea345a4f6c1ef1fcd279e2778f4493b70f5458f49cf88f65cfa4e3c64d2d4526fe09290469373057423d84aa876b026407f837d022a1c943df87e3076a1a8c40b49af81fa26c24d1cf1d167526766a69714932f237c5b98b4705ae2a92213c427084a14541aa49898bea149c31c4987930e1b5436b8c8e930f336436e8c92811b02348544981aa1a5efa4bfc6ab0fd525e69b093ed0aa925160d5953289f313e472548ed846a0342461c8c308ee11c457e48c39d82336a295c4e72b4214ac8858d888d275064830973b11d915269a683e4859f161446141798dce18da0a2c0170429039e06395450b6e1acc35d81e501ce078434982f303ba0bd417b86c10c6626fc282885729720b3c71d40e783ba039c0a28181010a102c2a48e8b24260ab46a840e7802e03cc0734145802e0be417981450c5e05e410a840b031105e60a2862f01cd05160a2817901cf0784073414582f2102c0a2417985ee1d2c0c081830d820bcc48841458302060c362814505e6062444640e783ca0bcc17c82150d8205e4a9697530812039c4a24179802e551436080ef03de4f2400f8061007a527420481790d661b0425585b710ae55745bb46678cce46948cf86612345259e0d78bf705123052424c4ef0abe21224b1c0172c51255e322855b27a9253600b80130d62222249ac74b12ad24760fd850892333da411e8f46922f07bc48b45418d721502138c16d04e23ee4118427182da09c44c3801e922b25649b544d38d6a1ab449084d291fb1ab41349106917328745048a191436284c45c8a1491ef4d849f68d928edf0cc4206474794e629ac2178a6e8397072c49646a5831214ca0bec4e30046090c0d5817c8b1b078c836437181920dc454441918b563ca2068c0d121d623dc83e8191034a069c8ac80f31ead06460c891930b1a031c0238fe88b1b1a947f4858d22ea06441d191928d4b16348ba819123261d341ca91808b4f0eb41ef458da58a46420c8c1912ed20dcc8c84191a2ea16c40c8804522b1064606890eb11ee41f48c881911eae00ac2c687430e2246241b18166832316c42c6873b0e8e03448758377019203cca5d8f2922fa06440f6876f042916368c888f720fa4b1413091748a8700ecaa440d1a322143c0688209040e13448c988fd258a45d2268cb1f2dc10346068919080cb0dd403240d181a23fa40f291930a1e06749c185b720ca23f48ba40d1a842010c287819d02da38dc02391930b5624d427386a501a218242ef85a70a8613442c68e6d008a078c1fc91b290370dcc40d49078a1a4b4247ec047072a3fa4744918091ef4edc8c848e39f4e493c1b1929691bf237c16e82db1671237e54782d91529236eafd95e91879231e1dc83789187192ca2448bf802e2c7a446c1d51229191e35686468e2b07bc38a413182620722443c1d1235121be34086770ed6419a435d083072a422a431c8ed031d206e275893690172c7c1ef47e98a3a39e23e2d10520ae08f4870479da112186c86946418c8231f22a0c541045d167625e8d8e8abf1b8427486750abe16744c990668f030324544477ba5ae5384115406d842201b23b7c15b16351db608f833d06c20d8c910839d20211da625586ed07bd1d7e99e86708ea71024a31473d86fa500239ac55b29891cbe39786d92b1d1cbe5cf86d317411cae4d690748e2b22944cd470d8a7a06f2385c9eb2c711be627184e52369174e2e992a08d430e8c1ca90208c471abc6ae45d38ba6587492244c78c462a7c5d18b8f07e2131a311c62308ea11a45ca83f11739188e54d8aa507e219ba30ad2bb016917be0ae88888ba70e841cf90448ba314341b68eba8b6718c42d985328b8b11ec1f888c309561ad438645c1818e0f922d7c569008902b601b80ac89ef0d8c27b455189622c0a27bc35d1f11134e136819c899316c40224115829a022c08a442188423cb2260c3a11f8112c623b846b15f5119635395d888af0e6491741b7836e0cc2229c4f1008910861b090b487e7181cacb43dd8d721e0424943db9e16011c7aa43d7a2323d0a1d9c4210a2a174430a41c98a6639ec0e484e72dc6) (ReplayFast.packedGroup 6 0x3c0a0bdcd051d9207246ad84571e0630f474c89451d5a312c3d787450b6205ec02281ab1ca125164a284571e065a4c1dc80152ab63bfa682c94508ae3c0c1cb97691d31072622b8f03128a3bfc06485a9162e33340e49774928b3bfc6808de506b6115c781837706e60db42d48d5b1d323ab402284e50066251472847a78f4e01ba680c4572efd321e01e836f0f6531ae1bb87b288af30f474c84570746368a625c48d091600cc1af833888af30f474c80c7072a115a624c99512d130f69628efe88af1d3476443cb87962c7a00cc01908ae4912499c15d01c224ca58bc37707c91ffe58b86830ffd30ceabe81ff0b69306684083a3211514ae2d5852a97fb2254b23959c97f7054cae84bf5a69a085202dd11300b513de82584f7244e0d847c1497392e60232457c0e1115e4c4a5f9c14d131500464fd8011147105e60dc860302f12f762ee938c97b725dc00f4bbf892619344e448498d9a50b22f4c68b03de212228dd4290a3617a24e9c9d3220d0aa607e82a896373ff458d8fae975709942eb45498b620f7c0f181d70a9246aa5c7cb751ff1023604691b0970f43440d291208a93083c2a44b759f7e06947e9497392e62dd47df83a321a125ce4b991dc96eb0694548cfd307464482001c003152109ae001826a962b000c58a45e9800617a24c7c003131d2536001894c84e3000c138484980062122295c0030a5503d600180f492ef000c4bb48f5800623d2437c00310dd04c600181308abf000c2af48f7800623da395c0030e551506001854094a7000c7da41c9800607220acc00302b126f600189bc934b000c4d2470f80061c3a2b0c0030ac10fde00183f6882f000c20b49dd80062772527c003237d25be001896e93b3000c71149d7800641620c6c003031926b600189ac9393000c77249c38006364a4dac0031b5126ce00189c2932b000c4da4993800627620d1c0030345257e00189b292bb000c4e4491f8006275a469c00313252206001899490d3000c48f41e78006079a018c003006117ae00185ea90b3000c4404829800621a23b5c00310b11d9e00188288e13000c3b546fd80061d9a363c0030e111b0e00186fc8d7f000c36346b980061afa358c0030d7119ce00186b08073000c01c45df800619ca2dac0030bbd147e001851e8a03000c28044b3800612ca24ac0030929124e00184928293000c0a44509963e07aa1eec2191fb90f4600188f5039d0ae614c82b78c121ba41e8977483f7000c07a808e81cb0adc47e80e50c6207ec15c83130196085215cc00303a60adc15c88fd01ca247431881fb07860f7407588d28573000c31885df10b2193c15c43dd84ce0994aff86c28573000c47e910710b23a141ee42b7800623f4078895d04ce16d40fd895f090a0bf411882b9056e124c0a483c30a11257e00185a312be1afa2dac0170b6a0c542428e8f042925764ae83150539039600185a301c907ee00181bf03f621624aec22f220e168c24247ff8006293c33c8b1688cb11943ff49518bba333a49dc6ed1371232663085f30c9a19247354857877242c23cec0030d5a1ad435e82c510b11d962ce87068e532544394836106ba3daa394d1e306c63db2362c5b710351b0630b890c8d770d7cb4246b3800616a40e4416588de05943c9466b869a19aa25ac13721d1123e171832885f311b439442f78b4a5c2a150c79d2189071e001893a81af000c150826f0592071c35786bd1fa2035a17ac37723cd0bce74b822e835306a410383de85430b2413781c70d6e0b140829538838f06fc0e3850884a707ac0638214844340040f5418183de123a073c5811b65000e07382530442060417c80030d760bd436286b305ee1b04179840b2a3e06bca5c81e312b9094e0c08b748443141c00141818302102c001418185f2550a073c407000500461688a5280070be45c3801105f2000c04281e32b85000e07381d705f2000c2648e468007232417c827f10ae3a2c0088e671bba00ac837873b0eca540c11f8e1f04fe060471a800304a60a8425a822096eb0be46f648c983be039e17c801116ea3bdc07381dd2a75039e0088ef70746039c4644b7585f22dd45c3c0e71b292dd617c801105ee0bcc1d195431daa141472642f985e60be45b1c5b702892d362879052963708f41178fdc962b1b1c31d4b138dca0c4c0fb913080db522c03683e0962351ac10a4abf829e5462549d58b08221f343ed843494ef03244c2c35b1512269a1b5c03d06d61eca398c2f10e624bda135c26b13ad21de2f9809c8ee7203c386d31b0ee64a9a0fac57703e90936127824d04fe52121a6c69d06991a5e9c695968bd307c429888770d2d14660248067074a22dc2039266809301242838fbe845b137ca91417180f6026c1c640499b2a019c45b840b209e08b411e8243048a3f947fc900b02e2159c20384010a32132c25e8e4b0bd24bcc3bd8985026e04e402445e9a58e0e3c03f84b28a33159caf0845d258e12ca116c8b7204e410c116840b209e137c2038401209240ec33085bf2dd2207441287cb0e8a0fb41abc00502fd08b620884012075019e2f48395073a019c116901a80cf17a41ca822d06ae493c204806686af17a41ca822d00ce29dc0ec83fd247616fc7c1802303c2553c8f6422d880e019e2f48399251e17a41cc839d209207640338f9e83b3030c4a440678bd2)))) (q (q (ReplayFast.packedGroup 6 0x122c2438409080653843a48cf719c60f1c6644111804e1d2c080817d06b61024201874910ae115a080c027081604040be817b1d0e3a34088839b1ce904467438111096e078c74944b79d0e04442db802709d20d6c29785b7004e13a449b8df50a661434737833f0f5e1d14013862f1c86076c6df81a52c5904462db802706b607bc08883a51d250446274854702224d8c31586690cea1afa21bc50f0b525b82215c361019234ea080c02702fa0404205842b1d1a13a4483442b82fa1fec080c0270202102c7374101804e0dc421b84e902021ebc3a284b71d2610ac2d48e750a8e4d8c3e186750d1619fc0f786bf1d625e4c91483bb11a50406246848b02020ce469d802d18d512de01384e906e212dc69d837701e6390c9e48dbf09be57240d285b70a5512de1b880270b6e4f246df84df2b9206ac0d38e431bea143c97f443786e23a32215c0270736102474343718816009a190c1011aa505f6013817d081635da0becd8d091a122c243817d1afa0d742158435095a5ea43ec417d9b1a122c243817d086a1f743cf8de91ac208b69e4802682fb36341b18d9706e2347a0bdc409004d03562e380d52a9904462a385e91be503162a28500804f009c08880c5258a365a088c0c7018a0764962817b0222354c19097830faa1d140be8e49044b023c07580f10ecd0406246848b0201044606292c51da61004062c22d018a04442668225096e0e7c3a68436896f03142668225045a044425b44cd82223a4c0628e87073239d40138d77045a1d3225bcef1072a1d3475c443787263b0a190c1dd1bbd08b60628027045a031c6bb422d818e089601381111b3a0e7c6c841e780ee01d433240c587fa05ec08880c51d26089473e85bf2f061f2c40e81e71cae41a40ee8dbe83cf0894062817b1cfa5e0c3e787b503a6384c0378e891ce903161128321045a352c01281111dce10dc1ad835f1d3e3b8428683951d661d341dc80c503cd10de0bd97872f1108b600b822c83cf006c0f3422d8642089421b822d0e9a351223cc3b90ba2006ca4584a7006108b6116817a886f05ec1168111072a355a215c48d0916121c1ae84350fb21f7437b879f08f10c860ec8225804e08946bb422d8916121c70083630f35089601382251ac2009c6c3802b004e04446ce817b2f0608b437f82430f3e35b46c68e0101e6347a112c027276e365a0b5c0c10e99009e26683a302d61004013416b804e1fb4266816b074a101c75c416b804e133445b816b064256441d28225258a3bb2112c48b090e11fc1124321916e0c84a5e86ad0b890c8608889c7099a1234245832119d6156c49d8ce68643122c1e683cf06422a0c2ad8a7e8643122c0458b0f0ab62c2a0b5c48d0912122c243816b19ee338c1e78a7b01162c1a0b5c8b72b21009e3f6817b099a136c3d384890916121c73a85b31cfa0c842df97830faa1f3437f875b25b210dca4583b91cde0cfc6fa80271b92274467b8e13085614f4ae284b703da54da013c7ed1cea10dc3d384cd0b66522c1dc83bd074a3a1c013844d070611fc245848702d608966818b090ab6022c53e416baef205ac1128148886f13341d28e8708f613342d987ed1cea0e9474384a7091a12242458481128a33f46718b070ab60f341e78436928b56441dc89bc8b6716cc266402782f636fc3d384cd004e39f42d9c3a507fa3a1a21bc08b150d009e01397830f9a08b43ed823d048a090c7148e571c86159c47e8e81086e185c74685b30a66168424944378916121c21b47ed873a133219fc48d09160cfa3d5c48d0916121c1b0803326220ce2266c111099a3a4c3d38111066213ac77c44cd8f4e04440bd80291dce0e5c77c8ec3099a3aac6f087ab1aae3b5c1b19786899b05ec245848706ba1e6c26647ab891a12246f0850d0772355c1a8836307e233023d3c1110f56251474980290f4e3aac1ad811102f6133477c879906ee1bdc3f6494582220dcc77c47ab86b625141b3837306ea12342458ea91aa600cc19c87ab0fba2c8a4a2c35b091a122c61e837706da0e8c7408d3b1cde00cc19c87ab0fba251261ec3a31d192c8e77089458916121c21a47fb86ce0db474647ed9896355a3d3c11106da0e8c77c47a599da0fc459146659c2601bc73a452b926e37d223cc0010671115e1d08edd06ba3a8a088c1df002e2c7c0f2817b03ae078cbb481111ace35dcbc88d730b6209143d383df1b1a1cec3d28b4500de0d746c083b91af904460bd8017163e0444bb481e308ae11e472b85b1008a398c71e8243168a0d8c1ae83971a6a39a472d8de11cb911e60bd801702222c7cbb484572f1e1cec3e584792f065e2223cd78f0e861f7c3d0873b0f962c7c24584872f0611e470084370c2e186c2958d5301e6392223cc3fd1cf9115e24584870b6201146e98db50c3610dc3ec87cb2f060ff46e64111963e07940bd87ed2ed2078c0eb81111b7e35dc01384568223078c3fd84790cca04441c98d808ff736441cb8eb88fdb078c58f81e502f65da42d883df008a0ee43f68dd902d23a1c7518b4506ba3b723f6c1e308f219940888d772f2235f41228b4506ba363223cc4790ccb395c1d08d7288f31224243866508f21fb43a287a71ac20e846df47a7848a5e3c6eb8d7688af384c73a8e570f4e1fea0e4c6e90a0505ee22b8f032ef605ec6808de482f705ec710845703ae) (q (ReplayFast.packedGroup 6 0x173c0f8903f0a02195c1d8454d8a1e13a40f785cf03e209fc35e81170a9a27cc9ac8a468d0b05cc6a6890b1eb119ee1ae958b274637a21fbc59526fa454200ec01707ee1a3c0f782330d8e1a1433d868900391b1e347867b0d124e2a1fbc5ab07ed1aee506870115e10fde342867b0d7e1a3c0f7868907ed169e13f8627207103562f980d4889311249d94065807601920c8c1911ec203248e885b709cb06447b0870309ca392c8d644e58b4e1c0c19584e523a607947fa8d9b072e4704240936289cb0cac2ab84e52c6d169e0c88f61162e47420c8d1d1258a06440f291d3018e46b40c884e5872a1d348e041918df622fc8e886fb0b561c0c49b90f300961b1c4559085258a46b427282610e761bdc0c891b906be1aec6aa80af0b4d1b1e36385570df74744962963686df0dbc1bc46c783be474a345cff706b6369c70d467f92323c8233ac50f089113467d7850f040e0824268908b0746206c840466b81c224e21e0c6df11cd01ce1e080728cd3294c118466580ce4a622a8c49305621daa258c4b108da1542258c4b119a918d6af497188c4f090c47643f7917a15ac38583f7090917ae35f85eb06f1185660288fb0c2906864eb81a08c43070c10a45e98bd20c6230aca1b14ca0a1c52845e980ce53022e8d79703d517360ff96ec8b97076c5fa402982ee3cf2013c625135a009a012c029004a00ac78345c9a6365d8a2e3c6a32d9516ce21794ce8b5b1b342d6882b0cd6187c42086a7260516b63668813107e50222d4c15b01c20a6c9a78dab13bd15960458bfa818b16ac58f80c48abf186cb93401d90f61a5400e83e4887f074c83043ef86da14ca1abc24509c616fcbcc843f103a20943e5874506ae0fba2a2c01700264c4c01e952d003d150e3b683188a5f1854225452b842208942db86392aba18149b085a503ca084400990d7116913fea96808e89b70f140c79072899b18d44cc84af8c1234a2256c6d717f512ae36a898086df0d9c1b78189091b0844112448b8b4a124a244d02706c23c62243c5650d21115e80296f4885700dc1e24415880e1052213cf4f0c4e267a1f5c86b21010f5630d9050815b0ef405643cb82ba250a1dfc5cb0b921ae21b8c1af159610bc56342cba24e0b2c54a82d116b10b2e16b82ca86a732946458ca886a30e6c1d28f94867f173c1718230866f4aeca6742a794860a9c5da4321877e0d4208bc1ed022e201a14fc6750cfe157c527400180021cc2116c001273d087600090c683d30004a3c412b800204aa0f3c001108d05ee000873882ef1a0c33c849282232c34310410190d2068206ac9991d49030e8ed9087047a454a039c42706a501be1328d28804f13a438481f080030004037836d0a1a009c274852f0b6e01be0378ee0800301bc0008e9e80df01bc080802700e6030c03b807501de03c40ee837103ce36fc69d8e431cea384c3dc802303561d6c3a2935b02ee0a7c11a83b11c51030ea9c810080e701bc00b8101011e0404013807100ee01cc4a186c70e96100c061840503ce39f40888e288187005c24684890916121c22d8b0719c629ec67b83cd0956518c67c86e31946308467e406f804e100c0f4835b06c6040406a806f1aa6030c10e406f8202031c0008101004e08746a0822d002a01dc03a8da71a8a34ac3a4806f0e961edc0bd8d2e845b023c080421d9292040206ac10100023a7406a8d4683d307a424584870f3637a20f4c48b090e08b46e681e91a4600941b184350912122c3ec87dd0f961e7c1f484af063507a6000822d1b8a040406ac03d018613fc002c013003d00060028001004e100c76940c5818a1a2c00581ef1069031610e8d890189002e2f486750a010016013800b0b9a040419080050b5607a40f78835018a130c2858d89099a19d424940c5906a13a4bb080c503e1001619080d51dce0014749835d0202122c24383371aae150c7059311067d0cde06a87ab1dcd0c8606a837706423b9c3d58d568643002c2468489090e2c7c1e583d50f49002e06a800100150356190810106ee150c0648001066e0e7c06a4337820200146fa833f0f521ed40f3808e864300141908e810f5634ea190c39f00020356013840908063b3a005c10103ca3b5a002c00529ce009a002c375004e00041ff8ecd0f56351a000c027081600140008e80800b00042458487000a1f3496c87db067e03546fa800b0869035600287cd25b2009c27a92c50662392c1ad8320801704041ad83610a8634ea002c00101aa00140808361004e102c21589491a750016013840b1c521d2c22b83b080031234244848b09b60d7400083eb07d200140054001891a122c3e686ff25b21e7c19b8339095a000226dc52b0f321bdc26d452b8912122c29583eb07d20014257831b06be04040ec8d4a8a571f3496c84db98960cfc0808d4b1bfa3b841bb85428017002c2578efd067112de00b83e482fb005c500417b8dfe0352088d2d501a904060888027081204040be839707423ae2088c17b096e05ec08880270806136c2d5810102fa0e8477644db804e151c26684ef02020cac244848b090e5e9c022868b0cea48a40f783bb13ce26cc26d97b719ed136e013868b0916121ca7086fb025a51b49808c2f18be31fc4798ca4899b13bc33f85ad0ad90446013874b0762044422b44b7820205f41d183a11de1115e013848d0912) (ReplayFast.packedGroup 6 0x156c54a8a8f11be171c4934213887a00642cf846308ee287440d814d168e518c5b989972eea24ec0878ba7051e5a44ab9878f171620ac1e388ff17010066bdb801907ba084c67d8017043e0b8c5ae80fd03c62d045b68a1701160f0408790b90dae599210fd7b700320f745b6821308c633ec00b8a170116193410f810f0dae0fd41ff8d9f173e2d0485c94ef024a59921ffcb1f0ad20f921facb6d05ae2d021eec21300325edc2318cfb0c9a1b941ee83f505924d2c459869507fe16ba1fac0192f6e118c1098cfb002e285c045864d05ca362c1fa43dd802e285c0458b410c9a53845ae83dd05a20fd6372820f05ca5a7c0f28a4f20150f7632682e5043d084e00c97b7153d006668d847308c6005c4fa815507ea043c00c855704262a8445f8a9707ba580c3fb88151039084e2b4801988c6346c23983f5021e193400c92cb1b3e0b245478213152e59ec30742138bba0fd408784f107e22a6c109860f85ca2a5200cc463092e346c239801707ea193430e8a9709e20fc4641860f07fe174c3a680188c3b11cc55084631a36005c4fa83f5021e19341ee861d0c1d20762ca8aa08c1f002434882c90dca4bbc54a44f1892e0fd432688bf09e20024348938d05921b94a298a9519064bba278c8912aae193422e812d026e121c13f88bf07ea043c00b89f502aa1774ae98a9b26ba3a0c8ce448781ee01845ed43f5802e19342f98c6107ea10342788b1f06610fd63268c61002e0fd458f80170026193436f85f30782216430284872dc218e414d822287bb207400b801308c6185c2198d7f142e58ac67d8ce9153e0fc4a4194530cd62e8c04594e10d5a1ad435e860f025a2d74414800316a222f4b4f90b916820a741ee481d88c65dd4bdb810f08622074236846b1549207640d8477153624cc54e481b973a24cc5ca43cba6b242741e5480ba83a498ca0b48078d9e26fca5b47fb83821d9c28447ed88ee57dc16d8c128fab25f46e447d3a2563c5c7c08fa08f9f049c5fd427b817a14ca031c06304f51b164b38c5705020a3c63446698cd208ba32bc6270fa5106e16886c483f7195c4c140bd86ee106a056c0bd0159030606081fa84d704dc13547cd8c0a2c52288c1ef10ed0f062f983c08643144419047b98b462472167c563059d09c6138822e817f141c05f4277827209da059c08b01651ede17d89fe876b11b41da47af8c4e33923d5cb8723b91586274886e89131224821415f935a057a13ac0df04e909064c4824082df05bc2b047a9a20e09cc2a847858f0a477a336c30b0b0f19b431385871f851e165aa90d28887413402488dc8583025c4d8410f88862ea4160820f15462e940d782dd0d9a043c5d08aa3002e286c0a682c10de226e45cd855b0f0a37422e2ceb52d950b060878ba12f6e0b02221c10f2f6e2e82160c7ab021e2e841e98b7105822e241088a1b0f0a043c5d086ed16fe082459894610e2e1efc22193c3172617145cd42c1821e0f345d0410f892e0b044178ba915461ea40878b708f531ea45988497058220bc1068a1b0b4e083c5d247a98582081410487aa8583125c3d48b710f720b8c3db925f05822a8c3d794548f6f1ea43db81448f53005c50d87b70f522e923e1d3e729a11ee65b087b7174a1ee45b8820d14361ea655185bd0f511ee655180fd059a1ee400b8a1a8f73125c3db872f208e2a8a3dbcaa30422286c1078b710dba1edc5b082cd112d1ede1078b710dba15a41088a1b1546193c1718d9f035e11fc16b8b9b0f6b03fc82347af85ae06ba3d5cba91546005c5d28b711842286a3d4c20516611e9e0c1843e8f4b50a41fd86468f371bb485b476d8eb6276c198475b917e1ce62d884b68e6301d4496470b8772522c00d8ee9094e1294018895e8e070b7c2d546ff8ab6212237dc1e12d5d17d649890428b4f4d249e64063a9464e4a02fc05f00c5116e0f585092735018e6288c11050a32ea02fc06300bd105e20b8dc903d5116622d8459026e52922c3c2371f59119e51c8c11181a30542338c0e8a3b0b2413781bf03d5106e2db80c908361ba40dc8e7b0a39106e06485870b6e39eca96801313720f7c1c785a70bea5914b99841a8b4f161c06489b90b6e39eca96838f07be004c07989eb0c6e026c59a45878b6e06e473d80c90a39160e3738e9087db16fc20883ec804b00946b58f2500423eca28ec0130a3a0f922c0d60d0b06161c45a457d8b0215f42bf8e2b2cb1030e2d380c28ddf0b7c1728dd48da316c440546c78da25e8446746c581fa528235ccef3278d154e1b4855313b1132619a81df0992350a19ac0f3258a0cd4330c40b0c710cd61ba85071cbe101c20580090d724b144d4840103de1ecc00a803d007625ec6a18b8917522e4c5bf833523fa47ec33091f68d730dd40f786b9019a4b1419884bb097a13d404d86c301e618e44d481af124604140848959071e10aa35cc6af019242dc53c468f8b6225ca2d5d34d0dde12da215c03d085510a607085450851153659d8b65169623cc5ad45018b3a4e3a09ac1731a9a06ac13f8d490d8a143c0f785ab09d204d411a8f490b9e0ec43a582730a9a07c432b86b90a0104d62db8f6b09d204d449b45ab835605cc6a6827f1a921b147b5850f1ef6090c34785ab026a5b82347c5b71ed604d429986171ef23dec0159513073e16fc7ba83fd1ee1140628784e903de))) (q (ReplayFast.packedGroup 6 0x16dc9e080e30c5e16dc00b801305fa1582071c62f0b6e4f0431785b709d258e43ff938f002e011413b934b042a038c31785b709d24e3c00b801305fa1ffc022827726960ec414b4277802e16dcbdb86ab07c203c42db80170c5e13a4296850d0a1658e417e801304ee026c24a42bd8dda4dfa15ac6d50c3e4e44250425392522352110c4df0e7d081e27488a6839f054c0a78a0282db02642ba930f2835031e00b80131111010e02180c705ca2d8a063c043007e0b9425e84bb02da031c495829d01e20ad2063c03f018e082414c8532818f010c01f82e509d6139c14e8c530c52227c0ff8995119100fe02182e5039e14940a280c7097a010c11881cf0a4a0d6c01f865d03c2081c27584ed09a22d148a491b504f60af2103c221097a031c0218231007e073c1fe84ed03c2161c2758f5d040e149427384d109ca0db41d191bd239a19ec8ab422189d6010c01f81e109ce26320e7c5b70a6621bc10383e50a66139c2408252807f010c17282c9018e139c25d850f03c216dc0e78ccd10de081c0ff822104a61b7c33e84a70e4600fc1ef4253a71a5372110c04305ca031c16481e10b6e073c666886f040e0f920e7c27b09da139c25e84bb02da24ac2828901046250e49c68463039e06bc7639689052638bc5fc8727181d073e2318587039e0884087808b1c5d08861489689051e42e45ac87271529073e00b910928aa283c1488a648087139c323834f018e13b425e84bb0086116c1109421002a16dc0e7825288b712f4063823109da139c3238b4d040e07dc0f594392a2e5d9a110c4ed09ce07dc0f582070449010e28782051a9e50849b7896f00860c4ca4840c78a1e193c27384bb05c61d5c2098533069e333c24784ed06da031c00b845a818f13b427384bb018e07541f0822109b521be25e850f0dbe4dbc9da82310c9e0b8c458400382ba000a435c2e327d121a6329936090b311cca5a485781c24d3a170ca6b05c201149b948498d3a1a8c2cc476d842a0c2c0f54637934a441a300cc1510a630fa229c26f066901162d8804508a61db2119cae91606515c57d40d5989e1804652400b8dbe0354b7096e30c0a002c31b40d58026078c11980d4807f00fcaf989d890770b8c41d4847837e4182392c2872ae5167e171937480f301e404083c48b13214c54f458583fa250c08044ab968228242558b208ad353fc9ac899287bb1bac1ee449f8dd610e2142c0990aea4f7213dc37704f507e63369164813b22bc2144091813a2e9c550809103f20b745a14091850a21245cf8585021e02442198b7d085e2e440708569013a2e9c550829516a62d0c09185e116be127ca2e8b98893f042429d86592abe50f41a08368850b16140878569013a2e9c16481f9052a2d4c5a1812305be2d7a0fcc56910922e7c2c2810f0122056c2178b91013a2e9c55086cf002e2864989804b138102462b4809d174e21245cf8aa108ea16140878e610fe21fcc98d882102b6127c5a182dd0bc24da414288f10d46190c5a98b5f1732037c084814905be0244aaf81b503f207cc597449f90922e7c04e8ba715421614087849f168515a6550809d174e15a45b74585954216145b7809d174e21245cf8b43291204c45af4585954202745d385699092516c5cf42238b0a27ac2c488b482630b7c6c5409d90922e7c0988b6f0dba005c50c809d05920b8c42c8aa082630b9404ec849002e02742b4891707c902764248b9f0ad217cc00b8aa108fe2e6407f822311ca0b94098809d07c904c6098823308a6158c6d242239542005c50c88e516de1b7482382c92dbe193c4cd8131044608ca2b4c857154221243978b430e4a211c2cf801714322e7c0aa8019011615a22cfc01705a2167c5af4847802e2a84424872f14322e7c23f8b990f2f022c07f964a8e4b2a844248b9f16de0b5c423872508c6581a392c857002e2dbc55082d710922e7c42387970f262c7c3fc878f10561cbc50c872505c6216644b8b5e8e4b2a840878849173e0024a1485dd2b1a2e44a2987251731215e5a1885704fe211c6018b6e90af2d0c4248017021e2e7c5be843314322a8404593bb16de08142558b2e90930064bdb884915410d361a693689093212442c8b9908f6215c5d34859802e28640458b6f04c62e9a42bcb43002e2864045884916de0b6cbba810f051e57dc97e879290932d0c00b8a19040a2cbc04b86f126fe5edcb5c8463174e2e6416e8d06908f09fc1478281021e2c745a94725829e11a46f1444781fe022ca748c810e4a1a743f184469083180c2ed483f99260b6c5804835802a064c44c48338a621b94975482f886612ae04b84aa800b01840648004904b03f4322822c903b10ccb3946ff8dfe4a7440dc5b704f51d36083866a8dff0ddc94e46958c72043a30ec4df2539116e287821503ee116a307cfbf03563c62024c0492099171e31c81ae8b5f11dc494459f963e29aa2b4c4a1287e411a278c2dd100d0ffe2ee8647290d0ad6104853306da527c83281ff090a064c13683ff0a1e1d740b68943056a0b9c4ca81071cd50ad60ff816d020a0ad42da829d0326007a1ffc50f04124bfa1fac1db26990f7644e863a843f053404586fe84270a4c43f83090d4e20ca00cc0170032087c552846b04262a7210fc01908ee11b45ce82138032167c2318213154a518c4fa8a9502a65dd449d810f1542) (q (ReplayFast.packedGroup 6 0x2bfa264c4c91922151e172864d08fe4d2c02288b28a8b132464882c90a8a337c23f864d26962bfc60f804505a24dcc63c812d03ae0b122a2caff05ba307a264c4c90c1e2bfa264ccd711062bfa22ac01714e10fee2b28afe85ab22fc2d54261a58a032e13080850196468402282d484c3402c065827b2341032e130827f0196486c1fd8d4908aa47b41ae8409073e485222ac40b06b90fee1fd850723d90fee06584552435032e130827f03be352445f81e52ed2032c8f642618a8a1ecc01d83fb03be132413090988a8b22fc1fd445583ba0e8c80543fba4360cd48f683a307f5032e80580cb08a913d64d485c684c30cd48f682610e861e846f4833514ed0fee0ec900a8197032c0ee900b080e47b40ef83a32435032e84c8407241e47b4065885d1eed032e0ec833523da402c16a83970b62480c45f80cb002e1b442a380e913b10d764d4869485ab402c90d83a323da0e94203921483672dec5b28d251c1e5152086cc9303663362064c5b70192392c27a8638819300e4373948b0a5616c4086884b07720324104820f2aba18e49b085d30c121864201874b27921f5434781eb00320b242768ec7187208d42fa835d22dd043601c948b2aba18e4aa383fb26c21b9c3e686390422004c08686551169043634f848280731e6c31583d3079a083c2d882110b6e13fc2a2815d057a04343d9944d00724f240ed801b0c4a41e416a89a7284e191c2f48250821b08441e9815d2a5a13fc2d88651289a04349c994270c1a2534af081ea821b0f4c31585b7042213fc2a282bd041e043416ac21120f20b5430a465184220f4c1e6836909fe18be2db85b111ad0d762d8835d074649aa315c5b70f3608441e984ff0b6259fa2a2c3d302ba0f342a294508c4b16dc31c410396da040c5b5461d941e515450b45658aca335c441860f85ae307a2b2c091002e29c4b3a8cdd0526183c09285648c1f005c538808b029e1fb4300d7b719bd17e60458bb88bb75ae40b085db28da337a2edccd315fe33741068a71183e1b2c16e85e101162fca160c477041a29c407f85db269a0b2410282c08bb703fc3218477041a29c40a6829b183e337416e93f485830b045e945d7865a2c422eacb0115f22bf421788d884ab025c12a45c182aa022c2398581816e049408a425584122f1a0d9c83f03662c02116c93b1919079e04b81e7045a1d8c12a883c87cb05340a98ae885ab2b6404585f4838f101cbba8017038e0f920f8c9fd14b229d44058a6c838f102c0cb80f10b81065e2039775002e004c2c085d504fe011414d850701e603ac20097770bae176c1b381c7081639e4b06974d10820f84197809b1a7e12cc03f801f119a258c0cb81f10caa165c8248d65107218042ad82d5251649a4208929087c3005c1f045db86e6175a2eac5d50baf101cbba84b68b03101cbba801707ca16042eac40b0b830dcc31c4581880e5dd400b8013053208bc3bd822b099617041f08373013616042598d3f020a0e3a2e0c299045e12f496b874b080e1dba2d1c6910bae0022271c4e30c3916862ea8b40824729345398a3b14aa048c53a456d834a3d022b0d70d03b6486a13ec149138a09f2296c3c115dd14a68f091b5072a4722105c2e30415057e0af81988a4b0d6c38584f68a17156c65f44f38ee65a62276d0cd1f7a0e8c853443d887a5c4c3378469154913ae06696f48843108486244e78ab6171226dc0e3008a1adc2d18e710f72176c08b876c83df0a649b786310a1e07bc0ff81f70b6a441c26d865103411396203800889bf137c0bf44db8eea27b449b445384ca0c4c18a8f1e817702ec66c4437a17643341ce8fbc87b30b9c13789a6879f0b9c22942279f8e089c87c41a98b420eec0d440cb8196129c1f243a1815e22fc35940af931a22fc057898d0b620afc27389370a9102be4c683d909ca136c10681df117e084405780c909d60f3c70482bf086e139c013893710c20e848438f6321ea1be468844eb931a22fca4583d92ac2151c0f182bf004e13cc6f944e5917e08442a383b91b0a48aca4586e30ad9136e80680c98192263436884db131a0f6445f83e528c6075c8d5803b077d136e2d8898c886f3d6c0ef88bf265a10dc8d844d18c1e3fe224ac1bf13c1123e00b83de877f005c0098bda874f03bc00b946d07c90a7e37e952d021500d601a9022811f16dc04785c107c20db44f8427b802e089211bd077046e4322111cc191f5d07d69e481ea825704ac3b081f4840f156c2388d1c838315dc04b93dc831b02ac1d34027a792070410380270816038c0c686a4840f009c40d41c1804e16dc35c801708125dd41f2418d8c4a537a013c1c1004e038c601818c8383009c1038223002e004c274829f08120efc13b938f0a5a0854286832d038209ec46643bf840e088c00b8013004e0a7c07184e90812188c1bb909d03d609dc9c7888c84ef224c6cf420784461a0c33c86bf004e081a111c027031b13a49e083bf0bf1009e00b801301c61484294862b06ee42741118027031a0e9c13b820308920f8222dc1912336451c8ca91970cf641fa13bc0170026038c1118521031a18ac013852906da0ddc10a8acf063e09da111c0e30a5218ac312836d06ee005c35b8223042a2b3c6c5831f03a609dc1dd872a84ef42749ac801700262412111c0e3002e004c11140e38b6e18bc27496390c5e) (ReplayFast.packedGroup 6 0x290a00fc013003d185600b8a068c27005c504460f802e282a306c01713e9180600b8a0e8bf7005c4fb45f5802e28822f4c017143d176e00b8a328baf005c51145d5802e28b22e3c0171425164e00b8a268adb005c52d4565802e29d22a2c017142114be00b8a2489d7005c54044d5802e298a257c017147912ae00b8a448947005c50b448d802e28a2237c0171461115e00b89f8888b005c50e443d802e27ea214c017145d0f7e00b8a5c87b3005c53043d7802e29921b7c01714cd0d4e00b8a408613005c50a42cd802e297a009c0170025098e5c28a991716098c5b342bb808a0f02154c43d173a19bc5cb42a7804e18ea151c9370087009c0214035adea009c01a8f690ada3cc201ad6f900690a3e0488b4714122a3c10f8b36839310a40e4422da986117a037cbab00dd085619a89a68177076c07980170b5608b49db93c903be02ec5448507007208546dd80ca842b18e400b89851e0a265c1288e251af20a444db8433182a198c94b40bba76e08b407985ab01de513400b93c903a2085431c8a890f66141c38385d7097a1af435786b7106a5b04137829f07b226a44dc80ba845b03bc00b93c903be0e9ca9686fd12ca2eb209ac0cb026a09ec116413585460dcc1b693b7026a3c8a116c2a306e60db49db8f23054e04d67ac8135051e08b2153cf0f05460dcc7b5804507463de2151c2a3258a3daa151c2a71e1e009c7bd832b199a16dc9db8f23002e0aa47ac8135051e0e5c15142a9804e3dec9db8f230056185c022890d03d603947a442a7804e3dec9db8f23005633342db861703ca3de41538f590372243426a8f48854f0cac00b8135051e0e54151c3df07723dba147cf6b0e520a8a13bc1d1235509560a68ac0845b009c7bd42118dce55749b08209095d05de8f0823d22ad055e37083c9177d00462db8157080e07641b7815709020844a8b80108233101c0c44011aa92055c23f8211041e077429581770412055c23180850022046411286bb045a09dc1488b6d04aa283a13bccb704aa2992112c28d051e043a08cc1af02320a4c5a0843309550046108820f03ba14ac0bb820902ae118c0428011035e046442986d7054d046635d8c0f1582095451c40118422083c2958a7902ee08240ab8463010a046435d822d044a297c5308a650866500caec80110bf618f2112c211010a05dc295820f02ae118c1048119045a1aec0ee825516da014c1128f6484ab0954087882f1649095602980b50e2e1c743f187f7093a1284219842d0d3a32c41a980ff088a115c1f3919c845b2bd454a8af113f610cc029852e8233214c08c8a9f156a280458c805310e50466429870105ae0c043c9872d25fa046407f8a8482ef0844a8b95490412055c231810d0a56066c1078c592e1e25ac0bb415783b216c40f0800908160844a8b815706de16c40f082112a2e123400494e72a9206220abc48d0b6207840048d9f0422004c13b88a329ce5524352414783c21f4a086c017021a055c0a3417789d606220abc3cd041e2964644820f07ca2ba40458bb90e2e1f8cbdb820f15d23254174822c828f083c0868c8f15d2051c38e87f702ee261c0ab4177821a52ac10d8c9482af324c251869b1916520c6464147821a2ba400b8c8f14b2022c12a97be821b051c13f8017053204341e6815713fa29a45398abf0f261e24bdb8a7505d224ec5364157821a5edc08682fb028e36ec13f815306021e4c00b83cd05321c7c2a286d708de055c2f081530dda4dfc49d84630d8e16bc57d41578b5e2b0a086c147053209fc0868afd19b2307455f878f0f1a20840ab8cdb0bc221e46689483199617f415d4157828e0a640868cd904fe2bf455f8793183a0b5c17d8987002e29bc009815719a2005c537846d1251055e370865d0b62239c23f864d0bee367c693856502ee074c1eb414785f6051c30b90790dae0c240868017284e50e42c98183042e054ca8c878b26361dfc0ab8afd0552330c9ef85c68553054c2bf808b17f604943f68cdb0dc218f42498c770c7e0b341544157879a055a0a3c309021a051c37397b2828f037c0a34309821a005c30480df0b260c240a3c14719b1164e06f814714dd0c2636b82fb0c1241e40868157079a2bf40458bfb024a599460e42bb905637e466d415781be522c0a3c15d007203da086c10d028e16dc2c941478bb6214c231810d0b62005c00981471a4e1b84249864d0575051e0ab86dd0bb60c243c987f92d9e125c3098147277617522edc2fb04fe41e42db9016821b176c00b86dd08de516c24b82fb20f2043442996cf085e256ca418af88bb70bec24b81b3002e1b74237945b0bb60a3456145db8dce005c36e846f02ae125c17d830910a620043c784630eee176c32f81b315f217a430482992f6517a65618ad50ef653c41928add092a2aba2edc95b10a511be2378a748b8f08245e8456588de5edca454545960217e466244c98b620f02237cb810992054c23744c9851a308a237c3090f261c7c581808b28c208245ea4429804e23421fdd4232ca10b060ad86070851083614a874a829f12dc30082c119222bfc0a7820d19ba0fec669846f05b61b1c2f08c1e8583176c106c3fb19a62bfcbba84630902337c22a8c91041a0b040458a7088ab053c131880b05b60e74a2b43fb88aa11ecbba96b907f6324222accd70992337c2a28455100e))))) (q (q (q (ReplayFast.packedGroup 6 0xf4c6038933019d07060088c150c8e303c0e094b68577014c59c41c1812e08245d7412788fe4e02041c64701160aec6038333181e304436c8647010608dc60483411816049c0d781c1182a11d441f41c1981e0074323800b05920b8c5fc80fd280a11a40e042378f865672093c42f0bfa4fc4093823685770aec6078647030a06bc199893d16710aee1998c0f0c8e020c59c80531ca606bc607864718220d6c19986d901062ce4029836512a65ddc1f383f1066d086632386d50d9e06bc0c28c1483830f046064185af6e13bc302818515e22a5402982bb0532011449281c1080e18dc1ad85b7096d07065698ac10be61b7c9c686910b4618cc327868b04322b6a0c2c4ef008a0f04302817d09de0a6413f800b0be606140e08b4916722dac234849d16d20fccbbb85b707ce0244abd86a30de91276234842d093a1fd43bb82e30caf59445ac41c1830a18140be84ef0532002c2f980530cfe31340e084630cfa195c1f98ca3085a12743fb871d22a1195e2db85b5204a32ba0e0cc0d008a09fc00585f30dbe4e3434895990c6618fc32786b918da32bc20d81c1050a1e0c5e48c990e9e195a345c26b1ea119fe00582c902fa03fc029818508d2022c9ed46378be65834005867d008a1b7c0ed81d3068a15540798524830b1814277829904fe32b45b68c4f00a606120d8c55506890616607817d00160b241718c6f25c61e0c3c3874f0e3e06c49948183030a326c21f8bca8c0b181431b46578f4e06c231bc35b096d18160be84ef04fe002c16483010f1e1ddc14c80450be616dcacb83f3271a181423182530be62b2c5848ad72ca2082c57044ef8be618e42db835b0be61b7c00e8a570d22120425b400b89de17cc005899b0c92192c31b8757096d18de2f990a5001701142d8800a8c0b17cc00e945508c61a5a2fcc0df00c51636411861488ab11b422a4551829a17e20afc9ad02bd13a631b876a807f13a401f4549803a1fa2020c13f008111e61b684788a2322fc38a42c185360b020c6c58b031913d6327883a84d70ddc40d40ad80f602b2097c12f04d513be45f85108917083caf84467803a5a7a232c6ff1f510cde0418466813f007404f416585b6059216ac8a107b101ce34584f68083010403942bfa1be19fa0bcc1792aa109c6164885484b3020c23242578b72122a095c2f104ae09640954237866e5efa0bec695141a05f435d41e5862215420efd061028903160ff87a8803b22fc39c801d018a16c402289db03be537430296e083bf00742d889db0a65007645f801c83af075c0c8401d83c601142d5801d10d1075e32b8236803b03141388045117e007405d858d03ae03140228639117e007439c85490b62077c0a78c0720f218f40a9804b2da21e3c3c9874f0e3e4ca460b9061030606c459d41df808a22fc00e976903be321c78241df818a011431c88bf003a1ce42a482711d9614149c981218076007a00ec8bf03be0314bb488c5008a18e4138820503ae07940f1802520da13d40d782a102fe1d0c3d081211b7641e400e82be824318e447184f70d261f442828191236238047b240c583c6011416a80c510061d6a062c5b11db613bc2d880450eb604849b19499117e0314468886910c6123a434c5b1028909c63ad886904e208bc262804502ba219a434c27104561d6c2d889db0a920514423848e90cf4dec9ac81008a9305842a44271917e1d6c0ae82708a930114378930084e31d6c02283cb0a921d6c2d8803b03b251b40908271109f026c2474549808a15220cac195028921160b4861b035d21067fc911b2085186e8eb929b0c364a3a41fd2cf107b0494a5a426184c2423a248c28709210a9e37582a6907357f41ba88d6906317844188843069920ce0e3837882e305c425944479586306c603863d08da111a417c1ff028905f60a9817c8a37188c28d415982b22572400cb8d109d1876086896a851f019c7d2926b06c2019c94a4017802e0a3a13bc01704ed07c600b81f08247005c09144db802e18720e7c017039d0a7e00b829e811f005c04740138026005c26d43dd80260f7224fc013093d1ffe0098e448ff7004c434476d802e1db2005c01700151fb600b87fa890f004c243474d80261d323f4c01310651f5600988cc88cf005c233434580260d123cdc0171b41160e00b85828d77005c35d45cb802e172a21cc0130871188600b862089ff005c27f40c5802e0312284c0170a11152600b85488a37004c28d478b8026274a073c01701cd05c600981708eeb005c588406d802e01b23b9c01312b11da600b88b88ec7005c4464761802e1da23a3c0170e8d135e00984d68eaf004c3f4473f802e221a2f7c0130bdd1cae00b88ea8af7005c2bd4083802e020a120c01304811ca600b8c7a8e17005c4c8429780260a5a380c01715150d1e00983468dfb004c8ea46f9802e3852291c0130a451b5e00989ba8da3004c87846c7802e3f8235fc0131f751ae600989b48ca7004c32946b38026220204dc01301351a96009892a8d3b004c4334695802e1c02347c013116911860098460820f004c0834129802e04a2341c013114919e6009889c8ce7005c37e466f802e2812331c0131089197e00986728a3f004c28f4531802614c2182c0130609195600b8a368ca3005c5244647802e28e231ec017147518ae00b8a348c4b005c51f4619802e) (q (ReplayFast.packedGroup 6 0xee41b18361023a48941d2901081375dd429281a90b6901ce292977100f1017ebdb805f00a209ec0398409008a038c46e405f80a209ec039804500be5dd466688dc80bf1294231805f00a20c2c17381db01d6026c04f837b059209ec022827f02ba01e42a584e90fd63f7c00d844703e20f341f2814f0232156c5818253192904661f28fc1011608ca06ecb81152e30845b2409f82ba1aac2a7807926fd026e039805f00a209ec075804502ba212c252830b03b6102404f86b50d6e19f44b482e70136213a04fd7b700e6014413d804500be076c185884b094a0b9c04d809f0e1e235a063c08b1601027e028827b091e017c18582e7007220bcb4d83210566272cb19801e8137011430e85a50b6e07ec1a2407380be014413d80450072057419884070802102c0668cff2f6e136425d84bd057a4dfc3b0946305ce026c33486ad0d561abca7084b312e24d7425881d30ee60e3c431802d086e0f1431a9533188a0e447d0405f80a201140398407081633fca31805f019501ce028827b013e083c14a94630de2123c03980eb02ba154c03c83bd0776153c1c28381096627bc085407380e6011446b409f80a209ec075815d013e5edc6dd409f808a238448d855303d60bfc03cd59b13b25eac0a4407381d601140ae848b01c64edc02f88e11236154c0f5405f81f20ca46dd405baeea0ff43d6405180a21bb401c811926fd0146bdb815d0072571c02f86e904aa0f2c49a9775080e185c07b80dd003a4d6484e848f092e102400f863913d6295c03c89f1058e4edc4e18025040601cc02880171e5e00d41c890b3121a109a028c1d7057e014421d814f0fc2156c3898f2f00b501ce039858703ae0144581808b0ac901ce5688c2318862fdc00b8bbb0ca2053403990b303562fb202fc15d007203dc06e801d0796123cae3805f0662101c06681b70bde5edc9bf84bd28c61aac357822f10ca01e44f881ea80bf5edc0ae803901ee03741e5909d091e571c04f937f28c61abc06383c500be3a2462c80ae818f4dfc355815d00724d6407b95c70ad2548425c84c51e7a117c9e5876e813f057401c80f701ba00741e595c70246027c02f94192a42369c19088d7018e1cc40a2405f803a01cc08f805f0ab61b1204fc3f5269a10240f0809f0a661492091c4a502ba00e400e83cb26b203dc24782bb07ea4d34164840903c2071404f83bb220e089c0fc87030dde022c09141f9803a07e40d7839107aa4112113ce0504460ab411386752cfd0aee62c8dbb05764aac454837b0776074c173840903b6441c4f089e9088e34c458d83a31eb90aee74486fa853f16dc27b403982ba19cc079803902ba0aec9bf848f05f21ecc01d847b053e211c0a242f981e60aec9bf934d02ba11ec16f829e857704e407981d90d5a1abc37186f10dd20aec2528c87078a0efc01d942712ee14140578331079e12ec084838e857700e424742b38786123a12ac5690a1a145431d41e981fe07a2093c8bf00165d343418ed88107191c560814d01060eb410c8c1105f2022c12a81270382305212acac10c8e022c04182191822026460786d910b102d634e8c608107302405a8255078e08646088647181e020c5d785bd1581020e560808300160b2410c8c11181e1b64323825b88e6022c41e90468107303c10c8c110c8e3054a5584750fe61eec2ad808b07560dec041818e84ab086425b8647180e061410c86e913720cda05ac25504b609fc1598c0b180e06bc15d8c0f086602d215dcac10432304432395c70576012c1fb42b3980e06bc21880b58432304405a88190b2a0aec25b40b58c8e2b040a6821918221fe4b018c0f016a0aec045801d2089096e12a8c0904b6302cb8f850484b72b040d783c7043230443238c0f0b661fdc38e87f3262a170212acc0904aa06bc12d83c7181e10bc605834101c214ec1da425b8c8e2b040a68255035e0864608836504b32ef4b0186a7056509563238255158206bc603825904323044323808b04b60aee10c8c110ab65edc60a42598432304412c8c0e84330aec10c83cd1811086632382bb158208642a887170fc624ec6f542bb9582303c10c8c150d9e0fbc60382bb29550866bdb8c0f15821094603821907dd10966078647030a06bc219844b05771fdc38e8647057645421f7cac10c8e0f24604808b08e60264a5a4219803a1b2436a86cf043206bc60a8c070be6239c1dac647158230341f783c9076a30221f9d48701c20d043d2842487df191c560808b181a03fc60886d92c950cde17c86471822303460a855b158205340458b3928fa301c19b8365878e303a19bc08b08d61b3441f42f98c8e30346088c090e7a1f2439085511581033e04c82f8816b021432380cf182202d4607847328c902d60678c110c8e053404280b5182a156c0e08c09078e301c12dd47d1671070604c8e54816b033c6088647029a021405a801d18122ee438b87bf0e7a096c60640b5819e021432383c7066e02d438b871f0fc620640e043378c8e0aec60341c198220f1c6038647030a0704055858b0b2a21242ab825b181a11b440b837b078a0fbc033425b83c2096a0e0cc110c8e05340428baf012e166c05b8c150e2e1c7c3df8819038230241e38c072d3206140d741c19822191c39e81271819033e323814d010a00440e083cd18122ee438b87bf0fc637ac1048baf288a) (ReplayFast.packedGroup 6 0x1872063c0110b623992056c037258a0622016c02d0082522a03dc517284900b60168209015a018435f86c2805b16dc01680c706d200442d880c9023e07ac104820f00f64d6420584010c72141409796f5043104be35a8e2d04e6117423f87ea819316dc03d86b50d5a00b41e980c706d200442d881eb0412083c08f812f015e5bd471680c904e6278420a82e6815f006405786f901161622097c0111ff1047e016818880f7031c1b480110b6207ac10785b904ae27240af8ee908a2182a02fc4f7021900b603d812f12d6050432682570c2216dc0088369018e16c40f5814906b61b8432e811f11ce11fc2918537070e001416480110b62163c00f840b005a00940a380190ac2137402f8f82828f16c42f880112e32051ca9984ec82931b844dc948a8283083c097896b00220da406385b103d60b9c7ef865904d2095a097c20f00220da406385b103d60a6403d812f05ce3f7c373862c825f132403dc38b1b0601ec25940a9815204d208fc0c706d200442d881eb041e082471684d3019209944f0811f0bbe0b9a08fc2091c5a0da4064826513c204bc269820f0022031c2d881eb0afa0e340cc807b0292057417381572915031e063807b023d031e063811f85fe0e32063c0c700fe12ca085ca990116171a064c19d1ae2066a063c507031200dc061c061077d02be3008853094500e669489e3033500de2db820f0f6600e4a458227006e02bc0f886c2815f1ecc01b86c301761ecc01d811f01e6032401c948b044e3b2c00885b1015e0b8c0848975096a15741c785970a0a50440a080c30b4102be3d980392916089c01d80f30192031c7658011021611342fc8505015d07c60f88908823f004429c40c7866212eca7387b300763b2c18287810176012c008811f0072522c113838f044203cc29d8785115a2e3c06481230abe031c3a3411f8f66047c11380392915089e2bf842a823f0cc425d94e70f6600ec76583050f0202ec0258011071a0e3c1e6853b01e6032408f822116ea1e14456855f0e022074216808b09d5088607980c929ce08660878019080e186a008c1d9002105660ac82028047019c92683932501004613d852b0312008c2db820f03ba07540f080111d12102c2d882191a92094403389b68433043c1ae80191b6254c430d4023831216dc011820f0b620f341e9833120f212e425d930512960d541474023831207740f085b11d12008c84591a3238e101c200840b23b247341ab91e0804704740ee81d503c244b410c9083004646642d8858f080e102c33391c9048a088210cc1dd03c20e64203840b258a21120fccd79043107c60848dc883df041c11641278be6049a0dec5b106c222dc93541bb9f3e0d8494741b7a4be0512007d2c5074202bc2318fed1f5e3fec95584791fde06dc0d4811d006606440138ffd1c021e645a287510f96091445483fd03a63fcc7ec841107da16fc29e800f07d206f40dd86f72c360ce20d4c04b035106de7f78fed06be06a6135811c82e3047413591b10247047427c811f823e04749628375081618e40328191080e07641b5840100a256445bb8b8f074a050208fc11d258a397c8ee411d823a3d6c9628f64823b047400e8f66823b04741ca8f5e823b0cac74485571c0904661078041096d01f62d482c080e7102416f81db04560afa037c6cb00de1a9c35196050c3d01be36585991026204441588210699017e8f681db0be242a4156910c804309ec02088bf06b6017c0398119023e212c252812302e204749db81c52bda01bc01082ad221d0086020835b117e09ec02f80730232047c42584a5024605c408e93b700de0f1c1e9850f0eba12cc91a93b7038a57b41938021035213f428484d30f7201f20d4c1d30eda44ec0f680c5104e0a943a8823d28dd01beaf68327072e380449f87a3222e1d146eb8059093203140374171808222fc13d811f1881048e020827b023e04641ce83a30246488445f836d11ad048e02088bf04f6047c42584a5023201cc07980eb07a60d6c0ae833306f2038c9db95ed2db20ab4181850f0eba048c14d86290a4e07bc4178c488247010445f827b023e01cc1ad80f306660de407193b72db20464af682ad06060e8c1ce884b00be0f4c24b848507fa363c9168a930549047e020827b080e22fc1b9809e8233010408c8373008222fc13d8048823309ec08c8041117e4074425807300be0d6c24b811f06da038c81483271c021e7c3ee843508220ff481e411f84f6010408ec8bf11ad0466039804100be09ec08c88bf11ae22fc425835b092e0db4071832707fa047470086a1072a1e7c81687dd082210d208ed0132022405401984110b7e10d41be87d8823301041b9806680e7010413d80f3117e0cf40398f131e360e642038f1680e7010445f827b01e60cf41a88073080e3e82039c0f3117e0d4413d833d073a101c7c8405f917e09ec18c805f208a40bc1cc84072081017e18c8c2d00be101c948405f873a101c93a404180720144022805f00e609ec020840719fe027e03380490cca0e6c9404041808a0c6419e836311ae150c42593b7004a0104404832080830114252815d07fa01042a082a501c64edcaf683270d823332039c05101d63a24bdb805f007201cc1988407080233fc25d946302e201fc1c781091fc6026e13780ca80e7027c022815d013601cc3b085d30fa6))) (q (ReplayFast.packedGroup 6 0x9640208cda84b3096424b88c284b3053c1678c5b04b21b6458182810262362c63e82c90e4d0b3e12c8497054e32544618dbb28a90aae14c8e9701be513407b42a785321824153896084b3338412c82cf110a1d241f88cd505562c0a12ccce118b609641458b8084b3316c6708565029e05545c0974b199a09645ea888501c215940a78b0305563354a57853b0d7a0ccc629834b1aea331a1a5c0ab20c20d2c1a8884710e23f6c065435181c2056c47a801e859f15940a78ce108961ff43ca86d917024d1c623835117a90aae2b2814f08d20d545ea82cf0556316a1aac4690b4d0b3e07f8469029e1b642b2815506aa0b3c7014355829e1b6434d87f7102a2122167c14f0dea0f9c3a482ce86a3081464a42cf86f6053c36c869b0fe21dfc24b82cf031e522a167c693040a06d40df8fdb0c810aae102828197020aac64a42638326007a081c09104c60a040be83510db20d542f98127001619f4343869f13d6118c16487cd0a4e1acc26d93bd2b2a55bc5b386a30aee2c9416782e306f60e040818b5886ab00641318b7305020d4404886d902fa1284a2a82c91b624d243ff87fb29662cca140c26301220ae41e3835516e611145c58b572ae60a045a3435585725dd4374815d0be6002c33e869f13d61f341bb8867213a21c40a24351812205f42518b6d153e2e8c093800b08c60b24a0689290f25098e13183511529098e048826329561fdc40a855b0b29098e1318b6d06a3098c0be865d012200642ad85c5059236c40a287ff0ff652ca184c0910aea1b343008a9501320534045938684c75dd41e382b90cba11ec08580910aea237c1318351169e0c24ab98281167d0d4699f809084c7024454a941516d5042e0858262836f516c5474011802206da1a6c011105d06560088194868b004441942a380220a8a0a7c011029d005e008801684ef004413b41c78022071a0cbc011032d0ce60088c62839f00440e7433780220e9a198c0110ed902460088090865300443cd43278022172a190c0110c41035e00880d6863300443ba430d80221da2182c0110ec50c0e008873e85ff004439742fd80221cda17cc0110af50b4e008870a858f004418642c180221eda0dcc01103710afe008965c857b004424242bb80220bf2159c01111750a960088ae2853f0044b2f429380225a220a2c01102890a3e00886f284af0044566425380223002119c011176d08b60088c26844f004464e4221802233c210cc01109a9084600884aa841f00445794209802231420fcc011197507d60088c3a83e3004465a41df802231c20dec011195d06ee0088be68337004421441998022310a0c4c01117c105ae0088ab682bf00446844157802231920a4c011194d051e0088cbc827b0044679412f8022319a096c01117d1047e0088d14821b004461b40d180222f7a066c48100224f241f080cd0d1a1a24068810d206a00440ef410d840a54bc01f81ea81a3034481a94d681a3009c3468689025a04dc2a981f500220f8425b840502d6231a066c0110d0219dc49080cd0e121a3434485f30bee12042029385096e0f849c788c7279205ac0f540cd80220eec3d8847d07c103260088500818f00444b140ad83c200fa04fc011096d00fe00897b7003a002c0ee808503aa076404f8463129654e4744891500e209ec4598409069e1d8c20380ad007e4e3a056c01d015a031c6a480c90a5209141f540c98522089463a8e2e818f0b2c1ae40ad835e020c05689a905260b2a056c01102fa020c3db88530f2637fc56592fd0c31027e13d8011003a002401394290c4607640ea800b03ba22cc0a2840b08064d6449694d7076250e4629850506f213dc07c845a81030b4c0d7405f802230fc2ad8c3a808f00441f0403984720342016c997019500462d8802d00724b140088407013d00e6008862e806f3f347ea83951f9500b601b8039005a0f240564037807200b41e48037079a011c107805f031203340a3811d01025bd41dc86611afe043ca4f843317dd0206104802d079200dc01c804700be062406685c3084208440a3811d041e0f348028b7703f2102c1218fa680bf00e401683c9006e062401683c9041e0f3402f80192e1e043461c405f805a0f240668039006e5bd4104810d0279011e01c802d079200dc0c48039005a0f2406680371f320064097403981920a6401c8047041200442d8805f0a0e07ac6e4877b1ce5017e01683c90b6e083c01c80c9008e002c1dc8037002216c427b8dbb123500e60648047001600b410483bd07721b9c1e683c9006e017c01c89cb09060e0c00f405f819200b42db857f0dce0f2401b80110b621c8c0869345010207ac0668524808f032414c80470b6e00b40ed820f04120f3413f83c9006e004409e8407018e00640579048808f16dc016857f01921b9c0e981db041e08241e6827f079200dc00885b100be047c7048801029200e4447970d074642a402391070ab9011e1d186e70be6104c9278829047a011a0a4c5b7002216c446e405f805a16dc1dc83c9006e017a0a0c1390fd503264b5802d079204341dc85b7019200dc00885b1091205040a38149074a3e920a4cf89080e06ea0a3c01106c214640de4141805a0ee41e480370b6e004424480c90b624a541d2812f880e4a3a064c02d0792032208fc02d07720f2401b829e819316dc01b83b909ee) (q (ReplayFast.packedGroup 6 0x1f442940bd807a1ca2044c03d0002516c328801d00160f04164889b06a501f66bc8612807b00f40a2800f011201f205cc6d908c64fca03ec03d0002003c36c8aa700fa02d6045883e8147156c68e40898aee000436c9413001e00043fc807d279900f6102803c80fb118c044841d0c9a119a01ec03d08c6000400e80b900fa11a404483c1030a02d460d407d817200f423180a3030a01f205cc00102aa00f4041800f035e028c23186d9003a107405c82c925de11cc00c837104262f74a2940b98002055401e8083001e06bc05184630db2007400494290bba084c5478469167e497ca2982cb167a4bba051c089007b003c00093cd0ffa1e5401e820501064ef444a80a31af2265a051c001001e081404193bd05924f343fe8795014600f444a827f09c2182441a80b10ee652ca058d361004e295a01ec001001e4f343fe8795003a02b401e820501064ef444a82c9001635e416581bf2b0207ac02b9358807b000400793cd0ffa1e5413f88950079028e10280a3000202c45fb8083277a214c164800b0a0902c60518001157a516c01e40a38002003c9e687fd0f2a081404193bd10a61fbc14481b7059206bc0058b4680fb049c561404f8682564201ec2050105003e000800f0106013c172803d0331013e000804f035e1b5400780830422095c1028233012e017e0458858809f003c6c58082807b0b7c129943b04ad003e00781af000200f43fe8795188e024201ec6dd04220554250847304ad003e17d82110002003ca0394550f26118c3fc803d03320614093814e807b52ac12b400f8592002c0cc82db04ad000601e8619010607d4000800f187d0006041861902a607d436d805f060e1e4c396800105c62b2c5ff808b11dd0006041804f0001017e041800105923894027c00b1af22d02026c2c90016389201ec00104fe07d430c803d1596300c61f86cd009a04c45ff82050c8a03f45da80a3054e2fc2026c1f50c322d0401e8001035e08145da8577012e5a6440c880f0e3e4c6c05c403d8c320534565400f98422b2a000cb41001e00f400040238c8a0872007c1f50c32027c000801d010622543c987910f8e205420c8bb5001e0ccc1b683672b3a30941dc80231596017c610892918a6099461f84f51bfd003e30c81f5010622543c9871f001e4544565400f8c3207d45a08083112a1e4440a8419176a054c027804d10b63094007818300bd003e0fa80830c32054c5a0914f0ab2156c29a85730d4e216c44a878f0eee1d3c3eb86db013e0d6c0d684df0e761d0c3a086f70fbe203419d800f035e084c72096e9086a2b2c20f808b0f9d003e0008299113e003c5f8405f9596020c0fa9061108e06d45ff88491b7900f60fa8619040a0a6c14a8bb517e25d2c0d7400fa99a30ba000c61903ea000404188950f222054565859500be022c0568ff9276e003a000cb41007a00040d781f50c324b945f8974b040a2ed2000c1c7000100f60258171065600040308c1d0f66064402581710656018401e8ccd1d8900060fa8acb00fa042400085210a4e30fc5a085f30016049c10d82e30a92118c5f88bff01061b6c248407d8c32307403e8185017a18640fa8083112a1e344108c1d2ae6309461f8acb1e0a4d8431c85dd077221e461a80b1007a07ba03ecc1d0dd601f40ad819104aa3b140d4900c817b02f4058cc1d0c3204740298b408003186456581f500c202ec08493b716820004610808280034d6430c814d03ea056c1538131063e081407b81a317e22ffc4308bb501b203f40588000821301849ac801d02124d841a280830dd601f46c5815b0bd600c497681e1255504260fa861915961a7c6108c3e8177018408e407388aa0d4a012d7b71af22d1a00bc29b07ea1bc414d816101760adc49a934d28c6078445f835b0c2e5edc24b820505be01cc00b89cf080e10244ee8639038a02f40128035115610ec3f087dd0fb61d143cf881f02fe0c6c2f2407385361bc415b893502c21bc414d934d05be081405d82b728c6078445f835b0c2e5edc24b89cf080e10244ee8639038a075c05e836d004a01cc21d87e10fba1c4c3cf831b265a1ebca9e909e81770a6c028405780ae02ea074c4ed074a5792052c0e9197e07e40528cb715ea52ac36c8109268e2f32084c0e9197e0f5c0fc80a515ea0a3c10f8c730cb20424a598495008e039c3d4843e81d3029465b83d703f22bd42de8bcd01d2041e084958081d307e436c83d718e631d444b40a595ea029463981f907ae087cbdb8cbe814b07e40748cbf07ae02945e6859b15e903a608486592f5a1b8c23e960110d6167ca6b85630ad617641b486630f1502960fc850b197e0f5c084865929660b2457a85af28e9028e2bb809705e204ac0f3409d8656088c74483ea80c3012c0b880ef01d2018419588bf003e121c3b392aa80af4f2402b409b8702011a040c61700160202043c06102dd02061378d8b0101015e27c80f303b607440e180610302077445f83bf01de026c3568057062e021a04dc0ef01d2018400f81db03a2070c38384bd0972060413588bf04f2253c05186c3020e02740528047214a4d3404d40a5878e09dc60180a08147028c0528327008d070e0ee800512ee1c1c77d84b9097a1ffcb19822f0f3a1d74a134095866608da049c1c310e9001e045915117f6024c04a800706450a060f6814484b3) (ReplayFast.packedGroup 6 0x33e03a801100b6000c0678af7087a05f40008e2f0bc2043407080d708c6279429d83490e99035eab786a70569033e0018293019e0dbc05ac4730169033e008847529561fe4000829105ba20c203ac003043207c4107800100ea13c40a34075841e0864045820f0432000c0fc829303e2051403a8107037a11a441f4075841e08640ef829f112d01ce148800080e337fc065405b8006027a01bc55b07ed008e3ac814480434cdc89c40038006010200dc5752b3a4c3429f40038006008cbdb8ae5078e006c01b8021197e32c41eb80cf193d0086095855b0b2a2064396871f0f120084045814d0b0100862b682e90599006e10c820f028e089c0de82e90fce1c742a84003878e006cbdb81dd00462b940088021000654e420281e1004e17b41ba80cb030e5c646c782708007006c0ec80110006006c0ee802100b617744a58035056e4b7202dc94b117e03040718379089e016cb864021828a006c011931f00e200840584071917e006c0ee8023263e01c40ea80730a4e1ba408b84cb004210e2039c6e91cf258340d8407192961ba4a9c807100ea05141b98e790c7258340ac401baeea101c1e380232f6e006c01b808b04320dbc2b68591059900de1078af715d61644577401b8046000cbba812f00220ae425386e906fe22fc00d8145006e07fc4a781a10a4e07ec3298679092500debdb88bf0dd200dc06b813f00e657b40d3833d04d620e2039c05700e5035e45f814501260904080863304d60cf40d395ed03b60c6406b88e082031af433c8629063213ea00dc37f00360e2c1c48101039a0512097d7b70bba04bc00082b90262022c09e813b0292089c10481bd05de036c399413d829a32ac6508c551966026417780db03d104ee0a6808b03820b74366898b193104c610c836f0ada01ac166412f841e2bdc575806b15dd000e01180030c0e1ba41e389c9025e227c45f836711ad04be1b6889e804724cc01141178a4e1a9408b944880e700849d9402380e60574bdb847b26fe273c36480a5078e008c9ce837b025e10f40b68aea804704bc57b8aed15d62b6c2fe857505da008a097c12b0ab611dc2ca881110421d54000412b86de00f4650407382ba5edc10c820f028e022c23b847b139e02941e38227013201cc15289af03bd01ce04c8477273a0dec1b4955f059215444948717108600043df82eb26d1016e1ac84c3260a019a008c01900222db4bdb8b730122016c3008a9500e60002067c643019d004600c8a9500220b2c0488601279a1fcc98a8011059204bcaaf8b6b023f03fc08a40118122016c369812b023e2d64008813a825f180404881bf164a00642d3412b8122016c09582e3152a00045b985e10d5104ae5ac811f8122180402d86d3112e2a5202dc12b023e2a54087810300020a645a4827f0c0204ac02d8b69025e13c45b9412f803a180404881270be6118c9e687f504161ddc32b412b96da5edc5b9812b078e04ba095c04116d9016e08780e10256016c5b6412f86122d9a095c10f113e0cccbbb840f0c02024424b86d902aa04ac1a08b67013215d41db8463024e131a095c0910c02043cbbb83e701c2181c5b2818516e652bc54a870516d5047e24b809e823713f40a2403180620d62086c17d15e22bd4ae98aec82132e1c02b8f3e81b33d743d790e4817b41b400040898c4e05da014c4b90986143c289851707ba00a2041c9790d1d01f62d788191086502a039c2dd1252156c4218754804b518c231802528c6118cbdb892900e620c409e4073a8c6118c04585510e324c5408d406faf6e000416e806f025e04f42a882050e2e1724096406f80020b7401e8c5d2e9608145ec403d8aa24df471f4025802e5edc01282dd19ea31a408f8205013215441d78bea804b005cbdb802519ea022c04c89b101fe5ae46864025802e0094110808b013226c407f96b902bd0096366814d002e022c2ad81c11ba25ae4677400f8bc201ba000c001007a003c12b814d004a08b41e38040804b00f40398001004a020c007946304ae11ec045810d05d21f9c38e8bb8807b01f4000803d004a020c1e38073001e166c044820517650226007807d011601cc0a681c080fb000401e80250106518c23d83c700e62b142c88ac880e70004bdb8ad1001e053400080250106005c0d797b7033208145dd80972d32206438f97c2804b00f400780012f6e00940d7807300fa0ae41e38bf7185655cc1438b4680fb01cc01281af007a000415c83c7001e308455e8ac50e4a2a3a012c617007a003c00097b700e601f40129573078e30aa03ec073000200f403e855b01120f1c5624089801e054c17d80012f6e15d4445887f132d01f60398c21001d01ce00780012f6e066412b82db283a16bc3c9403d80820002007c00f0002005cbdb845702ba020c32889cf00e5003e01e807d001e06bc10880012f6e19442f482f10aee022405e82df0caa236c322886d0c4902f6007807d06160226614800080fb184c0d782110c5600f427985e8807b0814007c08308ae06bc03e800104225edc32886cd2bee1e3c3c88165105620541a989330c4a23fc31e83c70e6a12ba000c03d08ae00f400780010112020c10285e90aee02f4481865108ea55ea05ec00f007a022404182050bd215dc309800102a206bcb4c880f2dae55e4386872b08d218aca4183528113000401e8089017a)))) (q (q (ReplayFast.packedGroup 6 0x1d401b819b03121b54059816a806f01d436980a1003a051406885d5156a00dc8a88be50e361c5c38f8c0310561dfc40c800104fe0a542cc884917821a9c20d861f12a22f12068c14501a2036e2fd815111f211cc35385752672164c3fb88150b2a156c2ed8c0305ca09fc61882b507fe1232068c14502aa0a140c58ab1040e2aec60182e504fe30c4060c3f315650286007814f0a5e2f440c58aae80eb000403a85e12f6e02840a280c1033605ac16e808b17e65ae406840c1803a000403a85e1052205140b0855b08ca16b4007802705920b748ee8fa52d722abc02b80c101da105c41c4075af6e04b42ed80751576096401e83c717b1035e5ec83c704b1028636986cb0259026e6428000810f2f9416e8ab480f744bc83581a521b9018e06f815b25ca09d456f807b284e018c35682df062d01ee02b815b289a01ec090808703ca1d9c284407580ea0512047ca8d011e2cb430a814d2f6e2ccc048858d03822ca400783c7164d023e0a28615151a000404784f11665023e54680910db218542a387971655005604780270a42149c45f92c5016227ac0e980d706da026c0a280152e8a407c09f8870802b4b1445f8527004e023c05881d301ae026c00a8144813727ac17286eb093e140c26585550136028206bc017028a0724047801583c20052047c0d706ee148422480db004e27ac04740db9b16035c0a288bf276e13f206bc02713d6362c0a2800b06ee22fc84e810306320c1428e899c81ab051401181392965005600a80d5004e4edc05e40d5802a0814962837703b6000c01389eb0162148429388bf0002161c06c93a726b2040c3f5828d0a3e180c1d18d30802b4b141bb82050006009c4f580b10a42149c06b80d50592036c21f83c7018a05f436486df060e1e3c3b88777002a0b9c11486a50702028200ac17d03064b1445f802703b6071400082c9042e000c30b835b045e08ac96b97670b76132c00a838f0206538414684630322091c429843b02c60ce43ec85350d4e15c412f895481b7011c2c182b71269035e45f818d022e160c35840d58016081400180b1117e0d6c000870709fa07ac19081bf06d23724b1894b9078e387409b845d08c614744ce945505fa2132069c0d305760a5a061c77b0b2d0296102891e814713b407484c121550266a70877b2a5e116203ecccd03720bca03ac35b0231016e6fc8000801f016c007405f80060894000405b86b60102024c0f30b55006e0948466801f0d6c04f40038006006c00780490002016c65984f115dd016e001801b001e000402d814709e2083a02dc01b0006055400782b3009237ec25087f3262a028c08f8af68093006c001800f056636b4000805b09e2022c02f81472b3e04945e780492809016e0aa82b31b5a12841078af70ab64d1c4608aad0d464f54024c2c924be09ba00dc43d001e0dbc00182190d8e51ca007c003001e007400d843d07820b3410c86d900160b240a1401b801e000c00e801b00920f040de4049803a14b436c800b0592096a00dc00f0006002c16482e30002006c10781df08d224a43c392e30436082200dc18500160b2436c801b02862ba200dc6d900160b24093869d08c64f343f893470efe1efc39e87b515b62ab457592e30b162734569401185ba0002001c00f000600441ec81f10092006c647818500a600dc65c401b800601241ec800f00b6326c04c801b1972002c09382c905c6118c63780fd011626c200dc00100b601240018011003601f4627828300e901f600d807d0092000c02d8c9b001e1824a1393ab0c12509c0c19439042e07c436685750d2a0f6400e816d0a7e0dec40c880f0e3e4c6c3bf932927be53640258bcb18de0d143fd8229022d006e007800307b207c402d8c9b113e0ccc00d407d800607c402d8c9b00920f64007801104fe0a6403a86072eee227c1f383332b3a1f043f296c728a632b203acc4f05de0f640f886cd193602642ba8695194a035406d882518de01d49a1877880eb0bbc0f886cd193615d419294951796085c10e84951c0d016e00080490006003c0088857194a016c65c800b0436049c1718c4f18de0a0c1fd82d480b7000c0078049009a0f640f8804f8d9a156c23b807c8093000c578400f801e02946588075000632dc36c8af51bde1a6c3f99315014a32c407f811507ad003e03a805b00060074007804f07b22bc401e80ad0116326c02480e1018602b402480e1077a0ee41dd88c70576010c4e580cf020e268400f40cf815a11fc06b404986e60122027c05b001e000c149807500220074067832f008e0dcc1b3817d015a0124194837b0202022c7178c3115da4e24a43804f0a621ab41fc882c820310f423988f90d46243c166847f08c24a3c21783de819f003c067805b003a040423f80ad11ba03840a2802707760ef402188710011040600780cf00b6007408080ad020f237407081451b92010c830410180ea003c067805b00060074231817d2af215dc05680e102020ee415d80c306f10406067805b003a038402d800f019e0ee41c78015020e372406b804320c20402083c3bf06f104065d885d68087010c06940e191ae06340a240d7ab3637240668f330772535c06b8379131e210206bcf33057a08c425993b70b0e0002067c003008d003e00180cf15e232e423b8003019e32e403a801100020a440008e25001d) (q (ReplayFast.packedGroup 6 0x43f2035d4e500cf35bc4a391f080a70e8c90f4051857a00540dc4017800a005c47e856706160514028822f25ae594c14e84c526ba12cc99280ab040213a42da86e906f2522a028c01704fe000416482170616000c02a878f0ee2092c2ee814504ca10fc13388fd01e20cb413e97b700d9005e00b804b85be0814031822a802f000400180170e9608bc26284bd0092012c00a88a680970d6c00e8173038a001431c894f044a5bd40294017828a000c0e981e1000200740b9804b004e0714028835b002a0af411282312bc20b8c00b81fd03fe01ac0624017800a05cc029801710c2016e1d18f2e80a7001408e94e5055a43ba025c145000a074c00e8053067e100c3a4805b06f2019c0c980c5032a113c025828e80cf417c43886bd284d016e02984030e92173caf083b10562102422e8005067e1774000801d02e617c40a281ed000607846b581d30592085c34984f7029e096436d805b03fa07fc34c814b060e1e3c3b8824b051a41e415c81b280b700140b996f520de539454b8b790e7626ac4054053828a00140e9801d02e618e427d805b06f2019c0fe81ff032603141398053055e0b8c035c69909520a3a033d05f01261b4202dc0050002000c31c82250322051402d81ff018a09cc03382e307960a3a033d2fb05ce2654206405b800a05ccb7a95fb07962dda029d2fb14560b9c20692611329012e31c808308061d249764017800a05cc69b932d1e6d00160798017009602ec000800500a6005c002803b8076040a029c037044a0814001401781e6001400b8053180608143818063001e268a029c091066e003c06e854480a3014404f40498082027a00bc26b289a03bc079869f27da4d8415586390e96005c0248781132e035410a854c802f005c04f40498fd60b9c011c139004500862a2809104fe3824bdb80dc800b09ac0108041003a00847658053028a03cc0028173066e048428e8d43087e522a010c053028a03cc0018049000a012c1ad80bb117e0a341358b4503da05cc010808c80a703cc0298ecb0002056c32f81210f0216ac09c81332ca609ac02d81a500cd016e0258171032245548dd823d0cf6477c20191ca80a705cc0028049000203cc02580bb034a08fc0298235003a016c1bb8a910119019e11a8627004e439a02dc311003a173402d87a900cb45c47f283a3231d016e10283e280a709ac065402183ee4934010901a80930004029804900960194962832b02e60c2c0b8824308161e12029c0491cbe4b1419580050096000c1ba944d028a074c0f6805301e605c2029c17304fe0a345ba8109266e01ea024c05306ea0122029c3351cbe00140b9814503d606fc007837501f1001627f8053009602ec07a800480ab0c04ab581ce80a709ac0f080cb047e0002027c0910032139a01ec205002100ee102801a805300a402b81e100760c3c00e819712e500ee375803b11ed00a6375820503b65bd42668bc30052067201bc145003700dc00880910aee006c01e804f0c1a133c552404f806e006c01e801102a202442bb804f11821112027c5bd012100f600884a301222e8c2cd8a9e803700dc0088c03052a006c54f803d0a8e2e5a01ec903021e2d442ff800105fe02442bb801d00aa2d745358409199d006e6018295006e240c17f810f05ca0044048857705e200f4306860f02a2006c2ff86e50122007499c87f102f618fc64b934a8037118c234801a807b056c3728c03052a44c413f80110122007405c809104ba0554481810f05ca1b9423397c50c9619242ee85f7004e148c28d95d3068e0ccc1a19445170500de37880172f6e00449bf83c708c602440879223000200dc3068aa51532025c2bc855b0bc2203c408806b2636208454e81f30ce206d4164955f093500de0488017021e1b4c00097b7006e111417c85e105ba1d7a01bc0912f6e025c0a6859b01162e2c05b87170f7e1cf4b5c8b9c802300440474007912a1e4c38f86db000e03ec44a87930e5a0b5c0458112804b007420584e48023009401b8011007a11bc55c84f1000100f60088037028a362c164803d033651cc2fd403d828a362c16f82c9006e004423888071556255c0b54011806e051400880171b1617540c482c9009e2ad2008c037004a06ec2378ab90022013a01bc025007a00dc0298beb2f6e2f8a029c03d006e051400b8d8b05ca2f9201ec025028a11bc48185da806f00940a2803718060a6c55c802528ce06ea01bc025028a2fac0968d8b0db20b2412d8aba804b009401b803d040e1b4c02980b51575014e01b8025007a05540a28c0304fe30c41728497003a011c04f80c10da602d201ec00f003a051406d852e806f00f401b800f0a5d00de012803d0baa5edc2ed8145006e012c1e392e50b2617d42ba85ff0516576c000403d807a2ad4012803700960514bdb8abb0ab616549728813155220ac2ff828b00b500f6012803700a6012c0a2803d25ca019c039806f009d01cebdb80d680df00040a297b7006e014c03782dd078e2f52033c145006e012c012807325ca022c01e8053003a2f445eb8bc10bfe000403a808705a22f145358ccf0bba009c0668067097d021e172801d0c2e032c96282bb004e5f1405680cf100901d65f28087009d009601b804b028a066c029814f02d601d40c483c725ca00040378291004901d60cd816b01161b54239883e806f) (ReplayFast.packedGroup 6 0x14003820505be0b943a9801b10bd00160008021002e001408e823507b5001e00180190042024400081632a660174017800d277a054cbdb869f153e42e40034035804201ac00040338002008400b803303c201cc03680ca806700840028173000201ac20596f5006a0814001828d2cfd00be04886db2a6601740178153009e01a4a1a402b80560512010c0010042005c0028173006609ec0f5804101c600e405481a70f8a07dc08d92e526dd01060658039047205cc13d81eb02ea005c002800f008208146c5829501110106065823902e605d400b8005028a13f40454033808a0c2c0a281d3002e001407880eb009601d401997b700822504293852106da1b5c08281390fa901d63188629061607f41a685b512d21a74151404b81d603c4185814503a6005c14e80d30972012cbdb82e700a6064c3b9858480a70b9ca2f89d50281012e185829d028a00cc0fe834d008609b40464045809601140f0840911b9012e022802100f6078400b800500a64e0c0258c5306f20122029c0eb01e20084022807b061605140f0829d11ae21f4131804b800a05ccb8683a3111d011620581e1080e005c0b980771aca0e94221402daf6e0b9c9bf804b005a064c3b94033887e011a010c0010042038c01c92c502e60714002827b1ad6005c83787430f4200cc70c80a9212a45947008052806700840718039012209fc18580030db655ac3c88815006616642b785b500921a0c04c403380424b140078ccd29ca00ca010c00104f6026c02280050136003c078827b002e0c2c0a2802106f2021c9c18c53087e011c03a84092e7d021e04d8005001e0c2c01083790666000c0b985f104f6024413f8017010e5edc1e382e71fbe042c5fe830c810f043c0018047010e0174a9980af005e12b204dc001081600e413f80cb0122071c1958049006e0814001801706ce026cbdb83c705ce3f7c08595730619026e04880032ad61e4c3de8047031e0064057837b075100d601a81448133194c17340978da6084a049c77305cd023ea2f80a706390236163896880670d6c00b800502e6038c0e289132a6600cc1b695b480db06ac0364035800a4d640ad803481130224045cf53002e0ab48734089828a2c4c79e819c810f00141dc833c810707b4739407d80fa08e46bd407d802e456c11f914880eb05cc0e280051ad641bc3a187a1002e01d4768807700f638041d1904e80f7005c8b8823d249d01de00b877c80eb005c4974073800a04d411f811c80df005c0b9858701120e8c06c406d84724552035c0170c4e3cd2032c017032208fc11a915e808b01140008017019608e4032404baf6e25fc9bf4039802e091401c402d8d5a1abc0e584d6802f005c205804b002e00b4035820503c24d340008173004a101c03180c302d101ae13d802c8097005c2058017005a4b140a281e104f601d2016c017081600b400b92c502e6012c035934d003a100431c8025080e211410281eb0132165a035c04b005a000400b92c5004a101ca3182950196030c122929a80cf0c54132845303fe441a025c02d0616012a016c0170816000400b92c5000a05cc033804500d6051427e8025005a179c065402da58a00b2035c067008a005c0a281d300d609a41338265080e0cb4496959901e209f2035c017038e0a72033c017258a019c03a814480cf000400b92c5000a05cc0f184e3080e100431c800f028a000c0e982250322019c211883701ee057403584d1030e0e948ee406b82464b14a998b7700660d9c8dd40678c7200142f1892d021e1abc35b959926b2186c9bf845d055100d6972891e8057006c2d54017800201bc0138067002e00140b9802b00d60af401a81f70192143c491955f00861124241859702d100d6037802b00d60af4666800100ce005c0b9803501e208bc13387ed161a0cb417a406b80de019c00b8d8b00d601ec037801700ce05cc0008027000a00540588179045e248c9ac82c280d7005c037801d000205cc01a80e500e500d600281730d0a091401a402b800201bc013801700da003c01580c900d500ae037806d004e005c66681730056039413d850880db01bc03380171b1601dc036807b8b3a55646198653257901b600b806f004e002c6c58997000a04d40b9801d038a01ec1ad806c80f701f403740779b160004013800502e6040c058935902f252cc491406f800201dc0338017000a0814001806f264255f400580cb05ae0b641bc84f7160501be03b806700de00040228017000a05ccb7385e70b9e3a3c039c27b03d501be033820500ee005c037829d001600b2037c01700ce08140b98077008a17c4132800f00e6173c74781eb007e265c0374073802e00040b980450be201ca03bc067002e00140b982050006000400e80750e960ec40df81eb08124d643ce82c5106a04449b08077044a23a203ac001000600140b98639044a01d46fb8d4880eb0d749ac82cb2b02265a039c07300dd019e0338005028a01d406382bd25ca08ba03ac067028a114c0008045002e05cc2f8800f00de0834039c245000a179ca728f87055a4442037c00502e604d4b73806da9ca01b2033c017028a019c6c582bd00c608ba033c173000a16ac428801a80570004033802b02e600740e2809b000a41bc3a1806f047e091408e90fb20ba0ab2037c7a10e2204d47008363220a059c8d2406d855a))) (q (ReplayFast.packedGroup 5 0x2c0309359001a0de400c81d103ba1c1c25c8a4b0dfa011a006c00500160034283907f004a102c1508250803300140059088802f0894001400d83b60034007c001000a002c001803b051a4222006c001000a002c00182252111002e024800981e6002c189800d0e0e12ec28381dd001203ac03c88d6801b0024204800b052a0c541858009001a000410280371c7208bc883840709960bdc1bc400b801a051400581d12792005cb06892c80170514006800104fe005c007800b019609ec28e400f800a051400182c9087e01543c78771048e093c10b85dd2c1a39e44388139001e1faa00bc14500060024006800104fe0a7407580170196102413f8001001a051400c97b70012000c14e80eb002e118c1a788531bfe193c06a4017800a0b240e9843f00aa1e3c3b88247042e014c007d7b7008d0026007830b06260c5400b81dd0a0e0de49e48707040a074400484b9097612f417b840d052a0a6c11783b30926007432d8e6b0692060200ec96d0cd61bf40184017801e518c189830b052a03ac1028037002e4d2c170864b07a200fc1984017800a0034b8c970d0002005c205839f2151005eb8c80c31c71003e007800d000203ac00e850704ee4f240e88379002e58341814017800a0514001827f053a005c0478055042e59da00ec00f028a000c006800101960b6416b80170102049c0e39775108e0afc337851d06f2013458280850129005e0a2827f00325edc00494290c461774488801700460ec200cc00305b20b5c15f866f15ce211cab98b04802f001413f800302fa0b043c7877128525604488821704920a7cb3080970595003e002814500060034000827f0592074c02a878f0ee2093c12385dd042e005c075800e802f049cb068e790282080a007c1d3028a0a74488938d00a500360068463001e141c13f8707033e08140018853275a076c3b2818107fa108c2278070801f003413d800f0616101c2e88378801f003413d811b001e05140fe834d053a03c44a1826d03262654049400d801a141c1bc95e9040a000c0068507275a1d940ed800103ba4f24004818115ce246a006c27b001a046c000806725ca314c1bc840b000a08ea006c00d001f071c220400d800a09fc164830b000601543c78771028a07f41a680012afa0a7406f826d096609342ee80a3028a064c0fe802d003e01fc1694007800a098484d83a31f61001600e80010042005c0b98005258a009c83681e100dd00160008021002e05cc019800503c202f403980650816217403e4005804200cc000801702e6001405e807303d600ac20581bf040a17c400782cb000d0016164803302e600d420585f1001e) (q (ReplayFast.packedGroup 4 0xddc00480270002000c00493b700a2001401e8007006a232a003c005007a00040018009276e014496282df03c208c433680d90012001400188bf0056016c00d400580124edc00080030012005496288bf002e0014010400380124edc0008009258a22fc071827b00060c2c01e81eb01ca020c02c400384f6002407180030016144414093b7117e00c4003400b80120a0400180f1053a4edc07580330016007c01282f480170a0400c801e8007002c0f080090c520b2413f8001000601543c78771003a085c29393b7001a004c14080f107fa5cfc017400d8a4e1484314851f013216d2005c2c904fe0004004800300aa1e3c3b8801d042e0a040e9958301e2034c07584b900160094011400b8502010c00880190125002645f800b001a00246c5802900750036007800d0016300c030800100ae22fc01e8035003600b414882830f5631a42ad8156801f0034007800b02b64d6401e801b2dea077428381d1017e1bf41bc400f801a002c0ad935925ca0292006c8bf0011002e00688bf001618e49e4800d117e003a006c8bf0019006e0f6801a806b07b40314005800a0272008c585002100ce3f6801080631474008402f81ce0042016c1ed29f500ae0f68ace804b0cb40084023a8be0042010c0052101007600282468033064c008400d80be) (ReplayFast.packedGroup 0 0x490012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39301 : (runProg 6 (evenMask 217) (s39301,get4 s39301 0) p39301).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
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
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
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
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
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
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [30] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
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
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 53] [30] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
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
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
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
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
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
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h52 h74 h76 h84 h86 h88 h102 h104 h106 h108
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u73 := (R u106 (R u76 (R u74 Z489 74) 76) 106)
  have u78 := (R u106 (R u76 (R u74 Z498 74) 76) 106)
  have u66 := (R u106 (R u76 (R u74 Z500 74) 76) 106)
  have u90 := (R u106 (R u76 (R u74 Z501 74) 76) 106)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s39301 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3769,Z6983,(R u1 Z3 1)⟩,⟨(R u88 Z1165 88),(R Z4764 u78 78),(R Z7707 u108 108),(R u88 Z1165 88)⟩,⟨(R u106 (R u74 Z2171 74) 106),(R Z5529 u90 90),(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R u63 Z3037 63),Z6278,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z239 65),Z4034,Z7228,(R u65 Z239 65)⟩,⟨Z1395,Z4892,(R Z7815 u52 52),Z1395⟩,⟨(R u106 Z2386 106),Z5701,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3215,(R Z6551 u108 108),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z630 15),Z4338,(R Z7350 u52 52),(R u15 Z630 15)⟩,⟨(R Z1627 u24 24),(R Z5155 u78 78),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2608 49),Z5858,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3325,(R Z6708 u52 52),Z3325,Z3325⟩⟩,⟨⟨(R (R (R Z914 u66 66) u84 84) u90 90),Z4530,Z7611,(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨Z1911,(R Z5276 u84 84),Z1911,Z1911⟩,⟨(R u127 Z2841 127),Z6071,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3591,Z6844,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3847,Z7001,(R u1 Z36 1)⟩,⟨Z1257,Z4800,Z7733,Z1257⟩,⟨Z2229,(R Z5549 u90 90),Z2229,Z2229⟩,⟨Z3094,Z6347,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z335 79),(R Z4142 u78 78),Z7249,(R u79 Z335 79)⟩,⟨Z1452,(R (R Z5070 u78 78) u84 84),Z1452,Z1452⟩,⟨(R Z2478 u40 40),Z5731,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3237 63),(R Z6584 u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4374 u90 90),(R Z7395 u52 52),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5208 u84 84) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2681,Z5962,Z2681,Z2681⟩,⟨Z3399,Z6752,Z3399,Z3399⟩⟩,⟨⟨(R Z967 u84 84),Z4574,(R Z7640 u52 52),(R Z967 u84 84)⟩,⟨(R u38 Z1942 38),(R Z5308 u84 84),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u104 Z2891 104),Z6098,(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3639,Z6879,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3877,(R Z7027 u108 108),(R u65 Z127 65)⟩,⟨Z1301,(R Z4821 u90 90),(R Z7759 u108 108),Z1301⟩,⟨Z2312,(R Z5584 u90 90),Z2312,Z2312⟩,⟨(R u63 Z3125 63),Z6454,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4186 u78 78),Z7271,(R u88 Z391 88)⟩,⟨Z1495,(R (R Z5104 u78 78) u90 90),Z1495,Z1495⟩,⟨(R u113 Z2529 113),Z5763,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3259 127),Z6621,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4424,Z7467,(R u79 Z752 79)⟩,⟨Z1796,(R (R Z5231 u84 84) u90 90),Z1796,Z1796⟩,⟨(R u49 Z2719 49),Z5995,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3493,Z6778,Z3493,Z3493⟩⟩,⟨⟨(R u86 Z1052 86),Z4676,(R Z7662 u108 108),(R u86 Z1052 86)⟩,⟨(R u104 Z2010 104),Z5439,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2921 49),Z6196,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3682,Z6915,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3990,(R Z7185 u52 52),(R u76 Z176 76)⟩,⟨Z1364,Z4855,(R (R Z7788 u52 52) u108 108),Z1364⟩,⟨Z2347,Z5641,Z2347,Z2347⟩,⟨Z3194,(R Z6514 u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4238 u84 84),Z7321,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1530,(R Z5134 u78 78),Z1530,Z1530⟩,⟨(R u49 Z2549 49),Z5788,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3292 127),(R (R Z6679 u52 52) u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4466,Z7584,(R u79 Z794 79)⟩,⟨Z1827,(R Z5256 u84 84),Z1827,Z1827⟩,⟨(R u86 Z2783 86),Z6035,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3542,(R Z6824 u108 108),Z3542,Z3542⟩⟩,⟨⟨(R u88 (R u86 Z1116 86) 88),Z4712,Z7687,(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5503,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z2978,(R Z6224 u52 52),Z2978,Z2978⟩,⟨Z3732,Z6961,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3810,Z6988,(R u1 Z7 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z4770 u84 84) u90 90),Z7719,(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u106 (R u74 Z2181 74) 106),(R Z5534 u90 90),(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,⟨(R u127 Z3051 127),Z6286,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z258,Z4042,(R Z7235 u52 52),Z258⟩,⟨Z1401,Z4896,(R Z7837 u52 52),Z1401⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5709,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3220,Z6556,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z660 79),Z4350,Z7354,(R u79 Z660 79)⟩,⟨(R Z1631 u24 24),(R Z5179 u78 78),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2621 113),Z5866,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3341,Z6715,Z3341,Z3341⟩⟩,⟨⟨Z924,Z4538,(R Z7626 u108 108),Z924⟩,⟨(R Z1918 u102 102),(R Z5290 u84 84),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2850 127),Z6080,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3613,(R Z6853 u52 52),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3859,Z7007,(R u1 Z42 1)⟩,⟨Z1274,Z4807,Z7739,Z1274⟩,⟨(R Z2240 u108 108),(R Z5564 u90 90),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3106,Z6411,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z344 79),(R Z4152 u78 78),(R Z7254 u52 52),(R u79 Z344 79)⟩,⟨Z1470,(R Z5089 u78 78),Z1470,Z1470⟩,⟨(R u104 Z2500 104),Z5741,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨(R u63 Z3247 63),(R Z6591 u52 52),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4392 u90 90),Z7413,(R u15 Z739 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5214 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2690,Z5968,Z2690,Z2690⟩,⟨Z3454,(R Z6759 u108 108),Z3454,Z3454⟩⟩,⟨⟨Z978,Z4584,Z7644,Z978⟩,⟨(R (R u38 Z1946 38) u40 40),(R Z5312 u84 84),(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨(R u104 Z2897 104),Z6171,(R u104 Z2897 104),(R u104 Z2897 104)⟩,⟨Z3645,Z6883,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z139,Z3881,(R Z7031 u52 52),Z139⟩,⟨Z1310,(R Z4825 u90 90),(R Z7763 u52 52),Z1310⟩,⟨Z2326,Z5598,Z2326,Z2326⟩,⟨(R u127 Z3151 127),(R Z6483 u52 52),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z4199 u84 84) u90 90),(R Z7286 u108 108),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1500,(R (R Z5110 u78 78) u90 90),Z1500,Z1500⟩,⟨(R u113 Z2533 113),Z5774,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3264,Z6627,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z757 79),Z4440,Z7568,(R u79 Z757 79)⟩,⟨Z1800,(R Z5236 u84 84),Z1800,Z1800⟩,⟨(R u113 Z2733 113),Z6008,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3500,Z6807,Z3500,Z3500⟩⟩,⟨⟨(R u86 Z1059 86),Z4686,Z7666,(R u86 Z1059 86)⟩,⟨(R u104 Z2062 104),Z5459,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u113 Z2940 113),Z6202,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3688,Z6921,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3998,Z7192,(R u1 Z200 1)⟩,⟨Z1371,Z4860,Z7792,Z1371⟩,⟨Z2352,Z5652,Z2352,Z2352⟩,⟨Z3198,(R Z6523 u52 52),Z3198,Z3198⟩⟩,⟨⟨(R u76 (R u74 Z593 74) 76),(R Z4246 u84 84),Z7330,(R u76 (R u74 Z593 74) 76)⟩,⟨Z1553,(R Z5138 u78 78),Z1553,Z1553⟩,⟨(R u113 Z2569 113),Z5826,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3296 127),(R Z6686 u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4476,Z7589,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1847,(R Z5262 u84 84),Z1847,Z1847⟩,⟨(R u86 Z2794 86),Z6050,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3559,Z6828,Z3559,Z3559⟩⟩,⟨⟨(R u86 Z1122 86),Z4720,(R Z7692 u108 108),(R u86 Z1122 86)⟩,⟨(R Z2104 u42 42),Z5507,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z2991 u42 42),Z6242,(R Z2991 u42 42),(R Z2991 u42 42)⟩,⟨Z3739,Z6970,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3827,Z6992,(R u1 Z16 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z4774 u84 84),(R Z7725 u108 108),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2191,(R Z5539 u90 90),Z2191,Z2191⟩,⟨(R u127 Z3062 127),Z6310,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z300,(R (R Z4122 u78 78) u84 84),Z7239,Z300⟩,⟨Z1409,(R (R Z5060 u78 78) u84 84),(R Z7844 u108 108),Z1409⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5714,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3224,Z6562,Z3224,Z3224⟩⟩,⟨⟨Z691,Z4358,Z7361,Z691⟩,⟨(R u88 Z1647 88),(R Z5183 u78 78),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2632 113),Z5870,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3357,Z6721,Z3357,Z3357⟩⟩,⟨⟨Z940,Z4546,(R Z7631 u52 52),Z940⟩,⟨Z1923,(R Z5300 u84 84),Z1923,Z1923⟩,⟨(R (R Z2880 u40 40) u52 52),Z6087,(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩,⟨Z3617,Z6859,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3863,Z7012,(R u1 Z91 1)⟩,⟨(R (R Z1286 u73 73) u90 90),Z4811,Z7744,(R (R Z1286 u73 73) u90 90)⟩,⟨Z2250,(R Z5575 u90 90),Z2250,Z2250⟩,⟨Z3115,(R Z6430 u108 108),Z3115,Z3115⟩⟩,⟨⟨Z354,(R Z4170 u78 78),Z7259,Z354⟩,⟨Z1480,(R Z5094 u78 78),Z1480,Z1480⟩,⟨(R u49 Z2514 49),Z5745,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3251 127),(R Z6610 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4406 u90 90),(R Z7441 u52 52),(R u79 Z744 79)⟩,⟨(R (R Z1761 u66 66) u102 102),(R Z5220 u84 84),(R (R Z1761 u66 66) u102 102),(R (R Z1761 u66 66) u102 102)⟩,⟨(R Z2697 u84 84),Z5980,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3460,Z6763,Z3460,Z3460⟩⟩,⟨⟨(R (R Z995 u24 24) u52 52),Z4634,(R Z7649 u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨Z1990,(R Z5421 u90 90),Z1990,Z1990⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6184,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,⟨Z3656,Z6906,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z154,Z3885,Z7036,Z154⟩,⟨Z1341,Z4836,Z7768,Z1341⟩,⟨Z2338,Z5605,Z2338,Z2338⟩,⟨(R u127 Z3162 127),Z6491,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4206 u84 84),(R Z7290 u52 52),(R u1 Z423 1)⟩,⟨Z1506,(R (R Z5114 u78 78) u90 90),Z1506,Z1506⟩,⟨(R u113 Z2537 113),Z5779,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3268 63),(R Z6662 u52 52),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4452,(R Z7573 u108 108),(R u15 Z762 15)⟩,⟨Z1812,(R Z5243 u84 84),Z1812,Z1812⟩,⟨(R u113 Z2744 113),(R Z6018 u52 52),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3517,Z6814,Z3517,Z3517⟩⟩,⟨⟨(R u88 (R u86 Z1103 86) 88),Z4693,(R (R Z7679 u52 52) u108 108),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R u104 Z2066 104),Z5469,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u113 Z2952 113),(R Z6214 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3703,Z6928,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4006,Z7217,(R u65 Z221 65)⟩,⟨Z1381,Z4865,Z7806,Z1381⟩,⟨(R u38 Z2362 38),Z5660,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3202,Z6536,Z3202,Z3202⟩⟩,⟨⟨(R u76 (R u74 Z603 74) 76),(R Z4314 u90 90),Z7335,(R u76 (R u74 Z603 74) 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5144 u78 78),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2573 113),Z5835,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3300 127),Z6695,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4500,(R Z7594 u52 52),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1854,(R Z5266 u84 84),Z1854,Z1854⟩,⟨(R u63 Z2808 63),Z6058,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3566,Z6833,Z3566,Z3566⟩⟩,⟨⟨Z1142,Z4728,Z7696,Z1142⟩,⟨(R u106 Z2110 106),(R Z5517 u90 90),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3002,Z6252,Z3002,Z3002⟩,⟨Z3758,Z6974,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3831,Z6997,(R u65 Z27 65)⟩,⟨Z1236,(R Z4781 u84 84),Z7729,Z1236⟩,⟨Z2198,(R Z5545 u90 90),Z2198,Z2198⟩,⟨Z3083,Z6328,Z3083,Z3083⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4134 u78 78) u90 90),(R Z7245 u52 52),(R u15 Z309 15)⟩,⟨(R u76 Z1430 76),(R (R Z5065 u78 78) u84 84),(R Z7849 u52 52),(R u76 Z1430 76)⟩,⟨Z2467,Z5727,Z2467,Z2467⟩,⟨Z3228,Z6567,Z3228,Z3228⟩⟩,⟨⟨Z695,Z4368,(R (R Z7389 u52 52) u108 108),Z695⟩,⟨Z1659,(R Z5188 u78 78),Z1659,Z1659⟩,⟨(R u113 Z2636 113),Z5902,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3393,(R Z6728 u52 52),Z3393,Z3393⟩⟩,⟨⟨Z963,Z4560,Z7635,Z963⟩,⟨(R u38 Z1932 38),(R Z5304 u84 84),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R (R (R Z2884 u24 24) u40 40) u52 52),(R Z6092 u52 52),(R (R (R Z2884 u24 24) u40 40) u52 52),(R (R (R Z2884 u24 24) u40 40) u52 52)⟩,⟨Z3632,(R (R Z6875 u52 52) u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3873,Z7023,(R u65 Z116 65)⟩,⟨Z1293,(R Z4815 u90 90),(R Z7754 u108 108),Z1293⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z5579 u90 90),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨(R Z3121 u108 108),Z6448,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4178 u78 78),(R Z7267 u108 108),(R (R Z378 u24 24) u40 40)⟩,⟨Z1491,(R Z5100 u78 78),Z1491,Z1491⟩,⟨(R u113 Z2525 113),Z5749,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3255 127),Z6615,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4414 u90 90),(R Z7450 u52 52),(R u79 Z748 79)⟩,⟨Z1787,(R (R Z5224 u84 84) u90 90),Z1787,Z1787⟩,⟨(R u49 Z2701 49),Z5990,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3467,(R Z6774 u108 108),Z3467,Z3467⟩⟩,⟨⟨(R Z1044 u22 22),Z4644,(R Z7655 u108 108),(R Z1044 u22 22)⟩,⟨(R u104 Z2004 104),(R Z5429 u90 90),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6190,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3670,Z6911,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z164,(R Z3978 u78 78),Z7178,Z164⟩,⟨Z1351,Z4849,Z7775,Z1351⟩,⟨Z2342,Z5615,Z2342,Z2342⟩,⟨(R u127 Z3166 127),Z6496,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z512,(R Z4216 u84 84),Z7296,Z512⟩,⟨Z1513,(R Z5125 u78 78),Z1513,Z1513⟩,⟨Z2541,Z5784,Z2541,Z2541⟩,⟨(R u63 Z3272 63),Z6672,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4458,Z7577,(R u79 (R u76 Z789 76) 79)⟩,⟨Z1817,(R Z5247 u84 84),Z1817,Z1817⟩,⟨(R u38 Z2765 38),Z6026,(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3524,Z6818,Z3524,Z3524⟩⟩,⟨⟨(R u86 Z1110 86),Z4700,Z7683,(R u86 Z1110 86)⟩,⟨(R u104 Z2076 104),Z5487,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u113 Z2958 113),Z6219,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3725,Z6934,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4020,Z7223,(R u65 Z232 65)⟩,⟨Z1390,Z4878,(R Z7810 u108 108),Z1390⟩,⟨(R Z2371 u42 42),Z5669,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3210,Z6545,Z3210,Z3210⟩⟩,⟨⟨Z618,Z4326,Z7341,Z618⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5151 u78 78),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2577 113),Z5854,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3319,(R Z6703 u52 52),Z3319,Z3319⟩⟩,⟨⟨(R Z886 u22 22),Z4512,(R Z7600 u108 108),(R Z886 u22 22)⟩,⟨(R Z1868 u108 108),(R Z5272 u84 84),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u63 Z2826 63),Z6064,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3577,Z6837,Z3577,Z3577⟩⟩,⟨⟨(R u88 Z1158 88),(R (R Z4754 u78 78) u90 90),(R Z7702 u52 52),(R u88 Z1158 88)⟩,⟨(R u106 Z2167 106),(R Z5521 u90 90),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R Z3013 u90 90),Z6260,(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨Z3762,(R Z6979 u52 52),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3771,Z6984,(R u1 Z4 1)⟩,⟨Z1181,(R Z4765 u78 78),(R Z7709 u52 52),Z1181⟩,⟨(R u106 (R u74 Z2172 74) 106),(R Z5530 u90 90),(R u106 (R u74 Z2172 74) 106),(R u106 (R u74 Z2172 74) 106)⟩,⟨(R u127 Z3045 127),Z6280,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z244,Z4036,Z7230,Z244⟩,⟨Z1396,Z4893,(R Z7816 u52 52),Z1396⟩,⟨(R (R Z2398 u78 78) u102 102),Z5704,(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨Z3216,(R Z6552 u108 108),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z634 15),Z4340,Z7351,(R u15 Z634 15)⟩,⟨(R Z1628 u24 24),(R Z5156 u78 78),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2609 49),Z5859,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3326,Z6711,Z3326,Z3326⟩⟩,⟨⟨Z917,Z4532,Z7622,Z917⟩,⟨Z1912,(R Z5286 u84 84),Z1912,Z1912⟩,⟨(R u127 Z2846 127),Z6072,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3593,(R Z6845 u52 52),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3848,Z7003,(R u1 Z38 1)⟩,⟨Z1259,Z4802,Z7735,Z1259⟩,⟨(R Z2236 u108 108),(R Z5550 u90 90),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3096 u52 52),Z6402,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4144 u78 78),Z7251,(R u79 Z340 79)⟩,⟨Z1454,(R (R Z5071 u78 78) u84 84),Z1454,Z1454⟩,⟨(R Z2479 u40 40),Z5738,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3238 63),Z6587,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4378 u90 90),(R Z7396 u52 52),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5210 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2684,Z5963,Z2684,Z2684⟩,⟨Z3405,Z6753,Z3405,Z3405⟩⟩,⟨⟨Z969,Z4576,Z7641,Z969⟩,⟨(R u38 Z1943 38),(R Z5309 u84 84),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u88 Z2892 88),Z6099,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3641,Z6880,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3878,(R (R Z7028 u52 52) u108 108),(R u65 Z128 65)⟩,⟨Z1303,(R Z4822 u90 90),(R (R Z7760 u52 52) u108 108),Z1303⟩,⟨Z2317,(R Z5585 u90 90),Z2317,Z2317⟩,⟨(R u63 Z3127 63),Z6455,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4188 u78 78),(R Z7283 u108 108),(R u104 Z392 104)⟩,⟨Z1496,(R (R Z5105 u78 78) u90 90),Z1496,Z1496⟩,⟨(R u113 Z2530 113),Z5764,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3260 127),Z6623,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4426,(R Z7483 u52 52),(R u79 Z753 79)⟩,⟨Z1797,(R (R Z5232 u84 84) u90 90),Z1797,Z1797⟩,⟨(R u113 Z2727 113),Z5996,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3495,Z6782,Z3495,Z3495⟩⟩,⟨⟨(R u86 Z1053 86),Z4678,Z7663,(R u86 Z1053 86)⟩,⟨(R u104 Z2013 104),Z5443,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u49 Z2927 49),Z6198,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3683,Z6916,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3992,Z7186,(R u76 Z185 76)⟩,⟨Z1366,Z4856,(R Z7789 u108 108),Z1366⟩,⟨Z2348,Z5647,Z2348,Z2348⟩,⟨Z3195,(R Z6515 u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z555 79),(R Z4240 u84 84),Z7322,(R u79 Z555 79)⟩,⟨(R u86 Z1535 86),(R Z5135 u78 78),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2550 49),Z5823,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3293 127),(R (R Z6680 u52 52) u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4468,(R Z7585 u52 52),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1833,(R Z5257 u84 84),Z1833,Z1833⟩,⟨(R u86 Z2788 86),Z6038,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3543,Z6825,Z3543,Z3543⟩⟩,⟨⟨(R u88 (R u86 Z1117 86) 88),Z4714,Z7688,(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u104 Z2081 104),Z5504,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R Z2986 u42 42),Z6230,(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3733,Z6962,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3813,(R Z6989 u52 52),(R u1 Z9 1)⟩,⟨(R u88 Z1216 88),(R Z4771 u84 84),(R Z7720 u52 52),(R u88 Z1216 88)⟩,⟨(R u106 (R u74 Z2182 74) 106),(R Z5536 u90 90),(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨(R u127 Z3056 127),Z6287,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u38 Z262 38),Z4044,Z7236,(R u38 Z262 38)⟩,⟨Z1403,Z4899,Z7838,Z1403⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5711,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3221,(R Z6558 u52 52),Z3221,Z3221⟩⟩,⟨⟨(R (R Z669 u73 73) u78 78),Z4352,Z7356,(R (R Z669 u73 73) u78 78)⟩,⟨(R u88 Z1643 88),(R Z5180 u78 78),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2622 113),Z5867,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3351,Z6718,Z3351,Z3351⟩⟩,⟨⟨Z926,Z4540,(R Z7627 u52 52),Z926⟩,⟨(R Z1919 u102 102),(R Z5291 u84 84),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2852 127),(R Z6082 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3614,Z6854,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3860,Z7008,(R u1 Z45 1)⟩,⟨(R (R Z1282 u73 73) u90 90),Z4808,Z7740,(R (R Z1282 u73 73) u90 90)⟩,⟨Z2241,(R Z5565 u90 90),Z2241,Z2241⟩,⟨Z3108,Z6412,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z346 79),(R Z4158 u78 78),Z7255,(R u79 Z346 79)⟩,⟨Z1471,(R Z5090 u78 78),Z1471,Z1471⟩,⟨(R Z2503 u108 108),Z5742,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3248 127),Z6595,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4398 u90 90),Z7423,(R u15 Z741 15)⟩,⟨Z1712,(R Z5217 u84 84),Z1712,Z1712⟩,⟨Z2694,Z5971,Z2694,Z2694⟩,⟨Z3455,Z6760,Z3455,Z3455⟩⟩,⟨⟨Z984,Z4588,Z7646,Z984⟩,⟨(R (R u38 Z1948 38) u40 40),(R Z5418 u90 90),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u88 Z2898 88),Z6172,(R u88 Z2898 88),(R u88 Z2898 88)⟩,⟨Z3647,Z6901,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z141,Z3882,Z7032,Z141⟩,⟨(R Z1311 u10 10),Z4827,Z7764,(R Z1311 u10 10)⟩,⟨Z2329,Z5600,Z2329,Z2329⟩,⟨(R u127 Z3152 127),(R Z6484 u52 52),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z4200 u84 84) u90 90),(R Z7287 u52 52),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1501,(R (R Z5111 u78 78) u90 90),Z1501,Z1501⟩,⟨(R u113 Z2534 113),Z5775,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3265 63),(R Z6654 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z758,Z4446,Z7569,Z758⟩,⟨Z1809,(R Z5237 u84 84),Z1809,Z1809⟩,⟨(R u113 Z2738 113),(R Z6011 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3505,Z6808,Z3505,Z3505⟩⟩,⟨⟨Z1063,Z4688,(R Z7675 u52 52),Z1063⟩,⟨(R u104 Z2063 104),Z5460,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u113 Z2943 113),Z6210,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3697,Z6922,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4000,(R Z7199 u52 52),(R u1 Z201 1)⟩,⟨Z1375,Z4862,(R Z7794 u52 52),Z1375⟩,⟨(R u38 Z2356 38),Z5653,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3199,(R Z6524 u52 52),Z3199,Z3199⟩⟩,⟨⟨(R u76 (R u74 Z594 74) 76),(R Z4248 u84 84),Z7331,(R u76 (R u74 Z594 74) 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5140 u78 78),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2570 113),Z5827,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3297 127),(R Z6688 u108 108),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4482,Z7591,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1848,(R Z5263 u84 84),Z1848,Z1848⟩,⟨(R u86 Z2797 86),Z6054,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3560,Z6829,Z3560,Z3560⟩⟩,⟨⟨(R u86 Z1127 86),Z4722,Z7693,(R u86 Z1127 86)⟩,⟨(R Z2105 u42 42),Z5508,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2992,Z6244,Z2992,Z2992⟩,⟨Z3741,Z6971,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3828,Z6993,(R u1 Z18 1)⟩,⟨(R u88 Z1228 88),(R Z4776 u84 84),(R Z7726 u108 108),(R u88 Z1228 88)⟩,⟨Z2192,(R Z5540 u90 90),Z2192,Z2192⟩,⟨(R u127 Z3063 127),Z6311,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4124 u78 78) u84 84),Z7240,(R u15 Z302 15)⟩,⟨Z1412,(R (R Z5061 u78 78) u84 84),(R Z7845 u108 108),Z1412⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5715,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3225,Z6563,Z3225,Z3225⟩⟩,⟨⟨(R Z692 u10 10),Z4362,Z7368,(R Z692 u10 10)⟩,⟨(R u88 Z1649 88),(R Z5184 u78 78),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2633 113),Z5871,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3359,Z6723,Z3359,Z3359⟩⟩,⟨⟨Z960,Z4548,Z7632,Z960⟩,⟨(R u38 Z1929 38),(R Z5301 u84 84),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R (R Z2881 u24 24) u52 52),Z6088,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,⟨Z3618,(R Z6860 u52 52),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3864,(R Z7013 u52 52),(R u1 Z92 1)⟩,⟨Z1289,Z4812,(R Z7745 u52 52),Z1289⟩,⟨Z2259,(R Z5576 u90 90),Z2259,Z2259⟩,⟨(R Z3118 u108 108),(R Z6432 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4172 u78 78),(R Z7260 u108 108),(R Z375 u40 40)⟩,⟨Z1481,(R Z5096 u78 78),Z1481,Z1481⟩,⟨(R u49 Z2515 49),Z5746,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3252 127),(R Z6611 u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4408 u90 90),Z7443,(R u79 Z745 79)⟩,⟨Z1765,(R Z5221 u84 84),Z1765,Z1765⟩,⟨(R Z2698 u84 84),Z5986,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3462,Z6766,Z3462,Z3462⟩⟩,⟨⟨(R (R Z996 u24 24) u52 52),Z4636,Z7650,(R (R Z996 u24 24) u52 52)⟩,⟨(R Z1998 u40 40),(R Z5423 u90 90),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u104 Z2902 104),Z6186,(R u104 Z2902 104),(R u104 Z2902 104)⟩,⟨Z3661,Z6907,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z160,Z3886,Z7175,Z160⟩,⟨Z1343,Z4838,(R Z7771 u108 108),Z1343⟩,⟨Z2339,Z5606,Z2339,Z2339⟩,⟨(R u127 Z3163 127),Z6492,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4210 u84 84),(R Z7291 u52 52),(R u1 Z424 1)⟩,⟨Z1507,(R Z5116 u78 78),Z1507,Z1507⟩,⟨(R u113 Z2538 113),Z5780,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3269 63),(R Z6663 u52 52),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4454,Z7574,(R u15 Z766 15)⟩,⟨Z1813,(R Z5244 u84 84),Z1813,Z1813⟩,⟨(R u113 Z2745 113),(R Z6019 u52 52),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3519,(R Z6815 u52 52),Z3519,Z3519⟩⟩,⟨⟨(R u88 (R u86 Z1104 86) 88),Z4694,(R Z7680 u108 108),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u104 Z2073 104),Z5470,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u113 Z2953 113),(R Z6215 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3704,(R Z6929 u52 52),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4008,Z7218,(R u65 Z225 65)⟩,⟨Z1382,Z4866,Z7807,Z1382⟩,⟨(R u38 Z2363 38),Z5661,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3203,Z6538,Z3203,Z3203⟩⟩,⟨⟨(R u76 (R u74 Z605 74) 76),(R Z4316 u90 90),(R Z7338 u108 108),(R u76 (R u74 Z605 74) 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5145 u78 78),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2574 113),Z5836,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3316,Z6696,Z3316,Z3316⟩⟩,⟨⟨Z864,Z4502,Z7595,Z864⟩,⟨(R u104 Z1856 104),(R Z5267 u84 84),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u63 Z2811 63),Z6059,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3572,(R Z6834 u108 108),Z3572,Z3572⟩⟩,⟨⟨(R Z1153 u24 24),Z4732,Z7697,(R Z1153 u24 24)⟩,⟨(R u106 Z2112 106),(R Z5518 u90 90),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u106 Z3003 106),Z6254,(R u106 Z3003 106),(R u106 Z3003 106)⟩,⟨Z3759,Z6976,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3832,(R Z6998 u52 52),(R u65 Z29 65)⟩,⟨Z1247,(R Z4782 u84 84),(R Z7730 u52 52),Z1247⟩,⟨Z2212,(R Z5546 u90 90),Z2212,Z2212⟩,⟨Z3087,(R Z6330 u108 108),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4136 u78 78) u90 90),Z7246,(R u15 Z320 15)⟩,⟨(R u76 Z1439 76),(R (R Z5067 u78 78) u84 84),(R Z7850 u52 52),(R u76 Z1439 76)⟩,⟨(R Z2475 u40 40),Z5728,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3229,Z6568,Z3229,Z3229⟩⟩,⟨⟨(R Z696 u10 10),(R Z4370 u90 90),(R Z7390 u108 108),(R Z696 u10 10)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5189 u78 78),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2645,Z5915,Z2645,Z2645⟩,⟨Z3394,Z6729,Z3394,Z3394⟩⟩,⟨⟨(R Z964 u84 84),Z4566,Z7637,(R Z964 u84 84)⟩,⟨(R u38 Z1933 38),(R Z5305 u84 84),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R (R (R Z2885 u24 24) u40 40) u52 52),Z6094,(R (R (R Z2885 u24 24) u40 40) u52 52),(R (R (R Z2885 u24 24) u40 40) u52 52)⟩,⟨Z3633,(R Z6876 u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3874,(R Z7024 u52 52),(R u65 Z117 65)⟩,⟨Z1295,(R Z4816 u90 90),(R Z7756 u52 52),Z1295⟩,⟨(R (R Z2268 u12 12) u42 42),(R Z5581 u90 90),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨(R Z3122 u108 108),Z6450,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4180 u78 78),Z7268,(R (R Z379 u24 24) u40 40)⟩,⟨Z1492,(R Z5101 u78 78),Z1492,Z1492⟩,⟨(R u113 Z2526 113),Z5750,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3256 127),Z6616,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4416 u90 90),Z7451,(R u79 Z749 79)⟩,⟨Z1788,(R (R Z5225 u84 84) u90 90),Z1788,Z1788⟩,⟨(R u49 Z2706 49),Z5991,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3488,Z6775,Z3488,Z3488⟩⟩,⟨⟨(R Z1046 u22 22),Z4646,(R Z7657 u52 52),(R Z1046 u22 22)⟩,⟨(R u104 Z2006 104),(R Z5430 u90 90),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2912,Z6192,Z2912,Z2912⟩,⟨Z3672,(R Z6912 u108 108),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z3980 u78 78),Z7182,(R Z165 u12 12)⟩,⟨Z1357,Z4851,(R Z7782 u108 108),Z1357⟩,⟨Z2343,Z5616,Z2343,Z2343⟩,⟨Z3175,Z6499,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z531 15),(R Z4224 u84 84),Z7297,(R u15 Z531 15)⟩,⟨Z1516,(R Z5127 u78 78),Z1516,Z1516⟩,⟨(R u49 Z2546 49),Z5785,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3273 63),(R Z6674 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4460,Z7578,(R u79 (R u76 Z790 76) 79)⟩,⟨Z1818,(R Z5248 u84 84),Z1818,Z1818⟩,⟨(R u38 Z2767 38),Z6027,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3525,Z6819,Z3525,Z3525⟩⟩,⟨⟨(R u88 (R u86 Z1113 86) 88),Z4704,Z7684,(R u88 (R u86 Z1113 86) 88)⟩,⟨(R u104 (R Z2077 u102 102) 104),Z5495,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨Z2961,Z6220,Z2961,Z2961⟩,⟨Z3726,Z6935,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4028,(R Z7224 u52 52),(R u65 Z233 65)⟩,⟨Z1392,Z4889,(R Z7811 u108 108),Z1392⟩,⟨(R u106 Z2375 106),Z5670,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3211,Z6546,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z619 15),Z4328,Z7342,(R u15 Z619 15)⟩,⟨Z1606,(R Z5152 u78 78),Z1606,Z1606⟩,⟨Z2593,Z5855,Z2593,Z2593⟩,⟨Z3320,(R Z6704 u52 52),Z3320,Z3320⟩⟩,⟨⟨(R Z887 u22 22),Z4516,(R Z7602 u52 52),(R Z887 u22 22)⟩,⟨Z1871,(R Z5273 u84 84),Z1871,Z1871⟩,⟨(R u127 Z2834 127),Z6065,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3578,Z6838,Z3578,Z3578⟩⟩,⟨⟨(R u88 Z1159 88),(R Z4757 u78 78),Z7703,(R u88 Z1159 88)⟩,⟨(R u106 Z2168 106),(R Z5522 u90 90),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3018,Z6272,Z3018,Z3018⟩,⟨Z3763,Z6980,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3773,Z6986,(R u1 Z5 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z4767 u78 78),Z7710,(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u106 Z2179 106),(R Z5531 u90 90),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3049 127),(R Z6282 u52 52),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z247,Z4038,(R Z7233 u108 108),Z247⟩,⟨Z1398,Z4894,Z7817,Z1398⟩,⟨Z2401,Z5706,Z2401,Z2401⟩,⟨Z3217,Z6554,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z658 79),Z4346,Z7352,(R u79 Z658 79)⟩,⟨Z1629,(R Z5171 u78 78),Z1629,Z1629⟩,⟨(R u49 Z2610 49),Z5860,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3328,Z6712,Z3328,Z3328⟩⟩,⟨⟨Z922,Z4534,(R Z7623 u108 108),Z922⟩,⟨Z1913,(R Z5287 u84 84),Z1913,Z1913⟩,⟨(R u127 Z2847 127),Z6078,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3594,Z6846,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3849,Z7005,(R u1 Z39 1)⟩,⟨Z1260,Z4803,Z7737,Z1260⟩,⟨(R Z2237 u108 108),(R Z5562 u90 90),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3099,Z6408,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z341 79),(R Z4146 u78 78),(R Z7252 u108 108),(R u79 Z341 79)⟩,⟨Z1464,(R (R Z5072 u78 78) u84 84),Z1464,Z1464⟩,⟨(R u104 Z2494 104),Z5739,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3240 63),Z6588,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4380 u90 90),Z7397,(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5211 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2685,Z5964,Z2685,Z2685⟩,⟨Z3451,Z6754,Z3451,Z3451⟩⟩,⟨⟨Z972,Z4580,Z7642,Z972⟩,⟨(R u38 Z1944 38),(R Z5310 u84 84),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6100,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3642,(R Z6881 u52 52),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3879,(R Z7029 u108 108),(R u65 Z129 65)⟩,⟨Z1306,(R Z4823 u90 90),(R Z7761 u108 108),Z1306⟩,⟨Z2318,(R Z5586 u90 90),Z2318,Z2318⟩,⟨(R u63 Z3128 63),Z6456,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4194 u84 84),(R (R Z7284 u52 52) u108 108),(R u104 Z394 104)⟩,⟨Z1497,(R (R Z5107 u78 78) u90 90),Z1497,Z1497⟩,⟨(R u113 Z2531 113),Z5766,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3261 127),Z6624,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4428,Z7485,(R u79 Z754 79)⟩,⟨Z1798,(R (R Z5233 u84 84) u90 90),Z1798,Z1798⟩,⟨(R u113 Z2731 113),Z5999,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3496,(R Z6790 u52 52),Z3496,Z3496⟩⟩,⟨⟨(R u86 Z1057 86),Z4680,(R Z7664 u52 52),(R u86 Z1057 86)⟩,⟨Z2029,Z5450,Z2029,Z2029⟩,⟨(R u49 Z2930 49),Z6199,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3684,Z6919,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R Z3994 u90 90),Z7187,(R (R Z190 u66 66) u84 84)⟩,⟨Z1369,Z4857,(R Z7790 u108 108),Z1369⟩,⟨(R u38 Z2350 38),Z5650,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3196,(R Z6516 u108 108),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z556 79),(R Z4242 u84 84),(R Z7327 u108 108),(R u79 Z556 79)⟩,⟨(R u86 Z1541 86),(R Z5136 u78 78),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2551 49),Z5824,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3294 127),(R Z6682 u108 108),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4470,Z7587,(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1843 u40 40) u52 52),(R Z5258 u84 84),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨Z2790,Z6040,Z2790,Z2790⟩,⟨Z3553,(R Z6826 u52 52),Z3553,Z3553⟩⟩,⟨⟨(R u88 (R u86 Z1118 86) 88),Z4716,Z7689,(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u104 (R Z2082 u102 102) 104),Z5505,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R Z2989 u42 42),Z6231,(R Z2989 u42 42),(R Z2989 u42 42)⟩,⟨Z3735,(R Z6968 u52 52),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3823,Z6990,(R u1 Z11 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z4772 u84 84),(R Z7723 u108 108),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z5537 u90 90),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u127 Z3057 127),Z6290,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z268 u22 22),Z4046,Z7237,(R Z268 u22 22)⟩,⟨Z1405,(R (R Z5058 u78 78) u84 84),(R Z7840 u52 52),Z1405⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5712,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3222,(R Z6559 u52 52),Z3222,Z3222⟩⟩,⟨⟨Z679,Z4354,(R Z7359 u52 52),Z679⟩,⟨Z1645,(R Z5181 u78 78),Z1645,Z1645⟩,⟨(R u113 Z2623 113),Z5868,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3352,Z6719,Z3352,Z3352⟩⟩,⟨⟨Z934,Z4542,Z7629,Z934⟩,⟨(R Z1920 u102 102),(R Z5298 u84 84),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2855,(R Z6083 u108 108),Z2855,Z2855⟩,⟨Z3615,Z6855,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z88,Z3861,Z7010,Z88⟩,⟨(R Z1283 u90 90),Z4809,Z7742,(R Z1283 u90 90)⟩,⟨Z2247,(R Z5572 u90 90),Z2247,Z2247⟩,⟨Z3110,Z6416,Z3110,Z3110⟩⟩,⟨⟨Z349,(R Z4160 u78 78),Z7256,Z349⟩,⟨Z1478,(R Z5091 u78 78),Z1478,Z1478⟩,⟨(R u49 Z2509 49),Z5743,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3249 127),Z6599,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4400 u90 90),Z7426,(R u79 Z742 79)⟩,⟨(R Z1736 u42 42),(R Z5218 u84 84),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2695 u84 84),Z5978,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3456,(R Z6761 u52 52),Z3456,Z3456⟩⟩,⟨⟨(R (R Z992 u24 24) u52 52),Z4628,(R Z7647 u108 108),(R (R Z992 u24 24) u52 52)⟩,⟨Z1977,(R Z5419 u90 90),Z1977,Z1977⟩,⟨(R u104 Z2899 104),Z6174,(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3649,Z6904,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z147,Z3883,(R Z7034 u52 52),Z147⟩,⟨(R Z1313 u10 10),Z4828,(R Z7766 u52 52),(R Z1313 u10 10)⟩,⟨Z2330,Z5603,Z2330,Z2330⟩,⟨(R u127 Z3153 127),Z6486,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4202 u84 84),Z7288,(R u1 Z420 1)⟩,⟨Z1503,(R (R Z5112 u78 78) u90 90),Z1503,Z1503⟩,⟨(R u113 Z2535 113),Z5776,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3266 63),(R Z6655 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4448,Z7570,(R u15 Z760 15)⟩,⟨Z1810,(R Z5241 u84 84),Z1810,Z1810⟩,⟨(R u113 Z2739 113),(R Z6012 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3506,Z6809,Z3506,Z3506⟩⟩,⟨⟨Z1065,Z4690,Z7676,Z1065⟩,⟨(R u104 Z2064 104),Z5462,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u113 Z2946 113),Z6211,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3699,Z6924,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4002,Z7215,(R u1 Z211 1)⟩,⟨Z1376,Z4863,(R Z7795 u52 52),Z1376⟩,⟨(R u38 Z2357 38),Z5658,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3200,Z6532,Z3200,Z3200⟩⟩,⟨⟨(R u76 Z599 76),(R Z4250 u84 84),Z7332,(R u76 Z599 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5142 u78 78),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2571 113),Z5828,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3298 127),(R Z6691 u52 52),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4492,(R Z7592 u108 108),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z1850 104),(R Z5264 u84 84),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2800 u102 102),Z6055,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3563,Z6830,Z3563,Z3563⟩⟩,⟨⟨Z1129,Z4724,(R Z7694 u52 52),Z1129⟩,⟨(R Z2107 u42 42),(R Z5509 u90 90),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u106 Z2994 106),Z6246,(R u106 Z2994 106),(R u106 Z2994 106)⟩,⟨Z3749,Z6972,Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3829,Z6995,(R u65 Z24 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4779 u84 84),(R Z7727 u52 52),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2193,(R Z5541 u90 90),Z2193,Z2193⟩,⟨Z3068,Z6312,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z305 15),(R Z4130 u78 78),(R Z7243 u108 108),(R u15 Z305 15)⟩,⟨(R u76 Z1426 76),(R (R Z5062 u78 78) u84 84),(R (R Z7846 u52 52) u108 108),(R u76 Z1426 76)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5716,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3226,Z6564,Z3226,Z3226⟩⟩,⟨⟨(R Z693 u10 10),Z4364,(R Z7374 u52 52),(R Z693 u10 10)⟩,⟨(R u88 Z1650 88),(R Z5185 u78 78),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2634 113),Z5872,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3375,(R Z6726 u108 108),Z3375,Z3375⟩⟩,⟨⟨Z961,Z4550,Z7633,Z961⟩,⟨(R u38 Z1930 38),(R Z5302 u84 84),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R (R (R Z2882 u24 24) u40 40) u52 52),(R Z6090 u52 52),(R (R (R Z2882 u24 24) u40 40) u52 52),(R (R (R Z2882 u24 24) u40 40) u52 52)⟩,⟨Z3619,Z6861,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3866,Z7014,(R u1 Z104 1)⟩,⟨Z1290,(R Z4813 u90 90),Z7746,Z1290⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z5577 u90 90),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3119,(R Z6438 u52 52),Z3119,Z3119⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4174 u78 78),(R Z7262 u52 52),(R (R Z376 u24 24) u40 40)⟩,⟨Z1483,(R Z5098 u78 78),Z1483,Z1483⟩,⟨(R u49 Z2518 49),Z5747,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3253 127),(R Z6612 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4410 u90 90),Z7444,(R u79 Z746 79)⟩,⟨Z1770,(R (R Z5222 u84 84) u90 90),Z1770,Z1770⟩,⟨(R Z2699 u84 84),Z5987,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3464,Z6768,Z3464,Z3464⟩⟩,⟨⟨Z1023,Z4638,Z7651,Z1023⟩,⟨(R Z2001 u40 40),(R Z5427 u90 90),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u88 Z2903 88),Z6187,(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3665,Z6908,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3942,Z7176,(R Z162 u12 12)⟩,⟨Z1349,Z4839,(R Z7773 u52 52),Z1349⟩,⟨Z2340,Z5607,Z2340,Z2340⟩,⟨(R u127 Z3164 127),Z6494,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4212 u84 84),Z7292,(R u1 Z426 1)⟩,⟨Z1510,(R Z5117 u78 78),Z1510,Z1510⟩,⟨(R u113 Z2539 113),Z5782,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3270 63),(R Z6664 u52 52),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4455,(R Z7575 u52 52),(R u15 Z767 15)⟩,⟨Z1814,(R Z5245 u84 84),Z1814,Z1814⟩,⟨Z2750,(R Z6020 u52 52),Z2750,Z2750⟩,⟨Z3521,Z6816,Z3521,Z3521⟩⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),Z4696,(R Z7681 u108 108),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u104 Z2074 104),Z5472,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u113 Z2955 113),(R Z6216 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3706,Z6930,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4012,Z7221,(R u65 Z226 65)⟩,⟨Z1388,Z4867,(R Z7808 u108 108),Z1388⟩,⟨Z2364,Z5662,Z2364,Z2364⟩,⟨Z3208,Z6539,Z3208,Z3208⟩⟩,⟨⟨(R u76 Z608 76),Z4318,Z7339,(R u76 Z608 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5146 u78 78),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2575 113),Z5837,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3317,Z6700,Z3317,Z3317⟩⟩,⟨⟨Z879,Z4504,Z7596,Z879⟩,⟨(R u104 Z1857 104),(R Z5269 u84 84),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u63 Z2814 63),Z6062,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3574,Z6835,Z3574,Z3574⟩⟩,⟨⟨(R Z1154 u24 24),(R (R Z4751 u78 78) u84 84),(R Z7700 u108 108),(R Z1154 u24 24)⟩,⟨(R u106 Z2115 106),(R Z5519 u90 90),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u106 Z3005 106),Z6255,(R u106 Z3005 106),(R u106 Z3005 106)⟩,⟨Z3760,(R Z6977 u108 108),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3842,Z6999,(R u65 Z30 65)⟩,⟨Z1254,(R Z4783 u84 84),(R Z7731 u52 52),Z1254⟩,⟨Z2214,(R Z5547 u90 90),Z2214,Z2214⟩,⟨(R Z3092 u52 52),(R Z6332 u108 108),(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4138 u78 78),Z7247,(R u79 Z328 79)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5068 u78 78) u84 84),(R Z7852 u52 52),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2476 u40 40),Z5729,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3232 63),Z6579,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z697 u10 10),(R Z4371 u90 90),(R Z7392 u52 52),(R Z697 u10 10)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5191 u78 78),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2678,Z5954,Z2678,Z2678⟩,⟨Z3395,Z6748,Z3395,Z3395⟩⟩,⟨⟨(R Z965 u84 84),Z4568,(R Z7638 u108 108),(R Z965 u84 84)⟩,⟨(R u38 Z1934 38),(R Z5306 u84 84),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2886,Z6095,Z2886,Z2886⟩,⟨Z3635,(R Z6877 u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3875,Z7025,(R u65 Z118 65)⟩,⟨Z1297,(R Z4818 u90 90),Z7757,Z1297⟩,⟨Z2295,(R Z5582 u90 90),Z2295,Z2295⟩,⟨(R Z3123 u108 108),Z6451,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4182 u78 78),(R Z7269 u52 52),(R u104 Z386 104)⟩,⟨Z1493,(R (R Z5102 u78 78) u90 90),Z1493,Z1493⟩,⟨(R u113 Z2527 113),Z5751,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3257 127),(R Z6618 u52 52),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4420 u90 90),Z7452,(R u79 Z750 79)⟩,⟨Z1789,(R (R Z5229 u84 84) u90 90),Z1789,Z1789⟩,⟨(R u49 Z2707 49),Z5992,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3489,(R Z6776 u52 52),Z3489,Z3489⟩⟩,⟨⟨(R Z1048 u22 22),Z4648,Z7658,(R Z1048 u22 22)⟩,⟨(R u104 Z2007 104),Z5431,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2914 49),Z6194,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3677,Z6913,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z3982 u84 84),(R Z7183 u108 108),(R Z167 u12 12)⟩,⟨Z1361,Z4853,Z7786,Z1361⟩,⟨Z2344,Z5631,Z2344,Z2344⟩,⟨Z3177,Z6503,Z3177,Z3177⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4230 u84 84),(R Z7304 u52 52),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1519,(R Z5128 u78 78),Z1519,Z1519⟩,⟨(R u49 Z2547 49),Z5786,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3274 63),(R Z6675 u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4462,Z7580,(R u79 (R u76 Z791 76) 79)⟩,⟨Z1820,(R Z5254 u84 84),Z1820,Z1820⟩,⟨(R Z2775 u22 22),Z6028,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3536,Z6820,Z3536,Z3536⟩⟩,⟨⟨(R u88 (R u86 Z1114 86) 88),Z4708,(R Z7685 u52 52),(R u88 (R u86 Z1114 86) 88)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z5497,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z2965,(R Z6222 u52 52),Z2965,Z2965⟩,⟨Z3729,Z6959,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4030,Z7226,(R u65 Z237 65)⟩,⟨Z1393,Z4890,(R Z7812 u52 52),Z1393⟩,⟨Z2377,Z5671,Z2377,Z2377⟩,⟨Z3213,Z6547,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z621 15),Z4330,Z7343,(R u15 Z621 15)⟩,⟨Z1618,(R Z5153 u78 78),Z1618,Z1618⟩,⟨Z2594,Z5856,Z2594,Z2594⟩,⟨Z3322,(R Z6706 u52 52),Z3322,Z3322⟩⟩,⟨⟨Z888,Z4522,Z7604,Z888⟩,⟨(R u38 Z1873 38),(R Z5274 u84 84),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2837 127),Z6067,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3579,Z6840,Z3579,Z3579⟩⟩,⟨⟨(R u88 Z1161 88),(R Z4758 u78 78),Z7704,(R u88 Z1161 88)⟩,⟨(R u106 (R u74 Z2169 74) 106),(R Z5526 u90 90),(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨(R u63 Z3024 63),(R Z6275 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3764,Z6981,Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3784,(R Z6987 u108 108),(R u1 Z6 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z4769 u84 84),Z7711,(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u106 (R u74 Z2180 74) 106),(R Z5532 u90 90),(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨(R u127 Z3050 127),(R Z6284 u52 52),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z249,Z4040,Z7234,Z249⟩,⟨Z1399,Z4895,(R Z7836 u108 108),Z1399⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5707,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3219,Z6555,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z659 79),Z4348,Z7353,(R u79 Z659 79)⟩,⟨(R Z1630 u24 24),(R Z5178 u78 78),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2619 u52 52),Z5865,(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3331,Z6714,Z3331,Z3331⟩⟩,⟨⟨Z923,Z4536,(R (R Z7624 u52 52) u108 108),Z923⟩,⟨Z1917,(R Z5288 u84 84),Z1917,Z1917⟩,⟨(R u127 Z2849 127),Z6079,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3595,Z6847,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R Z7006 u52 52),(R u1 Z41 1)⟩,⟨Z1261,Z4805,(R Z7738 u52 52),Z1261⟩,⟨(R Z2238 u108 108),(R Z5563 u90 90),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3101,Z6410,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z343 79),(R Z4148 u78 78),Z7253,(R u79 Z343 79)⟩,⟨Z1465,(R (R Z5088 u78 78) u90 90),Z1465,Z1465⟩,⟨(R u104 Z2495 104),Z5740,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3241 63),(R Z6590 u52 52),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4384 u90 90),Z7412,(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5212 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2687,Z5966,Z2687,Z2687⟩,⟨Z3452,Z6755,Z3452,Z3452⟩⟩,⟨⟨Z973,Z4582,Z7643,Z973⟩,⟨(R (R u38 Z1945 38) u40 40),(R Z5311 u84 84),(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨Z2896,Z6170,Z2896,Z2896⟩,⟨Z3644,(R Z6882 u52 52),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3880,(R Z7030 u108 108),(R u65 Z130 65)⟩,⟨(R Z1309 u10 10),(R Z4824 u90 90),(R Z7762 u108 108),(R Z1309 u10 10)⟩,⟨Z2319,Z5587,Z2319,Z2319⟩,⟨(R u63 Z3140 63),(R Z6482 u52 52),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z4198 u84 84) u90 90),(R Z7285 u108 108),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1499,(R (R Z5109 u78 78) u90 90),Z1499,Z1499⟩,⟨(R u113 Z2532 113),Z5767,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3263 127),Z6626,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4432,Z7567,(R u79 Z755 79)⟩,⟨Z1799,(R (R Z5234 u84 84) u90 90),Z1799,Z1799⟩,⟨(R u113 Z2732 113),Z6007,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3498,Z6806,Z3498,Z3498⟩⟩,⟨⟨(R u86 Z1058 86),Z4684,Z7665,(R u86 Z1058 86)⟩,⟨(R u104 Z2061 104),Z5454,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u49 Z2932 49),Z6200,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3686,Z6920,Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z194,(R Z3996 u90 90),Z7191,Z194⟩,⟨Z1370,Z4858,(R Z7791 u52 52),Z1370⟩,⟨Z2351,Z5651,Z2351,Z2351⟩,⟨Z3197,(R Z6522 u52 52),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z557 79),(R Z4244 u84 84),(R Z7329 u52 52),(R u79 Z557 79)⟩,⟨(R (R Z1549 u78 78) u90 90),(R Z5137 u78 78),(R (R Z1549 u78 78) u90 90),(R (R Z1549 u78 78) u90 90)⟩,⟨(R u113 Z2568 113),Z5825,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3295 127),(R Z6683 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4472,Z7588,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z1845 104),(R Z5260 u84 84),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u86 Z2792 86),Z6043,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3557,Z6827,Z3557,Z3557⟩⟩,⟨⟨(R u86 Z1120 86),Z4718,Z7691,(R u86 Z1120 86)⟩,⟨Z2083,Z5506,Z2083,Z2083⟩,⟨(R Z2990 u42 42),Z6232,(R Z2990 u42 42),(R Z2990 u42 42)⟩,⟨Z3738,Z6969,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3826,Z6991,(R u1 Z12 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z4773 u84 84),(R (R Z7724 u52 52) u108 108),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2189,(R Z5538 u90 90),Z2189,Z2189⟩,⟨(R u127 Z3061 127),Z6292,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R (R Z295 u66 66) u78 78) u102 102),Z4048,Z7238,(R (R (R Z295 u66 66) u78 78) u102 102)⟩,⟨Z1407,(R (R (R Z5059 u78 78) u84 84) u90 90),(R (R Z7843 u52 52) u108 108),Z1407⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5713,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3223,(R Z6560 u52 52),Z3223,Z3223⟩⟩,⟨⟨Z685,Z4356,Z7360,Z685⟩,⟨(R u88 Z1646 88),(R Z5182 u78 78),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2624 113),Z5869,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3355,Z6720,Z3355,Z3355⟩⟩,⟨⟨Z938,Z4544,(R Z7630 u52 52),Z938⟩,⟨(R Z1922 u102 102),(R Z5299 u84 84),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2859,Z6086,Z2859,Z2859⟩,⟨Z3616,(R Z6858 u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3862,(R Z7011 u108 108),(R u1 Z89 1)⟩,⟨(R (R Z1285 u73 73) u90 90),Z4810,(R Z7743 u108 108),(R (R Z1285 u73 73) u90 90)⟩,⟨Z2248,(R Z5573 u90 90),Z2248,Z2248⟩,⟨Z3112,Z6428,Z3112,Z3112⟩⟩,⟨⟨Z353,(R Z4168 u78 78),Z7257,Z353⟩,⟨Z1479,(R Z5092 u78 78),Z1479,Z1479⟩,⟨(R u49 Z2511 49),Z5744,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3250 127),Z6600,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4404 u90 90),(R Z7431 u52 52),(R u79 Z743 79)⟩,⟨(R u106 Z1752 106),(R Z5219 u84 84),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2696 u84 84),Z5979,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3458,Z6762,Z3458,Z3458⟩⟩,⟨⟨(R (R Z993 u24 24) u52 52),Z4630,Z7648,(R (R Z993 u24 24) u52 52)⟩,⟨Z1989,(R Z5420 u90 90),Z1989,Z1989⟩,⟨(R u88 Z2900 88),Z6182,(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3651,Z6905,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z153,Z3884,(R Z7035 u52 52),Z153⟩,⟨(R Z1314 u10 10),Z4833,(R Z7767 u52 52),(R Z1314 u10 10)⟩,⟨Z2331,Z5604,Z2331,Z2331⟩,⟨(R u127 Z3154 127),Z6488,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4204 u84 84),Z7289,(R u1 Z421 1)⟩,⟨Z1504,(R (R Z5113 u78 78) u90 90),Z1504,Z1504⟩,⟨(R u113 Z2536 113),Z5778,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3267 63),Z6659,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4450,Z7572,(R u15 Z761 15)⟩,⟨Z1811,(R Z5242 u84 84),Z1811,Z1811⟩,⟨(R u113 Z2743 113),Z6016,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3510,(R Z6813 u108 108),Z3510,Z3510⟩⟩,⟨⟨Z1075,Z4692,(R Z7678 u108 108),Z1075⟩,⟨(R u104 Z2065 104),Z5463,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u113 Z2947 113),Z6212,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3701,(R Z6927 u108 108),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4004,Z7216,(R u1 Z213 1)⟩,⟨Z1377,Z4864,(R Z7805 u52 52),Z1377⟩,⟨Z2358,Z5659,Z2358,Z2358⟩,⟨Z3201,Z6535,Z3201,Z3201⟩⟩,⟨⟨(R u76 (R u74 Z602 74) 76),(R Z4252 u84 84),Z7333,(R u76 (R u74 Z602 74) 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5143 u78 78),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2572 113),Z5830,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3299 127),(R Z6692 u52 52),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4498,Z7593,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z1851 104),(R Z5265 u84 84),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2806,Z6056,Z2806,Z2806⟩,⟨Z3564,Z6831,Z3564,Z3564⟩⟩,⟨⟨Z1141,Z4726,Z7695,Z1141⟩,⟨(R Z2108 u42 42),(R Z5510 u90 90),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u106 Z2997 106),Z6250,(R u106 Z2997 106),(R u106 Z2997 106)⟩,⟨Z3756,Z6973,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,(R Z6996 u108 108),(R u65 Z26 65)⟩,⟨Z1235,(R Z4780 u84 84),Z7728,Z1235⟩,⟨Z2197,(R Z5543 u90 90),Z2197,Z2197⟩,⟨Z3071,Z6316,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z308 15),(R Z4132 u78 78),Z7244,(R u15 Z308 15)⟩,⟨Z1427,(R (R Z5063 u78 78) u84 84),(R (R Z7847 u52 52) u108 108),Z1427⟩,⟨Z2454,Z5726,Z2454,Z2454⟩,⟨Z3227,Z6566,Z3227,Z3227⟩⟩,⟨⟨(R Z694 u10 10),Z4366,Z7375,(R Z694 u10 10)⟩,⟨Z1655,(R Z5186 u78 78),Z1655,Z1655⟩,⟨(R u113 Z2635 113),Z5886,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3392,Z6727,Z3392,Z3392⟩⟩,⟨⟨Z962,Z4552,Z7634,Z962⟩,⟨(R u38 Z1931 38),(R Z5303 u84 84),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6091 u52 52),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3620,(R Z6874 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3868,Z7015,(R u65 Z115 65)⟩,⟨Z1292,(R Z4814 u90 90),Z7747,Z1292⟩,⟨(R (R Z2265 u12 12) u42 42),(R Z5578 u90 90),(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨(R Z3120 u108 108),Z6446,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4176 u78 78),Z7266,(R (R Z377 u24 24) u40 40)⟩,⟨Z1490,(R Z5099 u78 78),Z1490,Z1490⟩,⟨(R u49 Z2524 49),Z5748,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3254 127),Z6614,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4412 u90 90),(R Z7448 u108 108),(R u79 Z747 79)⟩,⟨Z1786,(R (R Z5223 u84 84) u90 90),Z1786,Z1786⟩,⟨Z2700,Z5988,Z2700,Z2700⟩,⟨Z3465,Z6769,Z3465,Z3465⟩⟩,⟨⟨Z1038,Z4642,Z7652,Z1038⟩,⟨(R Z2002 u40 40),(R Z5428 u90 90),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6188,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3666,Z6909,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3963,Z7177,(R Z163 u12 12)⟩,⟨Z1350,Z4844,Z7774,Z1350⟩,⟨Z2341,Z5613,Z2341,Z2341⟩,⟨(R u127 Z3165 127),Z6495,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z429 u10 10),(R Z4214 u84 84),Z7294,(R Z429 u10 10)⟩,⟨Z1512,(R Z5123 u78 78),Z1512,Z1512⟩,⟨(R u113 Z2540 113),Z5783,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3271 63),Z6667,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4456,Z7576,(R u15 Z768 15)⟩,⟨Z1815,(R Z5246 u84 84),Z1815,Z1815⟩,⟨Z2753,Z6023,Z2753,Z2753⟩,⟨Z3522,Z6817,Z3522,Z3522⟩⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),Z4698,(R Z7682 u52 52),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u104 Z2075 104),Z5484,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u113 Z2956 113),Z6218,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3719,Z6931,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4018,(R Z7222 u108 108),(R u65 Z227 65)⟩,⟨Z1389,Z4877,(R (R Z7809 u52 52) u108 108),Z1389⟩,⟨(R u38 Z2368 38),Z5668,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3209,Z6540,Z3209,Z3209⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4322,(R Z7340 u52 52),(R (R u76 Z616 76) u108 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5147 u78 78),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2576 113),Z5853,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3318,(R Z6702 u52 52),Z3318,Z3318⟩⟩,⟨⟨(R Z885 u22 22),Z4508,Z7597,(R Z885 u22 22)⟩,⟨(R u104 Z1863 104),(R Z5271 u84 84),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u63 Z2815 63),Z6063,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3575,(R Z6836 u52 52),Z3575,Z3575⟩⟩,⟨⟨(R u88 Z1156 88),(R Z4753 u78 78),Z7701,(R u88 Z1156 88)⟩,⟨(R Z2135 u73 73),(R Z5520 u90 90),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R u106 Z3008 106),Z6256,(R u106 Z3008 106),(R u106 Z3008 106)⟩,⟨Z3761,Z6978,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z3843,Z7000,(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1256,(R Z4799 u90 90),Z7732,Z1256⟩,⟨Z2215,(R Z5548 u90 90),Z2215,Z2215⟩,⟨(R Z3093 u52 52),(R Z6338 u52 52),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4140 u78 78),Z7248,(R u79 Z331 79)⟩,⟨Z1447,(R (R Z5069 u78 78) u84 84),Z1447,Z1447⟩,⟨Z2477,Z5730,Z2477,Z2477⟩,⟨(R u63 Z3234 63),(R Z6583 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4372 u90 90),Z7393,(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5192 u78 78),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2679,Z5955,Z2679,Z2679⟩,⟨Z3397,Z6751,Z3397,Z3397⟩⟩,⟨⟨(R Z966 u84 84),Z4572,Z7639,(R Z966 u84 84)⟩,⟨(R u38 Z1941 38),(R Z5307 u84 84),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u88 Z2889 88),Z6096,(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3637,(R Z6878 u52 52),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3876,Z7026,(R u65 Z126 65)⟩,⟨Z1299,(R Z4820 u90 90),Z7758,Z1299⟩,⟨Z2300,(R Z5583 u90 90),Z2300,Z2300⟩,⟨Z3124,Z6452,Z3124,Z3124⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4184 u78 78),Z7270,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1494,(R (R Z5103 u78 78) u90 90),Z1494,Z1494⟩,⟨(R u113 Z2528 113),Z5752,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3258 127),(R Z6620 u52 52),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4422,(R Z7458 u52 52),(R u79 Z751 79)⟩,⟨Z1791,(R (R Z5230 u84 84) u90 90),Z1791,Z1791⟩,⟨(R u49 Z2713 49),Z5994,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3491,Z6777,Z3491,Z3491⟩⟩,⟨⟨(R u86 Z1051 86),Z4674,Z7661,(R u86 Z1051 86)⟩,⟨(R u104 Z2009 104),Z5432,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2920 49),Z6195,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3680,(R Z6914 u52 52),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z3984 u84 84),Z7184,(R u76 Z172 76)⟩,⟨Z1363,Z4854,(R Z7787 u108 108),Z1363⟩,⟨Z2345,Z5639,Z2345,Z2345⟩,⟨Z3184,Z6512,Z3184,Z3184⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4234 u84 84),Z7320,(R u79 (R u76 Z544 76) 79)⟩,⟨(R u86 Z1528 86),(R Z5133 u78 78),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2548 49),Z5787,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3291 127),(R (R Z6678 u52 52) u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4464,(R Z7583 u108 108),(R u79 Z793 79)⟩,⟨Z1822,(R Z5255 u84 84),Z1822,Z1822⟩,⟨Z2781,Z6034,Z2781,Z2781⟩,⟨Z3540,Z6821,Z3540,Z3540⟩⟩,⟨⟨(R u88 (R u86 Z1115 86) 88),Z4710,(R Z7686 u52 52),(R u88 (R u86 Z1115 86) 88)⟩,⟨(R u104 (R Z2079 u102 102) 104),Z5500,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨Z2969,(R Z6223 u52 52),Z2969,Z2969⟩,⟨Z3730,Z6960,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4032,Z7227,(R u65 Z238 65)⟩,⟨Z1394,Z4891,Z7813,Z1394⟩,⟨(R u106 Z2380 106),Z5694,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3214,Z6548,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z622 15),Z4332,(R Z7348 u108 108),(R u15 Z622 15)⟩,⟨Z1619,(R Z5154 u78 78),Z1619,Z1619⟩,⟨(R u49 Z2606 49),Z5857,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3324,(R Z6707 u52 52),Z3324,Z3324⟩⟩,⟨⟨(R Z889 u22 22),Z4524,Z7610,(R Z889 u22 22)⟩,⟨Z1897,(R Z5275 u84 84),Z1897,Z1897⟩,⟨(R u127 Z2840 127),Z6068,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3589,(R Z6843 u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u88 Z1162 88),(R Z4763 u78 78),Z7706,(R u88 Z1162 88)⟩,⟨(R u106 Z2170 106),(R Z5528 u90 90),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3025 63),(R Z6276 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3765,Z6982,Z3765,Z3765⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39301 ok39301)
