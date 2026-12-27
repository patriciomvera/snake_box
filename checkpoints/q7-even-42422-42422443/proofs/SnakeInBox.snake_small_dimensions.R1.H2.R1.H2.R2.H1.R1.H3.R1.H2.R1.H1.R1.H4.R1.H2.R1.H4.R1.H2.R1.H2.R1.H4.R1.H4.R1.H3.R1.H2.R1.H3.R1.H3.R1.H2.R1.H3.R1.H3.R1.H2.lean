import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s29746 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 734172510832263184) (lf 57349) (lf 57349)) (node (lf 10847144907794593103878) (lf 1008926174976098350) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535523123217) (lf 1004418179181199434) (lf 44535523123217) (lf 44535523123217)) (node (lf 16712130743) (lf 103358120001572) (lf 16712130743) (lf 16712130743))) (node (node (lf 24740152582155) (lf 123157517459510) (lf 24740152582155) (lf 24740152582155)) (node (lf 1482805) (lf 1117015865776078912) (lf 1482805) (lf 1482805)) (node (lf 16711950553) (lf 93462246801416) (lf 16711950553) (lf 16711950553)) (node (lf 974959) (lf 972870983906426922) (lf 974959) (lf 974959))) (node (node (lf 46731190509573) (lf 927820693310373904) (lf 46731190509573) (lf 46731190509573)) (node (lf 9224227824150620029098) (lf 1004413776973873164) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990887) (lf 1098955282677284876) (lf 1990887) (lf 1990887)) (node (lf 3440927) (lf 120952453726264) (lf 3440927) (lf 3440927))) (node (node (lf 103914386137229) (lf 7600959364060951412764) (lf 103914386137229) (lf 103914386137229)) (node (lf 113812943986823) (lf 93464864358442) (lf 113812943986823) (lf 113812943986823)) (node (lf 16175177963) (lf 882803393432010772) (lf 16175177963) (lf 16175177963)) (node (lf 3244369) (lf 9003002018643323879512) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1335431) (lf 123158389719056) (lf 1335431) (lf 1335431)) (node (lf 33538124898341) (lf 1008919578308886580) (lf 33538124898341) (lf 33538124898341)) (node (lf 981902380672499858) (lf 134148203995216) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13872528070710125068344) (lf 108864805060644) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 702640716170477700) (lf 927847087293972544) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 33538661720085) (lf 8855401038958056620110) (lf 33538661720085) (lf 33538661720085)) (node (lf 138003407855771) (lf 118753161838600) (lf 138003407855771) (lf 138003407855771)) (node (lf 1958079) (lf 972870983906623530) (lf 1958079) (lf 1958079))) (node (node (lf 1499287) (lf 7379535378184181071888) (lf 1499287) (lf 1499287)) (node (lf 106115557187741) (lf 107762072412180) (lf 106115557187741) (lf 106115557187741)) (node (lf 16443613413) (lf 846753699786588172) (lf 16443613413) (lf 16443613413)) (node (lf 3375405) (lf 1098986073835339836) (lf 3375405) (lf 3375405))) (node (node (lf 778267) (lf 819754091852234796) (lf 778267) (lf 778267)) (node (lf 119310502125765) (lf 13154115640) (lf 119310502125765) (lf 119310502125765)) (node (lf 8855513644349823500462) (lf 7748479269057321205780) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3359067))) (node (node (node (lf 13221601413) (lf 98966985670700) (lf 13221601413) (lf 13221601413)) (node (lf 61026049810471) (lf 1080963973643927606) (lf 61026049810471) (lf 61026049810471)) (node (lf 103367511432038939215151174) (lf 1099000919389798492) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16846315707) (lf 1098997064119549988) (lf 16846315707) (lf 16846315707))) (node (node (lf 13892968591) (lf 1080973872671359048) (lf 13892968591) (lf 13892968591)) (node (lf 31339772796951) (lf 1117024664016584816) (lf 31339772796951) (lf 31339772796951)) (node (lf 1810651) (lf 129755526299656) (lf 1810651) (lf 1810651)) (node (lf 3187075) (lf 972885283597647922) (lf 3187075) (lf 3187075))) (node (node (lf 1946378251) (lf 8855419019271705673744) (lf 1946378251) (lf 1946378251)) (node (lf 1564859) (lf 122606955348004) (lf 1564859) (lf 1564859)) (node (lf 1892553) (lf 972885281047511052) (lf 1892553) (lf 1892553)) (node (lf 3178809) (lf 972888583340490826) (lf 3178809) (lf 3178809))) (node (node (lf 1564815) (lf 963872580610506796) (lf 1564815) (lf 1564815)) (node (lf 129207314800843) (lf 122608835657798) (lf 129207314800843) (lf 129207314800843)) (node (lf 7986896947) (lf 7969939277134040809492) (lf 7986896947) (lf 7986896947)) (lf 3178861))) (node (node (node (lf 1188989885118226436) (lf 136350381572140) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 32439284441139) (lf 1117015865373425722) (lf 32439284441139) (lf 32439284441139)) (node (lf 9076798001593970114710) (lf 846758097832804360) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443613405) (lf 108864805060646) (lf 16443613405) (lf 16443613405))) (node (node (lf 3422724115) (lf 1117010368419266646) (lf 3422724115) (lf 3422724115)) (node (lf 1531963) (lf 115455096930312) (lf 1531963) (lf 1531963)) (node (lf 9445746397716005191840) (lf 765688905285795852) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3293453) (lf 1062952873400696888) (lf 3293453) (lf 3293453))) (node (node (lf 51129237020685) (lf 7379508363183486566428) (lf 51129237020685) (lf 51129237020685)) (node (lf 1614019) (lf 129757338239012) (lf 1614019) (lf 1614019)) (node (lf 16846266603) (lf 801722100888141844) (lf 16846266603) (lf 16846266603)) (node (lf 3162439) (lf 945864778902536262) (lf 3162439) (lf 3162439))) (node (node (lf 15101075617) (lf 15033073708) (lf 15101075617) (lf 15101075617)) (node (lf 1062970471896088716) (lf 129755526299743) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 112434528969722038816768052) (lf 891806189405683748) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3342709)))) (node (node (node (node (lf 548869) (lf 837759150552727568) (lf 548869) (lf 548869)) (node (lf 58827831894059) (lf 819754093865517108) (lf 58827831894059) (lf 58827831894059)) (node (lf 1728595) (lf 1004423676739420234) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 120952453529636) (lf 16577781943) (lf 16577781943))) (node (node (lf 24740957888517) (lf 864793393975787578) (lf 24740957888517) (lf 24740957888517)) (node (lf 64325255864371) (lf 9150512912042392404040) (lf 64325255864371) (lf 64325255864371)) (node (lf 51133398278219) (lf 1062942977795899400) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105591) (lf 882808892466626602) (lf 2105591) (lf 2105591))) (node (node (lf 83418980840616371454885892) (lf 1008901983706660880) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1548349) (lf 945832893937762316) (lf 1548349) (lf 1548349)) (node (lf 1925315) (lf 882798994848563212) (lf 1925315) (lf 1925315)) (node (lf 3195173) (lf 1098993765584617528) (lf 3195173) (lf 3195173))) (node (node (lf 6936696433977169445004) (lf 1008919576698273820) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 118211393151111) (lf 1062972119015325738) (lf 118211393151111) (lf 118211393151111)) (node (lf 1957999) (lf 846758097833099284) (lf 1957999) (lf 1957999)) (lf 3162451))) (node (node (node (lf 1597579) (lf 810737553593761820) (lf 1597579) (lf 1597579)) (node (lf 59927477723179) (lf 1080962874132299828) (lf 59927477723179) (lf 59927477723179)) (node (lf 51133264076883) (lf 1004423677276291154) (lf 51133264076883) (lf 51133264076883)) (node (lf 17249018101) (lf 120959433146404) (lf 17249018101) (lf 17249018101))) (node (node (lf 5301739535) (lf 981890282822516800) (lf 5301739535) (lf 5301739535)) (node (lf 93091568025198314593337364) (lf 123159664312404) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9224371956933029675162) (lf 107764756480008) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658034753) (lf 8707836073776157229098) (lf 8658034753) (lf 8658034753))) (node (node (lf 12282159239) (lf 1008911879311458320) (lf 12282159239) (lf 12282159239)) (node (lf 12685107357) (lf 1004413777510744084) (lf 12685107357) (lf 12685107357)) (node (lf 7449927719) (lf 1062926485121597452) (lf 7449927719) (lf 7449927719)) (node (lf 3408175) (lf 990895278289190972) (lf 3408175) (lf 3408175))) (node (node (lf 1319067) (lf 98961684070444) (lf 1319067) (lf 1319067)) (node (lf 118760746303684) (lf 118760074313784) (lf 118760746303684) (lf 118760746303684)) (node (lf 1657386792662171728) (lf 9002857866071852417044) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3490139))) (node (node (node (lf 2617319431) (lf 102265520603180) (lf 2617319431) (lf 2617319431)) (node (lf 16040452267) (lf 1117015865104990262) (lf 16040452267) (lf 16040452267)) (node (lf 119311441748167) (lf 765688905285599240) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846332141) (lf 93462246801446) (lf 16846332141) (lf 16846332141))) (node (node (lf 18143082815497) (lf 123159127375939) (lf 18143082815497) (lf 18143082815497)) (node (lf 93696104730989123407855638) (lf 118760074371160) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101304989) (lf 129749620490248) (lf 15101304989) (lf 15101304989)) (node (lf 3285391) (lf 9002902918560800620594) (lf 3285391) (lf 3285391))) (node (node (lf 6107389979) (lf 819740897712635932) (lf 6107389979) (lf 6107389979)) (node (lf 70922862534689) (lf 13154902052) (lf 70922862534689) (lf 70922862534689)) (node (lf 2040037) (lf 8707754992490189996044) (lf 2040037) (lf 2040037)) (node (lf 3359035) (lf 129755526299728) (lf 3359035) (lf 3359035))) (node (node (lf 2214830097) (lf 900825483422728236) (lf 2214830097) (lf 2214830097)) (node (lf 13624713357) (lf 13153992767) (lf 13624713357) (lf 13624713357)) (node (lf 16443662547) (lf 9002983966861419020308) (lf 16443662547) (lf 16443662547)) (lf 3342701))) (node (node (node (lf 5033517067) (lf 123156980588590) (lf 5033517067) (lf 5033517067)) (node (lf 92487031319405306755432466) (lf 1008916280579260480) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 66526426882121) (lf 93461307228168) (lf 66526426882121) (lf 66526426882121)) (node (lf 1153058959936815324) (lf 108857020432422) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 10134659219) (lf 131956428636195) (lf 10134659219) (lf 10134659219)) (node (lf 67623924949035) (lf 122610311200776) (lf 67623924949035) (lf 67623924949035)) (node (lf 876645) (lf 107761535057932) (lf 876645) (lf 876645)) (node (lf 3440913) (lf 115461874925624) (lf 3440913) (lf 3440913))) (node (node (lf 85837127537679366701088780) (lf 1008906382558543900) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 15369576645) (lf 13154902054) (lf 15369576645) (lf 15369576645)) (node (lf 16040943787) (lf 891794094777729044) (lf 16040943787) (lf 16040943787)) (node (lf 3293511) (lf 972892974139195472) (lf 3293511) (lf 3293511))) (node (node (lf 352291) (lf 123159932780588) (lf 352291) (lf 352291)) (node (lf 100949364644900102929465358) (lf 134155385471092) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16712114405) (lf 1062942977795899428) (lf 16712114405) (lf 16712114405)) (lf 3449251)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900827137522073616) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102816082649227) (lf 1008908583192444980) (lf 102816082649227) (lf 102816082649227)) (node (lf 102157552558725185994768402) (lf 115455096930384) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 66528440393785) (lf 891816085010481188) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 9887652997286160605188) (lf 102265520816186) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 64324987412517) (lf 1008923977697640520) (lf 64324987412517) (lf 64324987412517)) (node (lf 104576584825608357357961242) (lf 97861903990792) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056439) (lf 8707709972986590625834) (lf 2056439) (lf 2056439))) (node (node (lf 12147990677) (lf 7600869285471334072336) (lf 12147990677) (lf 12147990677)) (node (lf 33539064504365) (lf 1004423672578670604) (lf 33539064504365) (lf 33539064504365)) (node (lf 8929278100447367282850) (lf 8117333081340843999244) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326245) (lf 1098999263142838328) (lf 3326245) (lf 3326245))) (node (node (lf 8117414155484147122316) (lf 1008926173768138780) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8486466154191170060422) (lf 107764085678130) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175194347) (lf 81369229623316) (lf 16175194347) (lf 16175194347)) (lf 3408215))) (node (node (node (lf 1089541) (lf 900827138327379996) (lf 1089541) (lf 1089541)) (node (lf 59926403915789) (lf 1117015864970772532) (lf 59926403915789) (lf 59926403915789)) (node (lf 51132995624981) (lf 1099000918718709842) (lf 51132995624981) (lf 51132995624981)) (node (lf 1153058410315284696) (lf 972886377069330468) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 9731956875) (lf 1080971125838446656) (lf 9731956875) (lf 9731956875)) (node (lf 134702859460757) (lf 136354475212884) (lf 134702859460757) (lf 134702859460757)) (node (lf 51133398294557) (lf 990895278289027080) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105569) (lf 97861904039986) (lf 2105569) (lf 2105569))) (node (node (lf 14563942549) (lf 9150485859658302554128) (lf 14563942549) (lf 14563942549)) (node (lf 12685058205) (lf 1004418175557320724) (lf 12685058205) (lf 12685058205)) (node (lf 2023655) (lf 7748479264659274694668) (lf 2023655) (lf 2023655)) (node (lf 3162419) (lf 9002983988851651575868) (lf 3162419) (lf 3162419))) (node (node (lf 1826977) (lf 864791188308672556) (lf 1826977) (lf 1826977)) (node (lf 12175328513094792527882) (lf 134155384815672) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194349) (lf 972885281584381972) (lf 16175194349) (lf 16175194349)) (lf 3277149))) (node (node (node (lf 13355901063) (lf 109964249595948) (lf 13355901063) (lf 13355901063)) (node (lf 1581231) (lf 8855301948771138011194) (lf 1581231) (lf 1581231)) (node (lf 119311441649815) (lf 891789696731021320) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846266557) (lf 97860293378086) (lf 16846266557) (lf 16846266557))) (node (node (lf 10035389081661512728584) (lf 15033073699) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1107989974220161174) (lf 6375637000) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 778327) (lf 666609713080860684) (lf 778327) (lf 778327)) (node (lf 3211529) (lf 1098976173398556722) (lf 3211529) (lf 3211529))) (node (node (lf 14698127515) (lf 85767544471580) (lf 14698127515) (lf 14698127515)) (node (lf 11806492703664705601568) (lf 12818448420) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1974473) (lf 990868890010124300) (lf 1974473) (lf 1974473)) (node (lf 3350935) (lf 1062964973934575698) (lf 3350935) (lf 3350935))) (node (node (lf 10805813393) (lf 1116998268757737516) (lf 10805813393) (lf 10805813393)) (node (lf 15906611397) (lf 115461875032146) (lf 15906611397) (lf 15906611397)) (node (lf 16846315731) (lf 13153648676) (lf 16846315731) (lf 16846315731)) (lf 3441009))) (node (node (node (lf 13624254603) (lf 864790095440904244) (lf 13624254603) (lf 13624254603)) (node (lf 133603213615283) (lf 981890277923520576) (lf 133603213615283) (lf 133603213615283)) (node (lf 123709622509769) (lf 13153632264) (lf 123709622509769) (lf 123709622509769)) (node (lf 1126034063100707004) (lf 6936777505910978658346) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 12013723795) (lf 136354475565176) (lf 12013723795) (lf 12013723795)) (node (lf 103916399648939) (lf 122604942049292) (lf 103916399648939) (lf 103916399648939)) (node (lf 942187) (lf 990868890009763852) (lf 942187) (lf 942187)) (node (lf 3277077) (lf 134153572876344) (lf 3277077) (lf 3277077))) (node (node (lf 85837127663781805736230924) (lf 837755298235498524) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 47834058006599) (lf 129757338239014) (lf 47834058006599) (lf 47834058006599)) (node (lf 9224444023324234301610) (lf 81367618863124) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3195211) (lf 1062968266563715152) (lf 3195211) (lf 3195211))) (node (node (lf 10773132750418740527108) (lf 1008905284254859310) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 131405532717199) (lf 1004418178912763974) (lf 131405532717199) (lf 131405532717199)) (node (lf 2023543) (lf 107764085309476) (lf 2023543) (lf 2023543)) (lf 3416479)))) (node (node (node (node (lf 1335429) (lf 981874338628845584) (lf 1335429) (lf 1335429)) (node (lf 1053944579064422562) (lf 1008911881727377460) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 133605361377491) (lf 120952655151184) (lf 133605361377491) (lf 133605361377491)) (node (lf 13872528070710259515448) (lf 972880879511109668) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 86321394720901) (lf 123158390063162) (lf 86321394720901) (lf 86321394720901)) (node (lf 64325524332597) (lf 9150666034429723279432) (lf 64325524332597) (lf 64325524332597)) (node (lf 138003542139083) (lf 108856349229064) (lf 138003542139083) (lf 138003542139083)) (node (lf 2023663) (lf 990899681570291754) (lf 2023663) (lf 2023663))) (node (node (lf 5838659603) (lf 7084369458605781860368) (lf 5838659603) (lf 5838659603)) (node (lf 35738221977629) (lf 122605478903828) (lf 35738221977629) (lf 35738221977629)) (node (lf 7852564517) (lf 882803392895139852) (lf 7852564517) (lf 7852564517)) (node (lf 3326247) (lf 107764756643900) (lf 3326247) (lf 3326247))) (node (node (lf 270351) (lf 819750793317302316) (lf 270351) (lf 270351)) (node (lf 44535120453641) (lf 1004423675128807474) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943791) (lf 882808890990231572) (lf 16040943791) (lf 16040943791)) (lf 3178841))) (node (node (node (lf 1409392645) (lf 123156242333724) (lf 1409392645) (lf 1409392645)) (node (lf 11068532865973856059404) (lf 1008916279908171830) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 64327403610133) (lf 1098997064119607384) (lf 64327403610133) (lf 64327403610133)) (node (lf 2056427) (lf 120952453726244) (lf 2056427) (lf 2056427))) (node (node (lf 11745222795) (lf 963880284506996808) (lf 11745222795) (lf 11745222795)) (node (lf 1098981675319574676) (lf 1117015867252473942) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 191321265045532) (lf 13153992712) (lf 191321265045532) (lf 191321265045532)) (node (lf 17249018049) (lf 1098976173398360114) (lf 17249018049) (lf 17249018049))) (node (node (lf 14496743572) (lf 123154966675472) (lf 14496743572) (lf 14496743572)) (node (lf 516155) (lf 1098983322371915796) (lf 516155) (lf 516155)) (node (lf 16712081639) (lf 9002857861673805905932) (lf 16712081639) (lf 16712081639)) (node (lf 3424565) (lf 972886384317235270) (lf 3424565) (lf 3424565))) (node (node (lf 1826971) (lf 1116992771199516716) (lf 1826971) (lf 1826971)) (node (lf 15772278987) (lf 103360469008444) (lf 15772278987) (lf 15772278987)) (node (lf 2105585) (lf 9002920916466635718676) (lf 2105585) (lf 2105585)) (lf 3514795))) (node (node (node (lf 1188959098322862084) (lf 119857706909740) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1974465) (lf 1080966172667183162) (lf 1974465) (lf 1974465)) (node (lf 9076798002144061571270) (lf 1098955282677071880) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17248985277) (lf 5369167910) (lf 17248985277) (lf 17248985277))) (node (node (lf 87970662170764) (lf 131952334995540) (lf 87970662170764) (lf 87970662170764)) (node (lf 66524816023607) (lf 14966882312) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827031) (lf 6936642381429482881036) (lf 1827031) (lf 1827031)) (node (lf 3326217) (lf 9003074055346641010738) (lf 3326217) (lf 3326217))) (node (node (lf 14698373275) (lf 1008901984511967260) (lf 14698373275) (lf 14698373275)) (node (lf 1153027620231151776) (lf 118753631862820) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7315742795) (lf 8707836057283482812428) (lf 7315742795) (lf 7315742795)) (node (lf 3473729) (lf 1098997069488488536) (lf 3473729) (lf 3473729))) (node (node (lf 1581217) (lf 123158724673580) (lf 1581217) (lf 1581217)) (node (lf 129757137682628) (lf 120959433957468) (lf 129757137682628) (lf 129757137682628)) (node (lf 2007157) (lf 801734195516096548) (lf 2007157) (lf 2007157)) (lf 3539313))) (node (node (node (lf 13624369291) (lf 1080962877555081268) (lf 13624369291) (lf 13624369291)) (node (lf 8929061901273753084066) (lf 1008923977160769600) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 14564384969) (lf 129749620129800) (lf 14564384969) (lf 14564384969)) (node (lf 1056879) (lf 9002812842170206535722) (lf 1056879) (lf 1056879))) (node (node (lf 14161436819) (lf 702640712344371216) (lf 14161436819) (lf 14161436819)) (node (lf 102816351084699) (lf 105012756152332) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990885) (lf 76969572352012) (lf 1990885) (lf 1990885)) (node (lf 3440925) (lf 972888576092618808) (lf 3440925) (lf 3440925))) (node (node (lf 103914386186381) (lf 864776895999770652) (lf 103914386186381) (lf 103914386186381)) (node (lf 98531217821732469624815622) (lf 107764958707754) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13429734148749317144620) (lf 6936741465019331723284) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3359055) (lf 8117540285406610391122) (lf 3359055) (lf 3359055))) (node (node (lf 88255274414894044026257412) (lf 900815588623450158) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1071978770998050958) (lf 1004423676470984774) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7986667575) (lf 972875381952888868) (lf 7986667575) (lf 7986667575)) (lf 3441023))))) (node (node (node (node (node (lf 90117) (lf 89619861700624) (lf 90117) (lf 90117)) (node (lf 10847144912192639614982) (lf 1117015864568119342) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 62127843434513) (lf 972888576562495562) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577880279) (lf 13153796132) (lf 16577880279) (lf 16577880279))) (node (node (lf 24740957888523) (lf 123158390030390) (lf 24740957888523) (lf 24740957888523)) (node (lf 33538930286643) (lf 927851480038883400) (lf 33538930286643) (lf 33538930286643)) (node (lf 16711885001) (lf 846770192460890120) (lf 16711885001) (lf 16711885001)) (node (lf 974943) (lf 990885382684344362) (lf 974943) (lf 974943))) (node (node (lf 46732801187861) (lf 79170474704912) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224227824150620029082) (lf 105012756348940) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892547) (lf 6567806579146423091212) (lf 1892547) (lf 1892547)) (node (lf 3490079) (lf 129749620490296) (lf 3490079) (lf 3490079))) (node (node (lf 121506572181645) (lf 8043681221830785957916) (lf 121506572181645) (lf 121506572181645)) (node (lf 127008023060679) (lf 122606955659306) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941739) (lf 7305712375291212873748) (lf 1941739) (lf 1941739)) (lf 3260753))) (node (node (node (lf 1597575) (lf 1080953530431176720) (lf 1597575) (lf 1597575)) (node (lf 24741897609229) (lf 8855364995867386429492) (lf 24741897609229) (lf 24741897609229)) (node (lf 1089988771729391762) (lf 134155384815696) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130805) (lf 13153992740) (lf 16712130805) (lf 16712130805))) (node (node (lf 1171471) (lf 927848738507571264) (lf 1171471) (lf 1171471)) (node (lf 64325524299813) (lf 1008926177123582030) (lf 64325524299813) (lf 64325524299813)) (node (lf 138003407790235) (lf 120952453529608) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445859000902036996286) (lf 990885382684540970) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1761431) (lf 1008908580776525840) (lf 1761431) (lf 1761431)) (node (lf 12953559227) (lf 122608701046804) (lf 12953559227) (lf 12953559227)) (node (lf 15906676933) (lf 107761535221772) (lf 15906676933) (lf 15906676933)) (node (lf 3391789) (lf 891816085681651772) (lf 3391789) (lf 3391789))) (node (node (lf 188431) (lf 837768490630152236) (lf 188431) (lf 188431)) (node (lf 13490512069) (lf 14966882360) (lf 13490512069) (lf 13490512069)) (node (lf 1974385) (lf 7969840197942238478356) (lf 1974385) (lf 1974385)) (lf 3391835))) (node (node (node (lf 13221666949) (lf 98960543219756) (lf 13221666949) (lf 13221666949)) (node (lf 11142328850567594852366) (lf 1116992771199762486) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 103366625961301253300994070) (lf 1099008059235991647) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16846250203) (lf 1098999263142838308) (lf 16846250203) (lf 16846250203))) (node (node (lf 7600842263877932630150) (lf 1117002671837872200) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339772698647) (lf 105015306608690) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832853149) (lf 134153572876296) (lf 14832853149) (lf 14832853149)) (node (lf 3195139) (lf 1062957276145221682) (lf 3195139) (lf 3195139))) (node (node (lf 3959660571) (lf 1080987065535823888) (lf 3959660571) (lf 3959660571)) (node (lf 1564855) (lf 122607492284452) (lf 1564855) (lf 1564855)) (node (lf 16712081637) (lf 1062957273595084812) (lf 16712081637) (lf 16712081637)) (node (lf 3211577) (lf 115461874925648) (lf 3211577) (lf 3211577))) (node (node (lf 1826959) (lf 123157785034796) (lf 1826959) (lf 1826959)) (node (lf 8634058124478159274122) (lf 111063829307466) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7718199347) (lf 8117513229723985657876) (lf 7718199347) (lf 7718199347)) (lf 3244397))) (node (node (node (lf 1138699) (lf 136352529055788) (lf 1138699) (lf 1138699)) (node (lf 32439284424723) (lf 7600959383852160712768) (lf 32439284424723) (lf 32439284424723)) (node (lf 1777753) (lf 107762071797768) (lf 1777753) (lf 1777753)) (node (lf 16443613373) (lf 13153992742) (lf 16443613373) (lf 16443613373))) (node (node (lf 5570207763) (lf 123159933378650) (lf 5570207763) (lf 5570207763)) (node (lf 33539064487979) (lf 122609640030216) (lf 33539064487979) (lf 33539064487979)) (node (lf 1153045214564941984) (lf 801717702841630732) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326221) (lf 1098981670956531768) (lf 3326221) (lf 3326221))) (node (node (lf 51131384569877) (lf 1008905283046899740) (lf 51131384569877) (lf 51131384569877)) (node (lf 1630403) (lf 134148203995172) (lf 1630403) (lf 1630403)) (node (lf 15906726091) (lf 81367618846740) (lf 15906726091) (lf 15906726091)) (node (lf 3211591) (lf 972886377069412422) (lf 3211591) (lf 3211591))) (node (node (lf 1335331) (lf 131948912214060) (lf 1335331) (lf 1335331)) (node (lf 129757137633420) (lf 129757338959980) (lf 129757137633420) (lf 129757137633420)) (node (lf 13724904574675183108148) (lf 93463857414180) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 3252619)))) (node (node (node (node (lf 90119) (lf 864780748316999696) (lf 90119) (lf 90119)) (node (lf 90068884478223274941366282) (lf 1008906384169156660) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 50033618231379) (lf 1062972121162809418) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577650871) (lf 129749620293668) (lf 16577650871) (lf 16577650871))) (node (node (lf 9887652990688889487364) (lf 900822190994817082) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 33538661834789) (lf 981894675970031688) (lf 33538661834789) (lf 33538661834789)) (node (lf 67626206978123) (lf 97860293378056) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105583) (lf 846770193803214890) (lf 2105583) (lf 2105583))) (node (node (lf 10537312403) (lf 6715425569931664982032) (lf 10537312403) (lf 10537312403)) (node (lf 35738222026805) (lf 1004418175020449804) (lf 35738222026805) (lf 35738222026805)) (node (lf 1925283) (lf 7305676342096147333132) (lf 1925283) (lf 1925283)) (node (lf 3227941) (lf 1062968266563715128) (lf 3227941) (lf 3227941))) (node (node (lf 8117288054694580748428) (lf 123155771981852) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8486466157489772093634) (lf 122607492333618) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584211023) (lf 107762072092692) (lf 7584211023) (lf 7584211023)) (lf 3227987))) (node (node (node (lf 1335443) (lf 819744752848519196) (lf 1335443) (lf 1335443)) (node (lf 59926403964941) (lf 1008923976355463220) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327403610195) (lf 1062972121699680338) (lf 64327403610195) (lf 64327403610195)) (node (lf 141303956283609) (lf 129755526299684) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 3154239499) (lf 123158188548160) (lf 3154239499) (lf 3154239499)) (node (lf 103915996995733) (lf 123159932780628) (lf 103915996995733) (lf 103915996995733)) (node (lf 9224371956933029609626) (lf 909830483788398600) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8657969217) (lf 9003074050948594499626) (lf 8657969217) (lf 8657969217))) (node (node (lf 14429642887) (lf 9150449830861283524624) (lf 14429642887) (lf 14429642887)) (node (lf 106115557138589) (lf 81370236452884) (lf 106115557138589) (lf 106115557138589)) (node (lf 7986798631) (lf 1098955282677432332) (lf 7986798631) (lf 7986798631)) (node (lf 3440943) (lf 1062952873400860732) (lf 3440943) (lf 3440943))) (node (node (lf 1319063) (lf 123157382332460) (lf 1319063) (lf 1319063)) (node (lf 1663051) (lf 122610042732600) (lf 1663051) (lf 1663051)) (node (lf 13577380161132323242064) (lf 891820488291565588) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3178845))) (node (node (node (lf 4764803079) (lf 102259078152236) (lf 4764803079) (lf 4764803079)) (node (lf 16040452239) (lf 7379562422871689527354) (lf 16040452239) (lf 16040452239)) (node (lf 135804250415315) (lf 76969572139016) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846332125) (lf 846770192460890150) (lf 16846332125) (lf 16846332125))) (node (node (lf 44531361882121) (lf 123159128334414) (lf 44531361882121) (lf 44531361882121)) (node (lf 93696104730989123407757334) (lf 120959097626716) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810589) (lf 134148203872264) (lf 1810589) (lf 1810589)) (node (lf 3293443) (lf 7969903264829696196658) (lf 3293443) (lf 3293443))) (node (node (lf 10537361555) (lf 837755296490553372) (lf 10537361555) (lf 10537361555)) (node (lf 11806208975238779568160) (lf 13154115620) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1876169) (lf 909804095912099852) (lf 1876169) (lf 1876169)) (node (lf 3391803) (lf 134153572876368) (lf 3391803) (lf 3391803))) (node (node (lf 4362346525) (lf 105558753935404) (lf 4362346525) (lf 4362346525)) (node (lf 15906611403) (lf 13154115664) (lf 15906611403) (lf 15906611403)) (node (lf 16443662515) (lf 9003074038853966594068) (lf 16443662515) (lf 16443662515)) (lf 3285391))) (node (node (node (lf 9597722763) (lf 123158389964846) (lf 9597722763) (lf 9597722763)) (node (lf 102816619602099) (lf 8855337980866691924032) (lf 102816619602099) (lf 102816619602099)) (node (lf 66526426865737) (lf 97859890610184) (lf 66526426865737) (lf 66526426865737)) (node (lf 1153058959936815292) (lf 118753162035238) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 10403094675) (lf 131956429054064) (lf 10403094675) (lf 10403094675)) (node (lf 94902964506261946789871642) (lf 129749620613128) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 942181) (lf 891789696731217932) (lf 942181) (lf 942181)) (node (lf 3457297) (lf 118760409858104) (lf 3457297) (lf 3457297))) (node (node (lf 85837127663781805736280084) (lf 9150404801462079504412) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13490495621) (lf 13154115622) (lf 13490495621) (lf 13490495621)) (node (lf 16846250187) (lf 81369229459476) (lf 16846250187) (lf 16846250187)) (node (lf 3342663) (lf 990907372917112912) (lf 3342663) (lf 3342663))) (node (node (lf 417827) (lf 131956428636204) (lf 417827) (lf 417827)) (node (lf 100949364644900102929432590) (lf 1004413780866187334) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16712114357) (lf 1098971775351734308) (lf 16712114357) (lf 16712114357)) (lf 3539321)))) (node (node (node (node (lf 1106053) (lf 927831143100301328) (lf 1106053) (lf 1106053)) (node (lf 129205167055019) (lf 7379562419573154644020) (lf 129205167055019) (lf 129205167055019)) (node (lf 102158438002440724053245970) (lf 122609640030288) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 70926621122617) (lf 909830483788398628) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 86321394720907) (lf 963872585778118714) (lf 86321394720907) (lf 86321394720907)) (node (lf 64324987412501) (lf 1008926176720928840) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510733439179) (lf 1098976173398310920) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056431) (lf 9002857878166480322602) (lf 2056431) (lf 2056431))) (node (node (lf 12147925125) (lf 810727103401459728) (lf 12147925125) (lf 12147925125)) (node (lf 33539064504349) (lf 1062972117002059788) (lf 33539064504349) (lf 33539064504349)) (node (lf 1876069) (lf 8707628891700623392780) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 1099008059235991608) (lf 3162407) (lf 3162407))) (node (node (lf 8117414157133615890572) (lf 1080987066341130268) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8486466157489704943750) (lf 122608701292594) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194343) (lf 972858889278521364) (lf 16175194343) (lf 16175194343)) (lf 3424599))) (node (node (node (lf 872488965) (lf 927831143905607708) (lf 872488965) (lf 872488965)) (node (lf 59927477723149) (lf 7379562420672666271798) (lf 59927477723149) (lf 59927477723149)) (node (lf 64327135158293) (lf 1004423677678944344) (lf 64327135158293) (lf 64327135158293)) (node (lf 2056315) (lf 1062958370958917668) (lf 2056315) (lf 2056315))) (node (node (lf 9731956871) (lf 1116998271643877440) (lf 9731956871) (lf 9731956871)) (node (lf 103366241173652) (lf 1117024657037197396) (lf 103366241173652) (lf 103366241173652)) (node (lf 191321265094740) (lf 1062952873400696840) (lf 191321265094740) (lf 191321265094740)) (node (lf 2105537) (lf 972875381952938034) (lf 2105537) (lf 2105537))) (node (node (lf 10738647188) (lf 7896134284241535614992) (lf 10738647188) (lf 10738647188)) (node (lf 864795044787683484) (lf 1004421474092253204) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1892551) (lf 7969840193544191967244) (lf 1892551) (lf 1892551)) (node (lf 3227955) (lf 9003074060844199149628) (lf 3227955) (lf 3227955))) (node (node (lf 1269911) (lf 900819985864507436) (lf 1269911) (lf 1269911)) (node (lf 12175328519691862294538) (lf 107764958855228) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1974511) (lf 990899680093896724) (lf 1974511) (lf 1974511)) (lf 3293533))) (node (node (node (lf 108861718642823) (lf 113260637044780) (lf 108861718642823) (lf 108861718642823)) (node (lf 1433745) (lf 900822185693216826) (lf 1433745) (lf 1433745)) (node (lf 135804116164807) (lf 76971182751752) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846135485) (lf 1098976173398310950) (lf 16846135485) (lf 16846135485))) (node (node (lf 10035389081661512712200) (lf 15033720916) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 135252682399894) (lf 6375800840) (lf 135252682399894) (lf 135252682399894)) (node (lf 778319) (lf 6272559594774731063308) (lf 778319) (lf 778319)) (node (lf 3227913) (lf 7969939293626715226162) (lf 3227913) (lf 3227913))) (node (node (lf 14698111123) (lf 981870486713892892) (lf 14698111123) (lf 14698111123)) (node (lf 11806492703664705568800) (lf 6375997476) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 2040009) (lf 1062926485121794060) (lf 2040009) (lf 2040009)) (node (lf 3375425) (lf 1098993770953605202) (lf 3375425) (lf 3375425))) (node (node (lf 12953329821) (lf 927851479636181036) (lf 12953329821) (lf 12953329821)) (node (lf 14832672909) (lf 122609640964178) (lf 14832672909) (lf 14832672909)) (node (lf 16846315699) (lf 108856349081636) (lf 16846315699) (lf 16846315699)) (lf 3457393))) (node (node (node (lf 11476787339) (lf 900827139937992756) (lf 11476787339) (lf 11476787339)) (node (lf 133602810945683) (lf 123158187900992) (lf 133602810945683) (lf 133602810945683)) (node (lf 136904298930391) (lf 108856349065224) (lf 136904298930391) (lf 136904298930391)) (node (lf 1153055660864929980) (lf 882803394908405802) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 14161207443) (lf 136354475827320) (lf 14161207443) (lf 14161207443)) (node (lf 103916399648923) (lf 765688908842614796) (lf 103916399648923) (lf 103916399648923)) (node (lf 106994141370981130044981282) (lf 1062926485121433612) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293461) (lf 108857020432440) (lf 3293461) (lf 3293461))) (node (node (lf 86322065875085) (lf 1008908581581832220) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217821735768226848834) (lf 134148203995174) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1941613) (lf 846758097832951828) (lf 1941613) (lf 1941613)) (node (lf 3244363) (lf 1098997064119550032) (lf 3244363) (lf 3244363))) (node (node (lf 10773348927599370608674) (lf 1008906383766503470) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 131405532684431) (lf 972886377539240006) (lf 131405532684431) (lf 131405532684431)) (node (lf 8121147479) (lf 891810587452260388) (lf 8121147479) (lf 8121147479)) (lf 3359103)))) (node (node (node (node (lf 1597573) (lf 123154966274064) (lf 1597573) (lf 1597573)) (node (lf 1053937981793255562) (lf 7600959377255090946100) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 133605092909203) (lf 122610311200848) (lf 133605092909203) (lf 133605092909203)) (node (lf 113643749955258445950812216) (lf 990895278289027108) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 9731940485) (lf 1116994973108994106) (lf 9731940485) (lf 9731940485)) (node (lf 31339638464533) (lf 981897974504915022) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510733373595) (lf 111055640920072) (lf 121510733373595) (lf 121510733373595)) (node (lf 2023647) (lf 1062957275608350762) (lf 2023647) (lf 2023647))) (node (node (lf 5838921751) (lf 7379517363785671557136) (lf 5838921751) (lf 5838921751)) (node (lf 35738221912093) (lf 122605479067668) (lf 35738221912093) (lf 35738221912093)) (node (lf 1941733) (lf 801717704855011340) (lf 1941733) (lf 1941733)) (node (lf 3162411) (lf 945863686504464444) (lf 3162411) (lf 3162411))) (node (node (lf 778273) (lf 837765192095219756) (lf 778273) (lf 778273)) (node (lf 48933166964745) (lf 1098983324385181746) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911055) (lf 7305757411287486660628) (lf 16040911055) (lf 16040911055)) (lf 3211609))) (node (node (node (lf 2483134469) (lf 123155771842588) (lf 2483134469) (lf 2483134469)) (node (lf 11068532865973856010252) (lf 9150485880549023481910) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 64327672045589) (lf 1099000919121363032) (lf 64327672045589) (lf 64327672045589)) (node (lf 2056411) (lf 129749620490276) (lf 2056411) (lf 2056411))) (node (node (lf 13892706443) (lf 981894680869027912) (lf 13892706443) (lf 13892706443)) (node (lf 134153036538004) (lf 1080987070501879898) (lf 134153036538004) (lf 134153036538004)) (node (lf 15101305051) (lf 115461874925576) (lf 15101305051) (lf 15101305051)) (node (lf 17248952545) (lf 846774591849726002) (lf 17248952545) (lf 17248952545))) (node (node (lf 14496825494) (lf 1080943082922999824) (lf 14496825494) (lf 14496825494)) (node (lf 516151) (lf 1098959680724262932) (lf 516151) (lf 516151)) (node (lf 1974503) (lf 891820487754694668) (lf 1974503) (lf 1974503)) (node (lf 3359031) (lf 1062958376864809030) (lf 3359031) (lf 3359031))) (node (node (lf 1237135) (lf 864793387331960876) (lf 1237135) (lf 1237135)) (node (lf 13893197963) (lf 1004423675799896124) (lf 13893197963) (lf 13893197963)) (node (lf 1990771) (lf 945837291111841812) (lf 1990771) (lf 1990771)) (lf 3162467))) (node (node (node (lf 9740205138888510980100) (lf 15033720876) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1974417) (lf 1008923976758116410) (lf 1974417) (lf 1974417)) (node (lf 8191327264458147414166) (lf 81366276538376) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17248919773) (lf 118753161838630) (lf 17248919773) (lf 17248919773))) (node (node (lf 1204243) (lf 136352529055828) (lf 1204243) (lf 1204243)) (node (lf 66524816023605) (lf 108858027065352) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827023) (lf 666609716033650700) (lf 1827023) (lf 1827023)) (node (lf 3178765) (lf 107764756480056) (lf 3178765) (lf 3178765))) (node (node (lf 8043618171440365453450) (lf 6715425576528734748700) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 581699) (lf 122610042732580) (lf 581699) (lf 581699)) (node (lf 7315742763) (lf 9002983962463372509196) (lf 7315742763) (lf 7315742763)) (node (lf 3506497) (lf 1062970471492714588) (lf 3506497) (lf 3506497))) (node (node (lf 1843361) (lf 1117002666804314156) (lf 1843361) (lf 1843361)) (node (lf 120959836651660) (lf 120959433171036) (lf 120959836651660) (lf 120959836651660)) (node (lf 66528306044981) (lf 93462246801444) (lf 66528306044981) (lf 66528306044981)) (lf 3178869))) (node (node (node (lf 13624500363) (lf 837769597188259894) (lf 13624500363) (lf 13624500363)) (node (lf 8929043885775664726162) (lf 1008926176184057920) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16711885015) (lf 134148203511816) (lf 16711885015) (lf 16711885015)) (node (lf 1056863) (lf 846770192461004842) (lf 1056863) (lf 1056863))) (node (node (lf 7748434236364146507923) (lf 1008892088101863440) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001260109995) (lf 107764958461964) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876163) (lf 107761535074316) (lf 1876163) (lf 1876163)) (node (lf 3473693) (lf 1098989367538040888) (lf 3473693) (lf 3473693))) (node (node (lf 88521223348365) (lf 1008911880116764700) (lf 88521223348365) (lf 88521223348365)) (node (lf 98531217821735768159698950) (lf 107763548807210) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1639371844329750572) (lf 8707628896098669903892) (lf 1639371844329750572) (lf 1639371844329750572)) (node (lf 3440975) (lf 8707836095766389784658) (lf 3440975) (lf 3440975))) (node (node (lf 30239724199943) (lf 1008919577906233390) (lf 30239724199943) (lf 30239724199943)) (node (lf 1071978770998018190) (lf 1098987168514957382) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16712130803) (lf 990889780730806308) (lf 16712130803) (lf 16712130803)) (lf 3473791))))) (node (node (node (node (node (lf 155653) (lf 810737552788455440) (lf 155653) (lf 155653)) (node (lf 1400875) (lf 6863008549512073887796) (lf 1400875) (lf 1400875)) (node (lf 62127843385361) (lf 1004421477716131914) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577880247) (lf 5369167908) (lf 16577880247) (lf 16577880247))) (node (node (lf 24740152582149) (lf 1080963977066709046) (lf 24740152582149) (lf 24740152582149)) (node (lf 31339638579237) (lf 7896134315027861192776) (lf 31339638579237) (lf 31339638579237)) (node (lf 1117015867454570696) (lf 107763548373000) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 115457138689183988937637950) (lf 1062942977796014122) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10182836931262867980292) (lf 123154966347792) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9224227824150619963546) (lf 76972189941772) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892515) (lf 765688906225369100) (lf 1892515) (lf 1892515)) (node (lf 3522847) (lf 134148203872312) (lf 3522847) (lf 3522847))) (node (node (lf 121508719730837) (lf 1008916278163341340) (lf 121508719730837) (lf 121508719730837)) (node (lf 118210990497927) (lf 1004423674591936554) (lf 118210990497927) (lf 118210990497927)) (node (lf 1974509) (lf 801722102901522452) (lf 1974509) (lf 1974509)) (lf 3293521))) (node (node (node (lf 1204363) (lf 1116982327450206224) (lf 1204363) (lf 1204363)) (node (lf 59926403964965) (lf 981883680853753908) (lf 59926403964965) (lf 59926403964965)) (node (lf 1089990970752647314) (lf 1004421478253002834) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136905775554777) (lf 115461874925604) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1140973579) (lf 105564055699520) (lf 1140973579) (lf 1140973579)) (node (lf 64325524299797) (lf 1080987069696573518) (lf 64325524299797) (lf 64325524299797)) (node (lf 9224371956933029675210) (lf 129749620293640) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105473) (lf 1062942977796210730) (lf 2105473) (lf 2105473))) (node (node (lf 12282159251) (lf 7379562399781945344016) (lf 12282159251) (lf 12282159251)) (node (lf 103916399665309) (lf 891794096455729172) (lf 103916399665309) (lf 103916399665309)) (node (lf 16443547845) (lf 76971183112204) (lf 16443547845) (lf 16443547845)) (node (lf 3457325) (lf 909830484191166524) (lf 3457325) (lf 3457325))) (node (node (lf 778263) (lf 864790088797028396) (lf 778263) (lf 778263)) (node (lf 14564270279) (lf 108858027065400) (lf 14564270279) (lf 14564270279)) (node (lf 62129856946257) (lf 8117414150532183326740) (lf 62129856946257) (lf 62129856946257)) (lf 3440987))) (node (node (node (lf 107762072780933) (lf 100066497314860) (lf 107762072780933) (lf 107762072780933)) (node (lf 11142328850567594819598) (lf 1008926175512969270) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 103367511432038939215151126) (lf 1099008066416705644) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846250171) (lf 1099008059235991588) (lf 16846250171) (lf 16846250171))) (node (node (lf 1187857) (lf 123159127375907) (lf 1187857) (lf 1187857)) (node (lf 30239992635415) (lf 12818571320) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832853149) (lf 108857020432392) (lf 14832853149) (lf 14832853149)) (node (lf 3219847) (lf 1098986073164251186) (lf 3219847) (lf 3219847))) (node (node (lf 6107144219) (lf 1117015862554853392) (lf 6107144219) (lf 6107144219)) (node (lf 1564847) (lf 14965735460) (lf 1564847) (lf 1564847)) (node (lf 1974501) (lf 1098986070614114316) (lf 1974501) (lf 1974501)) (node (lf 3277113) (lf 118760409858128) (lf 3277113) (lf 3277113))) (node (node (lf 8191210140627507527822) (lf 1080966172666970156) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14832722117) (lf 111063828521034) (lf 14832722117) (lf 14832722117)) (node (lf 16577896691) (lf 9002956945263654748180) (lf 16577896691) (lf 16577896691)) (lf 3260781))) (node (node (node (lf 2885787659) (lf 900827139535339566) (lf 2885787659) (lf 2885787659)) (node (lf 92487031319406406334308386) (lf 900825484228100160) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 48934106603593) (lf 81369229328392) (lf 48934106603593) (lf 48934106603593)) (node (lf 16443482301) (lf 118760409858086) (lf 16443482301) (lf 16443482301))) (node (node (lf 3422740499) (lf 123159933640794) (lf 3422740499) (lf 3422740499)) (node (lf 67624059232299) (lf 118753631862792) (lf 67624059232299) (lf 67624059232299)) (node (lf 1153045214564909216) (lf 76969572335628) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3375377) (lf 108864805060664) (lf 3375377) (lf 3375377))) (node (node (lf 51131384569869) (lf 8855247889082935050268) (lf 51131384569869) (lf 51131384569869)) (node (lf 1663171) (lf 134155384815652) (lf 1663171) (lf 1663171)) (node (lf 15906726059) (lf 846758097832935444) (lf 15906726059) (lf 15906726059)) (node (lf 3227975) (lf 1098987168514834502) (lf 3227975) (lf 3227975))) (node (node (lf 303139) (lf 981902372551442476) (lf 303139) (lf 303139)) (node (lf 1695823) (lf 134153573490804) (lf 1695823) (lf 1695823)) (node (lf 16712114419) (lf 972870983906312228) (lf 16712114419) (lf 16712114419)) (lf 3375481)))) (node (node (node (node (lf 155655) (lf 878307490117713936) (lf 155655) (lf 155655)) (node (lf 90068884532266470469812234) (lf 7084387492795500675124) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 47834460741651) (lf 1098989367538212938) (lf 47834460741651) (lf 47834460741651)) (node (lf 9150697582724241866934) (lf 134148203675684) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9887652997286160605194) (lf 900827140340645946) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 64325524299827) (lf 123158724771912) (lf 64325524299827) (lf 64325524299827)) (node (lf 51133398212635) (lf 846774590507466760) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105567) (lf 7969840210036866383914) (lf 2105567) (lf 2105567))) (node (node (lf 12147925139) (lf 7084360451406527102992) (lf 12147925139) (lf 12147925139)) (node (lf 35738222026797) (lf 972854491702034444) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990851) (lf 765688907835981836) (lf 1990851) (lf 1990851)) (node (lf 3260709) (lf 1098997064119550008) (lf 3260709) (lf 3260709))) (node (node (lf 8117414157133615939732) (lf 1080949679992766492) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 7896134315035445444742) (lf 1004406082942500914) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584210991) (lf 891794094777892884) (lf 7584210991) (lf 7584210991)) (lf 3277139))) (node (node (node (lf 1597587) (lf 837759151358033948) (lf 1597587) (lf 1597587)) (node (lf 33538124849165) (lf 1008926175378751540) (lf 33538124849165) (lf 33538124849165)) (node (lf 48933972369429) (lf 1098993770618060882) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712114393) (lf 134153572876324) (lf 16712114393) (lf 16712114393))) (node (node (lf 3154239495) (lf 123158390112320) (lf 3154239495) (lf 3154239495)) (node (lf 134702859460787) (lf 1080983764853276756) (lf 134702859460787) (lf 134702859460787)) (node (lf 9224371956382669815962) (lf 103359462211592) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105593) (lf 846774590507515954) (lf 2105593) (lf 2105593))) (node (node (lf 14429905047) (lf 900799095949033488) (lf 14429905047) (lf 14429905047)) (node (lf 12953559221) (lf 122605479264276) (lf 12953559221) (lf 12953559221)) (node (lf 6912794663) (lf 882808890453360652) (lf 6912794663) (lf 6912794663)) (node (lf 3457327) (lf 1098981670956695612) (lf 3457327) (lf 3457327))) (node (node (lf 1319055) (lf 1080962874132037676) (lf 1319055) (lf 1319055)) (node (lf 12175328519692063694914) (lf 122610311200824) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1657395039200723024) (lf 107762072289300) (lf 1657395039200723024) (lf 1657395039200723024)) (lf 3195229))) (node (node (node (lf 4765048839) (lf 105564055535660) (lf 4765048839) (lf 4765048839)) (node (lf 131403384971407) (lf 864793388674187322) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311441748119) (lf 846753699786227720) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846332093) (lf 107763548373030) (lf 16846332093) (lf 16846332093))) (node (node (lf 10035172900632860393480) (lf 1080977171206242382) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 104465887019158) (lf 76972189384712) (lf 104465887019158) (lf 104465887019158)) (node (lf 1826911) (lf 1062968266563715080) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 9002920932959310135346) (lf 3350935) (lf 3350935))) (node (node (lf 10537361547) (lf 864776894657429532) (lf 10537361547) (lf 10537361547)) (node (lf 11806492703664705601592) (lf 14966882340) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16712081609) (lf 945832893065330700) (lf 16712081609) (lf 16712081609)) (node (lf 3440955) (lf 972892981387001938) (lf 3440955) (lf 3440955))) (node (node (lf 4362346513) (lf 123158187737132) (lf 4362346513) (lf 4362346513)) (node (lf 14832722061) (lf 14966882384) (lf 14832722061) (lf 14832722061)) (node (lf 16577880275) (lf 93461307244580) (lf 16577880275) (lf 16577880275)) (lf 3375473))) (node (node (node (lf 10403029131) (lf 819754099167117364) (lf 10403029131) (lf 10403029131)) (node (lf 100617462112403) (lf 9150485886046581620800) (lf 100617462112403) (lf 100617462112403)) (node (lf 1549287205854937160) (lf 3758391304) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 1153058959936684220) (lf 134148203872294) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 12013707411) (lf 131956428636227) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550665754) (lf 134148203995144) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 876647) (lf 76971182948364) (lf 876647) (lf 876647)) (node (lf 3490065) (lf 120959433146424) (lf 3490065) (lf 3490065))) (node (node (lf 85837127663781805736280076) (lf 7084387479601361141788) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1026930679425286276) (lf 6375997478) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16846250155) (lf 1062930883167944724) (lf 16846250155) (lf 16846250155)) (node (lf 3490121) (lf 1098993765584617552) (lf 3490121) (lf 3490121))) (node (node (lf 1400995) (lf 136354475212844) (lf 1400995) (lf 1400995)) (node (lf 131405532717255) (lf 108858027147334) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443547829) (lf 97860293378084) (lf 16443547829) (lf 16443547829)) (lf 3187075)))) (node (node (node (node (lf 1138821) (lf 89619862028304) (lf 1138821) (lf 1138821)) (node (lf 129204361715851) (lf 7600923348458071916596) (lf 129204361715851) (lf 129204361715851)) (node (lf 102158438020455122562727954) (lf 118753631862864) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66528305946681) (lf 103359462211620) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 9731940491) (lf 981886984287633466) (lf 9731940491) (lf 9731940491)) (node (lf 33538930286629) (lf 1080987069293920328) (lf 33538930286629) (lf 33538930286629)) (node (lf 138003542139091) (lf 103358120001544) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056415) (lf 107763548684330) (lf 2056415) (lf 2056415))) (node (node (lf 810733704834072708) (lf 1008905282241593360) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 33539064438813) (lf 1098955282677751820) (lf 33539064438813) (lf 33539064438813)) (node (lf 7852630117) (lf 9002776796880513089548) (lf 7852630117) (lf 7852630117)) (node (lf 3211559) (lf 891820490975920188) (lf 3211559) (lf 3211559))) (node (node (lf 270363) (lf 1117015863360159772) (lf 270363) (lf 270363)) (node (lf 1646665) (lf 1004413779524010034) (lf 1646665) (lf 1646665)) (node (lf 16175194319) (lf 1062930883168108564) (lf 16175194319) (lf 16175194319)) (lf 3490135))) (node (node (node (lf 1409359877) (lf 981874339434151964) (lf 1409359877) (lf 1409359877)) (node (lf 11068316684945203691532) (lf 864791189650931766) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 64327672078421) (lf 1062968266563772504) (lf 64327672078421) (lf 64327672078421)) (node (lf 8255135803) (lf 1098987168514752548) (lf 8255135803) (lf 8255135803))) (node (node (lf 11745239183) (lf 1116999922857476160) (lf 11745239183) (lf 11745239183)) (node (lf 134153036538034) (lf 1008926177660452950) (lf 134153036538034) (lf 134153036538034)) (node (lf 1567303803656110108) (lf 1098981670956531720) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 17249018097) (lf 990889780730855474) (lf 17249018097) (lf 17249018097))) (node (node (lf 118757994446996) (lf 1008919575892967440) (lf 118757994446996) (lf 118757994446996)) (node (lf 1564735) (lf 990873288258060308) (lf 1564735) (lf 1564735)) (node (lf 16040911047) (lf 8117414146134136815628) (lf 16040911047) (lf 16040911047)) (node (lf 3309875) (lf 108864805142598) (lf 3309875) (lf 3309875))) (node (node (lf 1269903) (lf 963870381587218476) (lf 1269903) (lf 1269903)) (node (lf 99740291233317385788735498) (lf 107764756766780) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17248952557) (lf 1098986071150985236) (lf 17248952557) (lf 17248952557)) (lf 3342685))) (node (node (node (lf 40133315338247) (lf 10939433004) (lf 40133315338247) (lf 40133315338247)) (node (lf 1974447) (lf 1008919578711539770) (lf 1974447) (lf 1974447)) (node (lf 118211661586583) (lf 972854491231649800) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248985325) (lf 103358120001574) (lf 17248985325) (lf 17248985325))) (node (node (lf 9731956877) (lf 15033073731) (lf 9731956877) (lf 9731956877)) (node (lf 35737953558581) (lf 13154902024) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843423) (lf 6567707499954620760076) (lf 1843423) (lf 1843423)) (node (lf 3260681) (lf 8117540267814424346674) (lf 3260681) (lf 3260681))) (node (node (lf 12550627467) (lf 123155771654172) (lf 12550627467) (lf 12550627467)) (node (lf 12953559201) (lf 14965932068) (lf 12953559201) (lf 12953559201)) (node (lf 1117024664420122824) (lf 1098955282677628940) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3408193) (lf 990910678431400024) (lf 3408193) (lf 3408193))) (node (node (lf 15100813469) (lf 109956800512044) (lf 15100813469) (lf 15100813469)) (node (lf 15906414733) (lf 118760409915480) (lf 15906414733) (lf 15906414733)) (node (lf 16309182643) (lf 5369020452) (lf 16309182643) (lf 16309182643)) (lf 3482023))) (node (node (node (lf 13624270987) (lf 123157383241780) (lf 13624270987) (lf 13624270987)) (node (lf 133603213631667) (lf 1080969471202066496) (lf 133603213631667) (lf 133603213631667)) (node (lf 15101272279) (lf 5369004040) (lf 15101272279) (lf 15101272279)) (node (lf 1056891) (lf 7969795174040592597034) (lf 1056891) (lf 1056891))) (node (node (lf 12013756563) (lf 1117024659922944112) (lf 12013756563) (lf 12013756563)) (node (lf 103916399583387) (lf 1004396184787566604) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892581) (lf 1098955282677268492) (lf 1892581) (lf 1892581)) (node (lf 3375389) (lf 972886377069330488) (lf 3375389) (lf 3375389))) (node (node (lf 103914386186389) (lf 8855274910680699322396) (lf 103914386186389) (lf 103914386186389)) (node (lf 98530627489893313900199942) (lf 801734198536060970) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1639371844329750628) (lf 1098959680723795988) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3260747) (lf 1098999263142838352) (lf 3260747) (lf 3260747))) (node (node (lf 10773348923200854310916) (lf 1008908582789791790) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1071978770998051014) (lf 1004421477447696454) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8121147447) (lf 909824986230177828) (lf 8121147447) (lf 8121147447)) (lf 3383707)))) (node (node (node (node (lf 1138823) (lf 123156242235408) (lf 1138823) (lf 1138823)) (node (lf 1053944578863022218) (lf 1008916279773954100) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 133605361344659) (lf 129755190755408) (lf 133605361344659) (lf 133605361344659)) (node (lf 13872496543863466033208) (lf 1062952873400696868) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10537279629) (lf 900825489529700416) (lf 10537279629) (lf 10537279629)) (node (lf 64325255864357) (lf 123159127425102) (lf 64325255864357) (lf 64325255864357)) (node (lf 138003407855819) (lf 5369167880) (lf 138003407855819) (lf 138003407855819)) (node (lf 2023615) (lf 1098986072627380266) (lf 2023615) (lf 2023615))) (node (node (lf 1237139) (lf 1008906381753237520) (lf 1237139) (lf 1237139)) (node (lf 33538661785629) (lf 1004406080929234964) (lf 33538661785629) (lf 33538661785629)) (node (lf 2007269) (lf 7969795157547918180364) (lf 2007269) (lf 2007269)) (node (lf 3195179) (lf 972885284268736572) (lf 3195179) (lf 3195179))) (node (node (lf 221207) (lf 864786790262095916) (lf 221207) (lf 221207)) (node (lf 48933703852041) (lf 122608163455032) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911023) (lf 7453331363877431509012) (lf 16040911023) (lf 16040911023)) (lf 3277145))) (node (node (node (lf 2483200005) (lf 123158389817372) (lf 2483200005) (lf 2483200005)) (node (lf 1433647) (lf 1008919578443104310) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 1062972122370768988) (lf 1761367) (lf 1761367)) (node (lf 2056379) (lf 134148203872292) (lf 2056379) (lf 2056379))) (node (node (lf 11745222791) (lf 123158725419080) (lf 11745222791) (lf 11745222791)) (node (lf 1499191) (lf 1117015867520909402) (lf 1499191) (lf 1499191)) (node (lf 15101305051) (lf 118760409858056) (lf 15101305051) (lf 15101305051)) (node (lf 17248821441) (lf 9002857882564526833714) (lf 17248821441) (lf 17248821441))) (node (node (lf 14496825492) (lf 1008923973939544080) (lf 14496825492) (lf 14496825492)) (node (lf 516143) (lf 1099000914557960212) (lf 516143) (lf 516143)) (node (lf 16711999689) (lf 107761535418380) (lf 16711999689) (lf 16711999689)) (node (lf 3424567) (lf 1098987173883838534) (lf 3424567) (lf 3424567))) (node (node (lf 1564823) (lf 900822184887795756) (lf 1564823) (lf 1564823)) (node (lf 15772377291) (lf 108864806051910) (lf 15772377291) (lf 15772377291)) (node (lf 7852679251) (lf 990873288056635412) (lf 7852679251) (lf 7852679251)) (lf 3309923))) (node (node (node (lf 1188989884648439812) (lf 15033983020) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 131954281660560) (lf 1008926175781404730) (lf 131954281660560) (lf 131954281660560)) (node (lf 9076798002144061571222) (lf 801722100888010760) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17248919741) (lf 107764756480038) (lf 17248919741) (lf 17248919741))) (node (node (lf 1543675923) (lf 123159664943190) (lf 1543675923) (lf 1543675923)) (node (lf 1405189058262908980) (lf 111057050353672) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1153045214564942040) (lf 8707529812508821061644) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195149) (lf 103359462211640) (lf 3195149) (lf 3195149))) (node (node (lf 1286173) (lf 6862999529118679597084) (lf 1286173) (lf 1286173)) (node (lf 614467) (lf 122610311200804) (lf 614467) (lf 614467)) (node (lf 7181262891) (lf 9003074034455920082956) (lf 7181262891) (lf 7181262891)) (node (lf 3522881) (lf 1098999268511744092) (lf 3522881) (lf 3522881))) (node (node (lf 12953329809) (lf 113255335444524) (lf 12953329809) (lf 12953329809)) (node (lf 129755929673868) (lf 122610312052828) (lf 129755929673868) (lf 129755929673868)) (node (lf 66528305913909) (lf 846770192460890148) (lf 66528305913909) (lf 66528305913909)) (lf 3277173))) (node (node (node (lf 7453250302387237781643) (lf 864791194952532022) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8929061900174174208146) (lf 8855419045659984740416) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 136904298930377) (lf 13153648648) (lf 136904298930377) (lf 136904298930377)) (node (lf 1007727) (lf 107763548487722) (lf 1007727) (lf 1007727))) (node (node (lf 1220629) (lf 864770297587662864) (lf 1220629) (lf 1220629)) (node (lf 138001260109979) (lf 107761535541260) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876131) (lf 76971182964748) (lf 1876131) (lf 1876131)) (node (lf 3490077) (lf 115454224498744) (lf 3490077) (lf 3490077))) (node (node (lf 121506840682645) (lf 8855301932278463594524) (lf 121506840682645) (lf 121506840682645)) (node (lf 118211393167559) (lf 122608701227050) (lf 118211393167559) (lf 118211393167559)) (node (lf 1639370194860933164) (lf 9002776801278559600660) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3490127) (lf 9002984000946279481426) (lf 3490127) (lf 3490127))) (node (node (lf 56628540203047) (lf 123156979941422) (lf 56628540203047) (lf 56628540203047)) (node (lf 8781650092016033906830) (lf 1099000917913403462) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130791) (lf 1062947375842476068) (lf 16712130791) (lf 16712130791)) (lf 3506559))))) (node (node (node (node (node (lf 286725) (lf 819744752043212816) (lf 286725) (lf 286725)) (node (lf 32438747504683) (lf 7084369478396991160372) (lf 32438747504683) (lf 32438747504683)) (node (lf 1513254010252492816) (lf 990902975072010314) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 16577781975) (lf 118753161838628) (lf 16577781975) (lf 16577781975))) (node (node (lf 24740957921293) (lf 1116992774085738550) (lf 24740957921293) (lf 24740957921293)) (node (lf 31339638579221) (lf 1008919579651063880) (lf 31339638579221) (lf 31339638579221)) (node (lf 1794139) (lf 93463857414152) (lf 1794139) (lf 1794139)) (node (lf 2105595) (lf 1098971775351849002) (lf 2105595) (lf 2105595))) (node (node (lf 10182981059645083369476) (lf 1116971880478507024) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9224227823600260169882) (lf 122604942393356) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990891) (lf 6936741460621285212172) (lf 1990891) (lf 1990891)) (node (lf 3178789) (lf 990907372917112888) (lf 3178789) (lf 3178789))) (node (node (lf 121508719730829) (lf 9150485866255372320796) (lf 121508719730829) (lf 121508719730829)) (node (lf 127008023109831) (lf 1062954526829281322) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941733) (lf 9002812830075578630164) (lf 1941733) (lf 1941733)) (lf 3342673))) (node (node (node (lf 1335435) (lf 89620667007004) (lf 1335435) (lf 1335435)) (node (lf 33538124898317) (lf 123157382594612) (lf 33538124898317) (lf 33538124898317)) (node (lf 8929206034056095482002) (lf 990907373118521426) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130777) (lf 118760409858084) (lf 16712130777) (lf 16712130777))) (node (node (lf 3154255887) (lf 963877535526600768) (lf 3154255887) (lf 3154255887)) (node (lf 64324987297813) (lf 1117015866715603022) (lf 64324987297813) (lf 64324987297813)) (node (lf 8191345281055680184474) (lf 134148203675656) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658034801) (lf 1098971775352045610) (lf 8658034801) (lf 8658034801))) (node (node (lf 14429642899) (lf 8043645186436697161744) (lf 14429642899) (lf 14429642899)) (node (lf 12685107381) (lf 1004411578487455764) (lf 12685107381) (lf 12685107381)) (node (lf 1892455) (lf 972854491232010252) (lf 1892455) (lf 1892455)) (node (lf 3359023) (lf 972880879511273532) (lf 3359023) (lf 3359023))) (node (node (lf 86441664369572614215221262) (lf 900818886352863276) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14564270277) (lf 122609640030264) (lf 14564270277) (lf 14564270277)) (node (lf 1657395039200723052) (lf 8707709960891962720276) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3473755))) (node (node (node (lf 1543577607) (lf 100060054863916) (lf 1543577607) (lf 1543577607)) (node (lf 11745452175) (lf 1080987068085960758) (lf 11745452175) (lf 11745452175)) (node (lf 103367511432038939215052822) (lf 76968229961736) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846119099) (lf 801734195516096550) (lf 16846119099) (lf 16846119099))) (node (node (lf 44531361898505) (lf 123159128072270) (lf 44531361898505) (lf 44531361898505)) (node (lf 65424633258023) (lf 13154902111) (lf 65424633258023) (lf 65424633258023)) (node (lf 1843421) (lf 118753162035208) (lf 1843421) (lf 1843421)) (node (lf 3227907) (lf 891810588123512882) (lf 3227907) (lf 3227907))) (node (node (lf 3959644179) (lf 810733698323677212) (lf 3959644179) (lf 3959644179)) (node (lf 1581121) (lf 122608163455012) (lf 1581121) (lf 1581121)) (node (lf 16711983305) (lf 891789697402585100) (lf 16711983305) (lf 16711983305)) (node (lf 3309881) (lf 120959433146448) (lf 3309881) (lf 3309881))) (node (node (lf 1318945) (lf 1116994970222805036) (lf 1318945) (lf 1318945)) (node (lf 15906463941) (lf 122609104093258) (lf 15906463941) (lf 15906463941)) (node (lf 16846332147) (lf 8117540251321749930004) (lf 16846332147) (lf 16846332147)) (lf 3309933))) (node (node (node (lf 5033271307) (lf 95668451049518) (lf 5033271307) (lf 5033271307)) (node (lf 92487031301390908245950482) (lf 8043681241621995257920) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 66526426882133) (lf 1098959680723648520) (lf 66526426882133) (lf 66526426882133)) (node (lf 15906611389) (lf 129755526299686) (lf 15906611389) (lf 15906611389))) (node (node (lf 5570453523) (lf 1117012565295038554) (lf 5570453523) (lf 5570453523)) (node (lf 32439015923739) (lf 120952655151112) (lf 32439015923739) (lf 32439015923739)) (node (lf 843877) (lf 846753699786424332) (lf 843877) (lf 843877)) (node (lf 3408145) (lf 13153992760) (lf 3408145) (lf 3408145))) (node (node (lf 85835946946058649289785356) (lf 7084369465202851627036) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1728707) (lf 93464864047142) (lf 1728707) (lf 1728707)) (node (lf 16040943819) (lf 107762071928852) (lf 16040943819) (lf 16040943819)) (node (lf 3260743) (lf 972888576092667978) (lf 3260743) (lf 3260743))) (node (node (lf 319523) (lf 123159664312364) (lf 319523) (lf 319523)) (node (lf 44535523139655) (lf 134153572876383) (lf 44535523139655) (lf 44535523139655)) (node (lf 16443662517) (lf 990885382684229668) (lf 16443662517) (lf 16443662517)) (lf 3424633)))) (node (node (node (node (lf 155659) (lf 900809545336029200) (lf 155659) (lf 155659)) (node (lf 90068884532267569981440010) (lf 837768492375031860) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 102158438020456222141603906) (lf 1099000918181838922) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2039929) (lf 107764756480036) (lf 2039929) (lf 2039929))) (node (node (lf 9887652997285959254020) (lf 927843788759089210) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 29140480991253) (lf 1080973869248577608) (lf 29140480991253) (lf 29140480991253)) (node (lf 104575551798932480008470554) (lf 107764085309448) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2105535) (lf 8117414162626811232298) (lf 2105535) (lf 2105535))) (node (node (lf 10537312389) (lf 7379508356586416799760) (lf 10537312389) (lf 10537312389)) (node (lf 35738222026781) (lf 1004421473555382284) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990819) (lf 7969759128750899150860) (lf 1990819) (lf 1990819)) (node (lf 3309861) (lf 1062970465587003448) (lf 3309861) (lf 3309861))) (node (node (lf 8117414157133615939724) (lf 1008923974744850460) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8486430125394151096454) (lf 107764958773298) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449731119) (lf 909808493555810324) (lf 7449731119) (lf 7449731119)) (lf 3342675))) (node (node (node (lf 7158066364012550996100) (lf 864780749122306076) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59927477723173) (lf 1080987067951743028) (lf 59927477723173) (lf 59927477723173)) (node (lf 64327672045651) (lf 1098993765584724050) (lf 64327672045651) (lf 64327672045651)) (node (lf 17249018073) (lf 108857020432420) (lf 17249018073) (lf 17249018073))) (node (node (lf 5301985295) (lf 1080969474624847936) (lf 5301985295) (lf 5301985295)) (node (lf 134702322573461) (lf 131956428636244) (lf 134702322573461) (lf 134702322573461)) (node (lf 1810525) (lf 945859281344233480) (lf 1810525) (lf 1810525)) (node (lf 2105585) (lf 107764085358642) (lf 2105585) (lf 2105585))) (node (node (lf 14563860629) (lf 1008916277358034960) (lf 14563860629) (lf 14563860629)) (node (lf 12953559197) (lf 945837291984273428) (lf 12953559197) (lf 12953559197)) (node (lf 1958119) (lf 846753701128798220) (lf 1958119) (lf 1958119)) (node (lf 3506479) (lf 8707836083671761879100) (lf 3506479) (lf 3506479))) (node (node (lf 1564833) (lf 837769590141796396) (lf 1564833) (lf 1564833)) (node (lf 12175256455500754599946) (lf 134148203995192) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1657395039200706640) (lf 945863683820109844) (lf 1657395039200706640) (lf 1657395039200706640)) (lf 3244381))) (node (node (node (lf 13355835527) (lf 109962102112300) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664260750) (lf 1008911882130030650) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804250415303) (lf 107761534861320) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846266589) (lf 1062942977795899430) (lf 16846266589) (lf 16846266589))) (node (node (lf 10035389081661512728588) (lf 117660831105108) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 135252682399922) (lf 81370235961352) (lf 135252682399922) (lf 135252682399922)) (node (lf 778331) (lf 1099008059235991560) (lf 778331) (lf 778331)) (node (lf 3178761) (lf 972875381953134642) (lf 3178761) (lf 3178761))) (node (node (lf 12550643867) (lf 900805692213264412) (lf 12550643867) (lf 12550643867)) (node (lf 96718788228421268288241696) (lf 122609103093796) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 2040049) (lf 972854491232206860) (lf 2040049) (lf 2040049)) (node (lf 3506491) (lf 990907379896516690) (lf 3506491) (lf 3506491))) (node (node (lf 1319069) (lf 1080969471201902636) (lf 1319069) (lf 1319069)) (node (lf 15906463885) (lf 115461875818578) (lf 15906463885) (lf 15906463885)) (node (lf 16577880243) (lf 103358119854116) (lf 16577880243) (lf 16577880243)) (lf 3408241))) (node (node (node (lf 11476770955) (lf 837768497676632116) (lf 11476770955) (lf 11476770955)) (node (lf 133602945179827) (lf 1008919579114192960) (lf 133602945179827) (lf 133602945179827)) (node (lf 1549304248486510676) (lf 103358119837704) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 1153058959399813308) (lf 801734195918815274) (lf 1153058959399813308) (lf 1153058959399813308))) (node (node (lf 14161191059) (lf 131956429316208) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550600218) (lf 122604942032908) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942183) (lf 972854491231846412) (lf 942183) (lf 942183)) (node (lf 3195157) (lf 129755526299704) (lf 3195157) (lf 3195157))) (node (node (lf 85837127663780156267462668) (lf 7379535384781250838556) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1630279) (lf 122610311200806) (lf 1630279) (lf 1630279)) (node (lf 15772246187) (lf 1098959680723779604) (lf 15772246187) (lf 15772246187)) (node (lf 3162443) (lf 990910671452045392) (lf 3162443) (lf 3162443))) (node (node (lf 1466531) (lf 810743596075876398) (lf 1466531) (lf 1466531)) (node (lf 113813078204559) (lf 122608834707526) (lf 113813078204559) (lf 113813078204559)) (node (lf 1117027414004498612) (lf 846774590507466788) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 3219847)))) (node (node (node (node (lf 1204357) (lf 963859940119330832) (lf 1204357) (lf 1204357)) (node (lf 837765199679471754) (lf 864790090139303988) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 102158438020456222074355730) (lf 122610042732624) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13872528070710259515480) (lf 945859281344233508) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 10537246859) (lf 123157785894970) (lf 10537246859) (lf 10537246859)) (node (lf 33538930286613) (lf 1117015866312949832) (lf 33538930286613) (lf 33538930286613)) (node (lf 121510733439131) (lf 13153796104) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056383) (lf 972885283060777002) (lf 2056383) (lf 2056383))) (node (node (lf 1237015) (lf 8855247882485865283600) (lf 1237015) (lf 1237015)) (node (lf 35738221977645) (lf 1099000914021089292) (lf 35738221977645) (lf 35738221977645)) (node (lf 7315693605) (lf 801717703244398604) (lf 7315693605) (lf 7315693605)) (node (lf 3309863) (lf 909834889485434940) (lf 3309863) (lf 3309863))) (node (node (lf 270359) (lf 810743593928343596) (lf 270359) (lf 270359)) (node (lf 48933703852103) (lf 97862910869554) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040943823) (lf 1098959680723943444) (lf 16040943823) (lf 16040943823)) (lf 3539287))) (node (node (node (lf 2483101701) (lf 123155771580444) (lf 2483101701) (lf 2483101701)) (node (lf 11068532865973856059428) (lf 1008911881861595190) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 51133264076821) (lf 1062972122102333528) (lf 51133264076821) (lf 51133264076821)) (node (lf 2056435) (lf 118753162035236) (lf 2056435) (lf 2056435))) (node (node (lf 13892722831) (lf 109964249694280) (lf 13892722831) (lf 13892722831)) (node (lf 134152566751380) (lf 1080987070233444438) (lf 134152566751380) (lf 134152566751380)) (node (lf 191321265094684) (lf 108864805060616) (lf 191321265094684) (lf 191321265094684)) (node (lf 17249018081) (lf 1062947375842525234) (lf 17249018081) (lf 17249018081))) (node (node (lf 118757994446996) (lf 981863889644453904) (lf 118757994446996) (lf 118757994446996)) (node (lf 532543) (lf 1004423673115541524) (lf 532543) (lf 532543)) (node (lf 16577781959) (lf 8707709956493916209164) (lf 16577781959) (lf 16577781959)) (node (lf 3326259) (lf 945864786552963142) (lf 3326259) (lf 3326259))) (node (node (lf 1564827) (lf 123157516566572) (lf 1564827) (lf 1564827)) (node (lf 14698537163) (lf 122608701374524) (lf 14698537163) (lf 14698537163)) (node (lf 1974509) (lf 9002902902068126203924) (lf 1974509) (lf 1974509)) (lf 3318163))) (node (node (node (lf 40133315338245) (lf 117658683621420) (lf 40133315338245) (lf 40133315338245)) (node (lf 1581201) (lf 123157785247802) (lf 1581201) (lf 1581201)) (node (lf 135804116066455) (lf 1062926485121237000) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248985309) (lf 13153796134) (lf 17248985309) (lf 17248985309))) (node (node (lf 10805715085) (lf 15033983060) (lf 10805715085) (lf 10805715085)) (node (lf 66524279136309) (lf 13154115592) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827035) (lf 666609714423037964) (lf 1827035) (lf 1827035)) (node (lf 3293449) (lf 9003001997752602951730) (lf 3293449) (lf 3293449))) (node (node (lf 14698111115) (lf 1080949679992438812) (lf 14698111115) (lf 14698111115)) (node (lf 17248559293) (lf 122609640030244) (lf 17248559293) (lf 17248559293)) (node (lf 1925227) (lf 9002956940865608237068) (lf 1925227) (lf 1925227)) (node (lf 3440961) (lf 1062968272469459032) (lf 3440961) (lf 3440961))) (node (node (lf 1319057) (lf 981894675969933356) (lf 1319057) (lf 1319057)) (node (lf 15906611341) (lf 122610043617368) (lf 15906611341) (lf 15906611341)) (node (lf 9224480056519836713138) (lf 118753161691172) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3506545))) (node (node (node (lf 11476885643) (lf 123158390014004) (lf 11476885643) (lf 11476885643)) (node (lf 6863008549520194945170) (lf 1116998268757901376) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 136903762043081) (lf 118753161674760) (lf 136903762043081) (lf 136903762043081)) (node (lf 1056887) (lf 8707664936990316838954) (lf 1056887) (lf 1056887))) (node (node (lf 14161240211) (lf 6641530507245635469328) (lf 14161240211) (lf 14161240211)) (node (lf 138001394393259) (lf 860285394758287372) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925349) (lf 765688905285812236) (lf 1925349) (lf 1925349)) (node (lf 3391773) (lf 1098987168514752568) (lf 3391773) (lf 3391773))) (node (node (lf 121506572230805) (lf 7379562406379015110684) (lf 121506572230805) (lf 121506572230805)) (node (lf 98531217785703672605851654) (lf 93464864161834) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13429734148749317144620) (lf 765693304271880212) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3342667) (lf 1099008059235991632) (lf 3342667) (lf 3342667))) (node (node (lf 10773348927598900822020) (lf 1008911881324724270) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 999912930287337614) (lf 990900776048754758) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7986798679) (lf 97861903990820) (lf 7986798679) (lf 7986798679)) (lf 3408255)))) (node (node (node (node (lf 1204359) (lf 123154966536208) (lf 1204359) (lf 1204359)) (node (lf 8633913991695749628042) (lf 8855337974269622157364) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1089990970954113218) (lf 129749620613200) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13872528070710259286072) (lf 1098981670956531748) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 10537246853) (lf 900827140743299136) (lf 10537246853) (lf 10537246853)) (node (lf 64325255864341) (lf 1008923978100293710) (lf 64325255864341) (lf 64325255864341)) (node (lf 120410684874907) (lf 115454224302088) (lf 120410684874907) (lf 120410684874907)) (node (lf 1958111) (lf 8707755008982864412714) (lf 1958111) (lf 1958111))) (node (node (lf 1237127) (lf 9150404794865009737744) (lf 1237127) (lf 1237127)) (node (lf 106115557187765) (lf 107764958527508) (lf 106115557187765) (lf 106115557187765)) (node (lf 1876165) (lf 9002812825677532119052) (lf 1876165) (lf 1876165)) (node (lf 3244331) (lf 1062957276816310332) (lf 3244331) (lf 3244331))) (node (node (lf 221199) (lf 123156979630124) (lf 221199) (lf 221199)) (node (lf 1477229061658452038) (lf 13154902072) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 16040714415) (lf 846758099175309332) (lf 16040714415) (lf 16040714415)) (lf 3293529))) (node (node (node (lf 10000375941) (lf 1116982328255512604) (lf 10000375941) (lf 10000375941)) (node (lf 25841409253391) (lf 123157516812342) (lf 25841409253391) (lf 25841409253391)) (node (lf 48934106587207) (lf 1098999263142862940) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846315739) (lf 1062968266563715108) (lf 16846315739) (lf 16846315739))) (node (node (lf 13892706439) (lf 123158725681224) (lf 13892706439) (lf 13892706439)) (node (lf 31339772796967) (lf 9150666044325327929434) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709890977949) (lf 120959433146376) (lf 123709890977949) (lf 123709890977949)) (node (lf 3162371) (lf 107764085555250) (lf 3162371) (lf 3162371))) (node (node (lf 1269787) (lf 1008926172962832400) (lf 1269787) (lf 1269787)) (node (lf 1581247) (lf 105014769303588) (lf 1581247) (lf 1581247)) (node (lf 2040039) (lf 945863683283238924) (lf 2040039) (lf 2040039)) (node (lf 3506487) (lf 111063828398154) (lf 3506487) (lf 3506487))) (node (node (lf 1826967) (lf 102260219002924) (lf 1826967) (lf 1826967)) (node (lf 14698504331) (lf 108864805265478) (lf 14698504331) (lf 14698504331)) (node (lf 7852679219) (lf 1098959680724140052) (lf 7852679219) (lf 7852679219)) (lf 3342691))) (node (node (node (lf 1188989885118226438) (lf 131952334995500) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1466419) (lf 1080987068354396218) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061472918) (lf 81367618715656) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17248788669) (lf 103359462211622) (lf 17248788669) (lf 17248788669))) (node (node (lf 1812111379) (lf 123159665205334) (lf 1812111379) (lf 1812111379)) (node (lf 1405189058732695604) (lf 6375997448) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 1013431976714764448) (lf 9002677717688710758412) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3244301) (lf 972880879511109688) (lf 3244301) (lf 3244301))) (node (node (lf 33537050976269) (lf 7084360458003596869660) (lf 33537050976269) (lf 33537050976269)) (node (lf 680003) (lf 129755190755364) (lf 680003) (lf 680003)) (node (lf 16040960235) (lf 765693303332306964) (lf 16040960235) (lf 16040960235)) (node (lf 3547567) (lf 1099008064604766316) (lf 3547567) (lf 3547567))) (node (node (lf 15100813457) (lf 123159127375916) (lf 15100813457) (lf 15100813457)) (node (lf 129757137682572) (lf 129755526979692) (lf 129757137682572) (lf 129757137682572)) (node (lf 13724918087124272316468) (lf 107763548373028) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3309941))) (node (node (node (lf 1155085) (lf 900827140072210486) (lf 1155085) (lf 1155085)) (node (lf 8929061901273685835922) (lf 1080987068757049408) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15101272265) (lf 5369020424) (lf 15101272265) (lf 15101272265)) (node (lf 1007711) (lf 93463857528874) (lf 1007711) (lf 1007711))) (node (node (lf 29139004465171) (lf 900799095143497744) (lf 29139004465171) (lf 29139004465171)) (node (lf 7010609527555859234970) (lf 122608700981260) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925351) (lf 972854491231862796) (lf 1925351) (lf 1925351)) (node (lf 3359007) (lf 118753162035256) (lf 3359007) (lf 3359007))) (node (node (lf 103914654638221) (lf 9150449837458353291292) (lf 103914654638221) (lf 103914654638221)) (node (lf 127007486189767) (lf 105014769614890) (lf 127007486189767) (lf 127007486189767)) (node (lf 1639371844329701420) (lf 801722101290909716) (lf 1639371844329701420) (lf 1639371844329701420)) (node (lf 3178833) (lf 9003002015344788996178) (lf 3178833) (lf 3178833))) (node (node (lf 10846928735012479320070) (lf 1008923975952810030) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 62127843434569) (lf 111057050402890) (lf 62127843434569) (lf 62127843434569)) (node (lf 16712130775) (lf 1098976173398310948) (lf 16712130775) (lf 16712130775)) (lf 89619861889040))))))
set_option maxRecDepth 524288 in
private def p29746 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xece1ae83b2875b0d741d6441586be105283dc1ed20f541961a090649f4f135c7d344e589aa1392820c33f208140c626c9030a0af07b482b50438682410a825c367209540a62ae9028a00717548014fc98a2e3f22176c33905d90de61ad8378a0ff147c0634f93898a3e4a127c345049d0ff626d83fc842f07b410b421b83da086a10cc1ed0431129626b84a487870d941e143f789b60fda1fac4db07e90fee26d83fa859f0d0c16742d386860b4a20fc367083d0c1e1a0830686030d0418042ff86820bfa10ec1ed043909de0f7827684f707bc13d442786ce109a210c36708410e461b1839088c31364230445f89b2117a22ec4d908b90b361a182cc85a30d0c168427f83de09fa13cc1ef04f109f60f7827c843f07b410f439386c60e4a1c7c363071d0e2e1b1838a871b0d8c1c6442586ce109222cc4d908b1116e26c845a86b30cfc1ac44e189aa1382256c4d7095912a626b84a8894f135c25344ab89ae12aa26fc4d509bd137626a84dc89c71354271506d88f241b2824c367209140e60f690389fcb07bc7f2476f86861dba83ec19f02cd1e563dc87948e7b1fa439e507b848e01cc10d50798de61f7a83bc1db08fe04ea83ac1ef0c7a18dc13f5073817a02e401750718686180409082d0a0df41bc21584391b5d41be7a684331b61108e1b38422a0db048c82c416b83960c3c0a1816aa0d710cc7a75069829218d42058490a0cf075c09950658c7a0c027f8c0871fe205a2831ce251ace10c4714506188ce29e22c9c4d909aa12122c8c5930b22144282fc34302420b323f3c7e90fcd41766da8f59085a3d4a82dc6890d2219a2211c5d50845416626c86070706117a211c0f90845123e0a2840b091d415e1b2856f0a21415601f8fa0a0a7135423f81db0d621382181c341060541460d481b30265413e0d881bf0265413682381cf03660632825c0ef08492d6e5ae8b5708522d6a824c4d709b2107a133c1eb04cd411e0e78132a08b0d9c0778422a08718f41814fe78d5e3f9a820c6b306b140fe1b384228daf1edc36b4fb383ae04ea3dfc363074a14cc1c74727867e076419683588b833ecc393452b814e0912163c52b0b820b1c27982030d9a1efa182c341060940f61a0863d060940ee0a7818ea07315bc03d821ca06f16742cc8510a06b07a4032820c89cb1aec2725033928a021c4ca503182461172817c3410b8e172c183502d835206cc09a502b8682171c2e58300a05307a4034820ca04f06a40d9813a9f7f3efc08346f38f6e1bca812c5b90b661a8a811c10302d5408619f86bd03c20d6280fc6bd09c54076359866ea0371f543e985aca033163419e80a704853f7628a80371fb9405e0328fcca02b14542be50138a2e156c0f480651f92082c38d8706a0233fd435686a2a01f0d8c26d84d90725402e35e900aa01b01a410547318fda1cc2805c4d503c21392804c1d7200f02dc06c5005a00a146428b8f5ea00b38ac28a8e2c827b3d2428a8f4a827304e40d5813ca00703e421342c986760b22800c7531fff1fd43934ffd835e070406c46f78fe21bda7fdc1d91ff3048c09d4ff79f661de27fac6390c6e14427f9c5670b413fc60cf80ce9fdf18ec262866e87f3136c06083f89fdb00fc02b802e9fd704840ec813a85db18d40a482ec9fd30d043228fe78b221a8a7f2c5d501f209ea0c9c5c50a2217f42f74191832206a40c943798a5a01341bc4fe383ea3f8602d8fdf8e121b463f786d09fbb07947edc2a3045e07e27ecc0ed1faf00fc0c081149fab147c7754fd3809601727e8c6af0cd13f3e3e1870a9f9b00cc065808a9f9710ec2f14fc983ca00ec11881f89f8f02840b9817b03891f0e3f187c29f8b0a8c2f14fc38e1e07d2364c6c90fba178a3b7c60b025a0b42360c76f0d821c1c0fa436d805200541b645b58b6a16c43514fc18a320a9c0fc4fbf8e1a1bc63e586f09f7b1dbc3f686da9f77188c31486a29f4f18ec2544fa180de02822bfc4d509c915ee313862f0d4503ae2bf84e90af503a62ac857c818f0d841d3836c800f001c0028fba80af03ac07481c48013029c0638057015200221fcc59f07f119ce26d859f07f900267d380371baa147c1b0803100123e82338c6710d0e19ca7c5c1ef055e3e2a7ddc5bf04cd3ee609081328e33136c1fc46cd8d9a1c62004c009000e0004296820106ee3ede38b87698f6e1da27dac6850b5a1fcc7d9c7f50f993ec63f6876e8ec31b043b0471b8fda1c6a7d7c02502293eb636287708f1b048c0e247638d921e32362c6c50ec53eae3b987e30f153ea61b0836c9f4f00dc7114fa58afa3e8e3b787ed0f811c563f787149f4338bc1d1836c9f3f00dc0198cec9f3b03b408a471d8e2a1fbc38e47138fda1c4a399c7130fda1d0238fc7330fc61c7a7cdc0ef02291bae3ea86ea9f33049c095802e9f2f04a4092802e9f2b047c08e802e9f2718ec0a884a89f23135c1db83f886a30cdc1a84f8f810e03327c6c31114993e2e07685cb04f53e260d581b3031d3e1e0e7812102753af60d681b5031d07d60f281f4851b0a3475e8f889d773e1c75d8283052a37da75dcebb050a385275ecf8b1c3e0a1475e428d851a0a6414182951bfd3e2e144829d1bdd3e267c4828d9f160a341518dec9f1738341458eb89f13380475682911dc53e1e7588e0505163b727c2cabd08ce2ad27c1c03f0229) (ReplayFast.packedGroup 6 0x46861a2833f04b9467e2249044a33b11241d2919b8a660e428ccc5c301ce104a8cbc1bd035e04ea8cacfbf03ed464e3798106a32316fc2f0518f9f52010c099518d8b92412a8c5c6ab213f073484f5189952a2a1c201892ea1bb174c86e51879b223c141538e0484e709cc07d85c9056d461601e81f0a307076c09184e10d12117a8c0c1b309590fa605783e8a2ff048c09a407580ea01ac1ee517d813a07440c7517b806e146414e917980ba45de7ef81f6a2eb056432384a8a2e702c4059802ea2e31ac487c5017a02e0d4a3eac1e10fa945be0ea84e0a2db077c2bf516b8bf2046c16551698e961fca8b3d161005d3fb603781ed1fd945960968460a2c717cc30d516181ee03cc0e2515f831e40ec0a6821ca20702fc2ca9102a2bb053c182515b82a20ef425551598a3a14428abc21d049d443610d859722194556560894508062a9a8a9c59f01820fea88fc11b223d4546186914f840e425a8a6c3f90182167c8a5d039049d4526140912705194516177914506a1451e17791458e961d528a1c06f2279450612e913f83a60cbc820513d8aca086a390c58d061a081c11c87210e4a3ffc3ac82430332407a800d0010485439e19490e6a2770a447435139840e0c3411c87210e4a3ffc3ac82430cf20d4289bc14f2085247e16a891ea26b172c2f75133839a40643558fff0ea60d4a898c1450962408a84dd11d02b2426c182512f8c6a4462896c049040544ae2b6821ca2530984176512781da09da892c12d08bd448e091845ea233081c80c911905dd44861039018a23f17e4164511d877e055c25550c7876e44723bdd0c70ef54476343868b0956446e0da8718a2331d2c3945117807e028288ac1231f1d444e0a28490a22306d425550cd83aa4332887c1df218144362b78718a21714dc1c850878c76421a35dc6bb1f9544261c083f6a20f11fc805510589ee141c2f7509b8436085c2b7909aa2070e041fd5101844a3a2a87fc205060943f628e85eea1f71ac485a50f9898e138a87bc1d50992433287ac35102da43ce37e875aa1e302a406750ef82461182876c5cf0c1943ae0a5814d005d43a62e49044a1cf053c81e50e58a4a17ba871c6890d2219ba870c6b10c7a19ba86fc6030d450fa62c783e8a1bb173c35150db8b1e090a86cc1d32075435e3228304a1ab18ec25e866ea1a7029c06750d18d32093a867cfa71fca410a866c6bb09c5432e2b282188f1b13643c65093821e424a864c20705dd431e3c98446a18b11d47fc50c3a03e1d643e985a8a1831ac427150bf8d62423285ec151210d42ee2639052946328c485cc6b1216f131c85ac1db09c542ce1d583e8a163021c856509d8d564272857c6b1098e4202856c0a7040e033c80c90ab9ffe1b92854c1bb0265429e7cb82d2a14b191c25650a386e242862fc811b088d427e1a89017019d427682e87d90b55426e0ac84aaa13308c46865097829218d417750959a1e08c47544fc782da3f1c0675093821600ba848c12105a5423e80b8350a11b075426484e2a11705442555089836a0362843c3b70955421628b82311f92420e7e7857ca103077c271506f876e0fe2834c3b70b5f056432384aa8b5316bc33c85a8a0bb072c80fc6ab06a1405e376875aa02705140b6500d803a08727f8c63b09553f9e2c5837107d53f8e33a83508fb31d743ec4fcb83b611fc2bf4fc78dd61bea7e2c1bb02751c0e00887029f8316541fd4f8f86fa117a068c0a901a11ff607c85d504f908de39182368ff7004c00f81148ff307247f847f7807e3f1a163c1e7058d1fd601b8fe28fe341bc82e448f899e123a3f7c5151f951fb628c8fc48fd307247c747e3899e41a23eec6391fcd14ae19e852a8fab135480f47b98462404a3dbc55d20191ea611590168ebf00f47e041f183ca07c21a9c33706a5090e19e8242841b07a4106420f83d2083a105c1e904150ed61ae83b486e70d6c1b942cb86760b2a101c1e7040508060f3820083ff079c0ff4245867a09121d8c35d076107de0f281f683e707940f941f983ca07e2134c1eb04d109960f58264869f0cdc1a7434d866e0d321a5c3370695104e1af841286eb0d6c1ba437786b60dda1bdc35b06f5103e1af840e882f0d7c20b441186be10421f4c4d307d11c063af87008ebb1d7c3ae41a78f72069a37ec7b90df91df63dc877c8edb1ee43d446ed8f721bb23a8c7b90ed91c463a887108dc71d4437146d98ea21b6239bc7510e6d00463db80108f671edc3d9479f8f6e1e7a3c2c7b70f091b863db86e08fa71f543e9472d8faa1cb2392c7d50e491ce63f487388f271fa43c947a38fe21e8a3a5c7f10e951c8e3f887228e0b1fd438246cb8fea1b2a3d0c7f50f411de63fa87788e931fd43a4473b8fea1cea3e5c7cb0fb91ec63e587b08f3b1f2c3ce47458f961d123d7c7e30f5d1e063f187808ee71f8c3b946df8fc61b7a3cdc7ef0f351d0e3f7874289e71fb427946bf8fda1afa3c4c7ed0f111a163fd86848fe71fdc34247bd8ffa1a123ddc7f90d091c163f9868489e71eec27947038f7a13ca0d3c703034d1c0638281a68dff1c040d346cb8dfe069a008c6cb00211b1e36380108d871b0c00846bf8d7e00427edc1e50a2a3f6a175c33905d50bbe19c82ee8923133c248444189a21102222c4d10889110e2688442888f134422343eb89a60faa1d7c35d075d)) (q (ReplayFast.packedGroup 6 0x4b2e0a78306a593143c2868f99005e0e1422f52c780ae0452962c3bb01760fda892c60b22494b0e29785310d4546e614291b8a58317d41645189926a462295fc151095107560ea84dea57b0a6c14f8c7aa577140c27d8554a57301441c652b7997a0e6479c4935926a10042028aa4926b24d41ff8942a56b159c1e152b38abe146c28852b18a6a0e3a957c04f03894ab6537840114d14aae51e840114711ee66438c5319921ee463a521da43a0a3c1538ed0a43b48746df4d839b060a441478db69b07360c1538ec8a39f473c02c52a9a1ba09f2953c4db016e07123d7c7af0f154a962688ab8a547280c05389448553098415452a18b2e144294fc4bb076e431c27181a9035a12ac94ec6930e314a6e05484030b160faa94cc1e10d7a138294bc06f04394a5634586930cd14a4e31e826b064e0c0c0d982cca523074c1ac528f83024152946c4830bdd4a2e14d81f6a093136426b9049084213e4944c0171f514a1e21b843118494a168f9838ca507060488b5245807a491291ec3951f51178621985e083d71cc40f584f304d2155c91e528189b2136c1d0838a8ddf1b44377527f8f8615d293ec0fd209d49ee38986cea4f301bc10d4b8da4f20a1414a8b8ca4f32e741458b8aa2f300dc0249178a4ef135c26d8071078549d60208fa895eb2bd492e8b009817302c2448c2aa4e7089c938c165011d2e261188223171149be1f3926296e301245b8526d8aca0872935c0ed04f949a63318bbaa4cf00ec0fa52658b9603b4157827ca4c701342968376a01f136426b84212092007c280900ea4c31e4c37f525f8d9e1b4c3b087c306ee139c2be51e58a2e00dc14291e4a3f308ac8fc44278a0e109a92ec4d709b6496e03d856f078549662e5827ca4af0074050500389b2135c80150db85e20cca800c0af21b5163e057858f20011c0e07185bd0e05495654f84031279494e355858b039a100c928d01b06a5493e31a91692251406e80d8758a49b473c030524b89b2135c92352498b924122923c0ef0841400e1b39002a48b0a9c0fb52438c8e05641825241864e410a91fd161207d42260d49088a1031adc840523d85c2087291dc04d0401477e03391dea47308c43af52378446322262ecc5d05220a4c62d4c5d98ba0a9c63551c780ce15648e352358a660e3a919c50704393f0e3708fc2a4630bc481c4fbf8a323efa912d225071d48be151822d03f148b6178821ca45718ec25252298c0e1442913c0cb012148961f2921aa447019c0455221801a017290fc2f104f948761488d84a437019c2ac83b0a43318f433552178246116a90ac5ed0cd5459630591649f4b019c2ac8fa50761313e01d8037189d481e073828b04d2481c0fc5213855e44d2908d20703ed483e38a8708a41b1aa41a78a070c35256e5a4810712b62e3c58f803d051e03848fe920b17ca483438381f70a2e198c5ef520d96d21c4c398826709de080c0248ad4a41714642df81f704ce481e3988706a3fb041c87acb8f16d230b615f8b9e95f3072c87a4af781ce170c20a495b97662d2408381af036e30b457b818905160acc5b4895b057e2be28c2c0e1020930b65a48107056630b41109184985b041c5c7828b068246c46168b78a3730afc16e5185a3622de2616c2e31345281e3ae87ea92b70d041a1833f140a281c187895a97b313bc133421f8e260802083cb492372097c10f85190a2e2bec5e791e317ca2f7c14082ad055e47f45d98b1f16f200f46168221230a1c3c3798107086219845ec4c2d81b630b210fc21f04be2bec58f920b241a481a7dfc1f70866038c7df520d818a097c905803d16d207dc38786d715aa012402c520b8502482615391e2a40f481c5ef8345067e46c412e8b790b4608942ad91c8a40f0d1419f92058b6e0972901c5bd0bc5087e1a0834323da449c283828105562bec5d9821f16f208840f9870f0e161b5c3e18ad5006e480c5d98221068a0cfc12e85a30b6e15dc5ef520396d20124062805883fb07f410484f28aef156c2bb51cba3961f8210fc341068a087a900c04900b947fe0718106a3fb0d041a28565043d47ee11881f4a3f3156c80a51df89120eca2bccfcf0af11f262bc91df0f9147de57d822316f147d601b81f4841b0b8c1064fad9f5a0ec28f9c0131f5147c62e4903e818f147406351dd8c5a1552616c0e306820d0c8dc827f0b9630b25e1c06500ce2de48ee8bc2a3df0a740fb51ed86820d0c8f5c0ed04fd47a63e585e0a3cf00f48bc51e5809645e28f1c34106862f948d58b8e843f01bc10f51d1a3a207d28f0c0650115477e38881f4a3bb0d041a291db8ade01ec10f51d98db201728ebc70703ed47563b18766a3a7146414881f6a3a33f7c02e51cf9fbe07d28e6c0110e1d03a628b81f91f9e03a28e5c71103ed47262bc87c90e2207ca8e3c7070e1e1c2c7d886e10f860ec404584030af14716033870f0dc2023a8e1c0690aba0eca8e0c067011d46fe38687cb0bbd46f607e8132a37700f408351b986820d0c8dbc0f90baa09fa83fc04320fd46d63e1857c841b000c002820d0e3e09a28d9c1bd035e04ca8d8c341068a46928d7c341068a432a83cc10720f217828d6c181066546ae2e58278a06b0b8c2ad9034a353172487e51a783063e0a8d2c06f042d2da65b491a3837a06bc8d183a70275465601e9194a347147c0de81af231d) (ReplayFast.packedGroup 6 0x25d2452ca6925ea29fa433c86711494c6e349869926713f0e35583528f231aac2d544438886096c12982570abe15cc349868b0d324db4857858703ae3f0c29785a1016e4a9c803807f079e0f5c04a809b07ee0dbc99d85eb263618c43368463061227344fb8a37149e29e4103811b0bf21e4299dc55f0a5e16849aa838111564cba953c32702aa1f3c0f792a08f9f0c9c13881548f23111c3c887230471110e221833109964cfa221d0af04b6094c2af936d03ae110c2a9852f0b4202dc80483cf07ae025404d83f7074a4bcc1c09027265e421c2d3c50f083e23c446e88d31072238c23384b108163de2221c6990abe094c12d936d1f86075c85785730d421a4c34585890a5e4d542d085eb263602dc8048631267601fc1e7846306120c9c1fb836f25b60e4409992a7004203f4155813f2566175c20484430d564e542d381cb0f9e1c8c9c64443948e264c55b81cb02ce046c37c879308854e4e9c98973061a25529cdc6ab0b4d4e662f58630a72f0edc1fb53958d56169c3ec901e938b0c6c18789c4a7270c6c18789c29f870b4c9909391012a026c7cb489184463f0a433c85511b2219c3908890a6f3056c0e24155a0ca055482151678d421a7c34c8f9922ce071422e853501ee16849bc802ea72306ac0dd80d8a71f17cc220538d92aa25cc4ac820704714e2e1b1836107514bc6978827ea7132b0455383ff152d4e1e23a857ea5e714d4979538584f614347ca5383836606ec03e8f94a117281c30e404d809a080a82cd0590a2112fe25f908aa7034cac9a885eea2c7281c8b1537f9b123ab41478e00a22b4bc4017492b88f2445248fc0f908492466711829d1e95242e48589191255242e48f82db05b2242a48fc91f14614df60889046a6f717d416c92dca6f302fc7cc838900a54dde0e59376a55b4ab4494537786324b72718cc77073238c29bac38100a54dce0d582d2a61f1a4c34c930ea5e31a8434f80f125e14dc6282850b0b414db61b1936ca6df172c13d536d86ca4c9c9b5c0b707ed4da63548a7ea6cf00dc01a8d66a5bb1aa496e53658166014a046c16101194ade95b8f44a6c729cc9b0c4b114f54d7e28e931ca6bb147c98e535b8a6a0e2a9a8c4f526a14d66010801d00263e5c0294621a632188251dc2db14754d5e0768f82a6ab146c98e53538d421a4c34f868b25864c749a8c4f70b414d3e8798166a2cf1a8434f869900a611841b39166a64f140c993534d80da01ac0e2534b808202829a4c04f071d4bde2f9837125ee111a9a3c56904354d16130911ea68701dc0e2534188f2448a997cf95265e00ba99fc11120994cf600e838e8e7315a410c42a98286177408182a90e72059a99dc6930d1619ac1eb866ca673179c2eb5337863244c299ac851109e1442999c77d0eb54cc6099810d022645ca6b4d21d18ba0e646b4532f821a04ca996c4190bad4cae28085070b414c969928947061e268a992c3190616252a973c14f264905560aa821a8dff4b9c37f5323a6460b42994c5850cd14c9e28485a0a64b1a4c192915d263e0622991c1b3060d4c860f782cea63f15a493c47f38d261a2c198866a8f471e8c3f9531d8a5e1552057c0af1fcd4a862cd92a087d710041f5531b824611ec7d9531986ce0d8c22c531783de0d9c2ea851090c72184431851090bb216c42e851081230b64048426f84de0b3a248c6350292124298ac9ed08d2279a33bc40101520faa310cf9908bd187631086770c394c4e26084aaa5ff117c97f8458a62301cc10d530f895a06cc23043eb82360dc42fc83eaa61b132c337530b898a422a984c2f10431493e267924ea60f009400f80c2a60b061490e530383c245c296fc11b088933566688cdf05223352927c33b249d487690e8e3d1ad60a4c6fb4c5d98ba4b7a3bdc323065a09f23b4c76924750fae3bd83eaa6030c6c78e52ff824e109297ec26b24814bee02d92f98da21b0a6c1c4ab094a054c81f4d699b0635a2165c73d05954bde0d183eaa2ef45dc02c52f587fe29ba926c03724994bce1be85a0a5e303d40e252ef99f648ec69d412d825a0b4a976c7e70c2d087e10f87068ea31d443eb52eb922e288e2008a22990f01bc643523b8a5a48ea974c40507fe2402179c0f505e53f0e01d8fc323c1023601d8fc30119317662e8c67051e324a0b8c2f1056d05be0b7819502e14856349868b24294b9e39e92c09233246416b890c9c6b2acc53a82d9148135a671a8d69052637ca972c4c10cd14b8e7138e23073a31c2970c159060d4b7e62e8c7aa5bb0d3c503861ea5b70144228839085e70bcc13e47398e721be2969c6cf00b5495e009925693a338f41448df693734b4c4dc82d513a14b661789296a5af05e4050471d8e3a08023b4c7170ed20de296ac2f504394b4e16b82db13614b46076827aa59f009405040918bea187a046c09100060232966c7e70fa104262df80e104d1023e084800f011d473e01b91cea393145c8e452078b86481a91fd249247d4b2630192c8a4e70194939520b8522482a913c033244d479e14d91e6a137191c84d52b38a5e4aca8fdc03b23f54a2e01e928aa473079491c5035845240d27f3c3ff1fcd123e258848ea30704a4169515b86364172862c4752305130e261915aa10f130484350bd83b643123dbc4c3217907a60f487b68ebf07943af47278d661c9a7c9c4d71f25))) (q (q (ReplayFast.packedGroup 6 0x41fc61c43b38ab20ecaa05c03300b51bfe1d183c526d5017e23d805e81bf100c51040dd81be037407086fea8131ce48ed8718a80f17942f492a0a80b0d0c30086a28a87076c26f45398a8614e42885401a8020a9c1488d80a807181c22f512b85ee44aaa00cd67052637c29ffd0dd04f14ff62e885cd0d454fee2178e24a7f3171c2e286a2a2c70734354916306a52eae31e830697532eac5d481c4a7ef146c2aa53f5886a10e40b753f38dee1d541a545fd8bfa17ec28853f18aca4a5a9f7c58b080616aa966d2cd25ed3ef69118fbd24354fb630090908a8f453412e453d8a7a151c7fa53eb8d5a19a25c3c37d22a51a0634085ac80c3088c5c3405f8bfe117a000c0610002017a9f4c04127cf147c7d453e58ac60f0a9f1c5370d454f869618554a7bf40b40c553dd87be0f6c9edc5231f514f6635b848109c14f5e087810b068a41cc0e2814d21254bae97593d5121e0ffc48853d5880a100c50d52eba5d6287a783c42b1e0d0e36027838ca7a7163497b53d1839a0d4297bc6a70b591f462c586a70b5a1f443eb879325ed405e80b80cea79f141427e855484e7143413952f78efa4bda847c1cd211e0332139c50f04e600ba9e6c5c9083d3e362808554899313247c689a9061626fa7c6c317061a283a264c9cb1f1a285a1a6ca070699075626481d481a7423c0694851909e2144017518b8806462a9e5c58b0ced4e160f7811d02424e128a2c38b0722013c38c41998a8614e47fa4195861a081c355858d032a090c0cc819f228906563948fff0e961d4c1778195203d0fa680083e90efa1cba9e4c53b0a8a3fd29e3c1db09024f1635b857ea787079402491cda39a07c29e0c52f23b94ef61b193bca5eb18f497a53698d4e4da29aac5b126a947ee28b91fa84df1814137530b8c764c2a305c60b0259130e32184c2a26f0ca489b46c18a2e1b028c9c0e3232549369268a96a77f0acc33182b6a77b14d428853bb845639fa9dcc2311bb54ede6928e7f0446381269bcddd1a6d49369268a8ca75b42649d68d53044638ea9dad3b5046208ac6ef53b59a1208946744ddd9bba08cc114822f19c137766ee8ce7044a341a6eec2311bb94ece03b82f901ea056a9d8c52f0b414ebe81c83daa73701e424f815a9d17088c745538da71a08841168d088d431a849cd53a9a7524e729d6d0991d491f663ec8fc2a75726241878a54a7334e647e153a99bb608ac6725099a752089484c53a999da08ac6f1539d9c1634a41118e849bbb08ac1198ddc8d3f4e7434f46a18d4237941158ceea74f08ac1188de2a73b08ac1188c68a7373aa46ac82231c7d4e4e9c9939c8fb31f649cd53a3a03e4e663ec87909eff10b421b8f7e9b8710e421a842b1b85252e171894a939f255c4e7538d9bbe089c67449519396254418789bea6f334cc70c82231d194db60ee832d20814d9e7ca90669fbf3f7c0f84dd38092012c6e9535387a619a222ac45509594c7e77884331dd1318e6318cc3086632ea979c5bf0bc54a9e7128d67086638b2926c4671521473e02491cea46f43bc2425095861e4e327f0c1cb27293e16193815a98930c6c57c469f9892089462344438d3e110c9c88fb29ea3315c91b8c78938b012447846a1844a4252221c69f08861a2c34c93988887031422190af0d3e025404d825704a6096c06a80d726da1a4c34586a10cde19a4158813891e300dc7f081f68d434c7c03f84c107a60f3435093710fe5219e7158e9b04423c7a3f9cf9502751a862cb83f70fe60e542a592f307024a9c4e289bd27461a844338f5111a6237423388f09ea33d4428b8e269ea332f47138e97044a4932433c867222a0ac47ab8f851d863d4474d8f1f05c6102c449516784423cba88acf571ebe10ac7a849bd83de44523f9c52f0aaa13f48b387cf8722014409d46a18b2e459c95089c526351a7e22186930d16094c12d87cf0bd61fcc3358669064e13044de81d70d421a7c04a80d501364db49a9810d025e4de29a9c133056e07bc7ca53518462420a748c5bd0bbd247e2ea891e8f9f096c12987cf137b40244de47cf84ae3a440eb825b04a6110c85780c50d421a7c03f809501aa026c98f936d26a2043409781c50f9e152c1d29365265e142c9b892a707ee0edc0ad47cf890a4c749a987cf09fa0e24017535185021a4c0999051267204740918f9525ea0e541d283a703de143c9b893a3207e0f949a8936718e24e9c01e8c62a74f4e943838761196e498c63e5367a6ce018436786d10ec21c249d28e2124c637429d2c51703ed4d46433906326a2330401b8060a6a31b3c3b08f3b24c6399a3e7c699090a11849a887cf0982127c1ec47cfa096056c28387cea6a30f247d483f726a14e8e1598665056d4e769ce897aa74332041128c6ca64f39f41128e02a5e3012c0248e6894970c3c44c496f92de25dc4e4831514953a46129833108861fcc0e88e9102224df40dd812125e126f699393711379406e355901b20b94e7e74a8f49044a388a9ceca4f062a27329b1c4791ff14cc69b1897a937b075c06c9391266125be4b7831b061e26f24b7c94f061a25ba9c6c14315f14cee0e5937aa67304cc09c812309094bd61938304a5e31a4c345866b0566179c97852e7828a2972748d2e7055e44da69bcd371d22088c70e508b8d52422c1a949c58d421a7c4bad1610841255e4e28957061a) (ReplayFast.packedGroup 6 0x2eba590c43316412ebe2608b72974b0fd49b58595127a101455b4ba187ea0fdc349911096e71294253869322352dae8e38fc8966b05648524b2592662b3c09683af0982134c98584d1153e118c0cd85af08f62a9c2ee8a210e4e29bc9d5937b15fb182c51e4ad3899e2aaa567c933099e2aac49984d3153a04240968933159e2b4c1fa836311a62a12569c5950d261a64084812d12662b3c56988d3151a235c55792a1080a106449c930f095a175c05b83890352055c4de809b200d2b4e26984cf153a234c55588d706fa2a14987841925412b3e4998acb89a22aa2499d3c708fe24ca4f2c32d06b124ce263847512662792550c5b326392a161fa871908920e1c0da863f0959190e98783f48c7f18fc32185108f03165438c477f8a3210bc1519202825b2bf41db84d1025a134c54f847f09a613440968afd076e1dfc3c08a9f126704242668b248f0313442698a9f08fa42045428933080a153c550412d95fa1dfc08484cd025a11c42398b24825b04b457e83b7077a1dfc08483af09a613344638aa70c5e2a745678acb0f02309c2198bdb20fe2cd23c0c3650f012b3e2698afd076e04b45538a9d08ee2a1c31788c7077a0d9408483af099a10bc21d8acf158e2f443c0c49d08321e02096c47902120d9457e83bd09a60edc23a88c70a261dfc1d78a9d0bba28843938a6f16d6134c54388c70a2604b451e82d9174a0e645694b6b88c6134c0cd844922ea3e4c84893ab26f628f2597c6af0d452c968b886b10c7606bc99493e095fb279423a89e508f2133c57e84d315461dfc1b2810915262c9455d931d0aaa1014299893f016e0fea592c4cf11c6161435793c90cd12bf623d89e4959f41fc5678b2f073211245924ad780863ea24f2c4cf09a242e455a477f899e13443bf89e5098e2ad24f2c4d309a212ec1db8a9e8f5f14cc1c5477f89a613441e283cd15fa1ebc1ca83a5177e2b5c065804b080e1dfc1ba47af879a130408484d3099e27942638aa315762a4c202893f016e075c3d749e5878a0f34260847515fa133c12d89e5127d1ebe3d7847313af4c742aa87c78a660fea3d7c4cf15762a4c2029007127d1e1e34c83ed08c11e0e23c8a928f034b0c28846b78d6e13723bfc7810ec90ed626984cf00d215741da477189a6133c2688ab506fa2a8a39bc6b122d9144e30192288213147c084441197f61dc458a43738e2247ea084c51b06e60ebc3d784f70a26134c5f084110f061c1c3bf87c1080e03145a583cd178a2fec2ac87770e6e1e145da81870f0e08945bd929720aa0b841788b2117225004084478797420a740f94785845e40523c1cfb117f60f345e2441195fa2f841d787af09f2134c4f284070f0e1b8c3888b4b046200ec7e4923923c23f6c140829116422dec5da8b9101da487a1b9c3af0f5e134c5ed89d715fa0dcc3e3878513ca101a1b9cb4b0a362f8411887af081e2f4428984d309a215f427689e5080e1dfc3c187610f620dcc58a8bbf086a10445ea49e581962b5a4ebc51b07b22b5c1d78bdb0a362f842078bd116961ebc27b84d1006e19c44eb822516f640e493c82f1047a2dac5c882910ed24e945df870f08221ecc5ea84351629275e0388be109ee134c4eb83c313be1274358866893af133c26883b716e6275c1be89e488230e942084b7389ee144c26984d1177e454c025927906ea2dec3b2855b044a46d23c5c4d3099e1e2a5b1c183222d2cee2df829104c92c5626784b28f5f2c545df839915ad103e26784d10b7a10bc59d87af081d2cee267842f09652c5658a8bd10a362f845a584f70a262b5c01b8b3b15fa2d8c3838fdd03ea07dc5da822505222dec96c8b9096c716f426784d11f621e245fd840f178a10bc1e68bda967700dc2de84cf09a2032c11891fb0e0e1c3c3c486e1082e003c0454b15872a1044576cbd50d8b0e7456b441189f213d42248391003e40fa1d7caed175e2f9c20886c51676134c2678035075e101c0658b1516c60a6c61c877716e61b44384928b274a13a462183ad078e30325b9c03500ba01245b943af8f0e1b643bf8fb10d8a2cec01a8be70822134c267800100ba032c0058b15075e0f246064c398e2200d414d93a507aa310a617c06b00e21c625fdc4d3099e15641d6479d8db21e1a3c7c79d08d91e2e03383ae88232f9c1ca86c51676134c5768399073a00d45fd8c390a3e14cc7d4801300820e4458a8b630892032c617878b082210c461f83d1078a310c60682311f791e2e3628b3b0a3e3ea45b18041162a1e3c3c587110ee647ec5d78c4325160f441e384e9187e477c606523d82c212d2208c4cf09a2038c2085059875e1dc67d887aa8d8b2f9c021851f247a2f9c82c8c0d281a1dfc26984070d8a310c5f383d515da032c58a46c597ce147c82c8c0d0086134c26784d10ab20eb43b886c5259250447d452c997ce147c964540d89a6133c7d883ad075e15640338c4307aa2c52964c043247941665f383c5187e2f9c021836109a6134496483bf077a0edca0988c7153a2a7c7cc940d187210a4617841927ce0d841b49058a81b13442698a9f02624d8c576940d150d504e26984d10a8611fc23a8aed281a2a12964d2c90a8641fc5f352c9987e2f9c26984cf09a22ad45518aab077641fc0218c39085230bc077904b09f24b247d4541187462bb45fd940f80960dd2a06c39d17ce)) (q (ReplayFast.packedGroup 6 0xfec1c381a1089e0d9426686a30ad645621bac1a106ea04242e485cb099e133423a81230f0e4fe41a18b69158629141d7c2bf15890dd60d0871907ee16541be810909f24f020d0c10903420dd434c83af0b9240c21d7c699263204241d7841b8a3a4a821bac1a10212133438c83fb06ea0e1c1d7851d08330d943c143af899e106c47141a183423e421d6c66109b90dd69fc85c90b8a06f422e41dd8a3a04220d0c1090a3a04240ee85c90d324c642cb859b034214420eec699159e2b220d0c693034206cc1db845507ed068600c86991f1e3ea494f8aed117904b62808505070e1b12084c93303ba04b408483af0cfe068426886c106ea0eb420c8add07f210741b38ad106fa0dfc46e89ff0c7e173438c868b0b2a2adc2a98ab90bba28ac22186ff098241a43368a5b061244644f345cd89a20dd43608ad106fa23741bf841d06ce106408483af099a07041f98ae1208a17345728a2b0bba40449524ae595c20dd405d84d10d822b441be88dd083a0d9c1c080ef022600ba570c6c106ea107420c8ad106fa108c1d784d10aa62ae415b85dd14552b4609683ad07521b0220ec3af025a07741d6841915ba2ebc1ba441986ea1b04268841d08320dd409684d115a110661ba81dd025a0424268836708320dd436084d108390eb61ba86c103ba04b408484d1075a2b8420e836109a21066554841911a61b12570c4d1025a0dd436083ad07462b465648aa8883b0df455443ad875a04b40ee8375076e1b041d183f507ee1a640dd80bb017e3e3c1ba83610d82077408484d111ba4a8420e836b005d1bfe268881d127a0df420c86c4875b0ebc09681dd06ea0edc36084d116e60f4c1d68ad108561bfc5704ad186ea1b0409684d115ca1bfe1d186ff01962b2449e43ad961210ac58643758d82150456886c10746134c084812d03ba134454f88c711962bac1ca84cf0c7e2cbc20c85110aae0eb45f98ae506ea300a1d6c4d303ba0ebc54e8435075a130457343ad89a6042409681dd0d82134454f88c711962b445758a9d075e10d431f8b2f083214442ab83a3072a133c5ac8c0717ee0dd602583750eca1dcc1d64b5989820772597c4ad03660e8c22d4b2182a600ba575c10909a6232c46384d1153e1b040ee8aeb083215041de851095d71b0456883a309a6134454f812d242d2b4626981dd025a0ebc54e8ad115bb2f5421a842b17b6124c5e84ad189a6232c360812d075214cc463810909a22a7c0ee8ad108322b6e548851095a3134c1d78109025a077436083a90a66134454f8385153a231c465863f164212b40d9815702a6117401785ff154e17740898a2095230ef4260858307b11b0609684d30d822a1c5488acd959a0e5c1ce8ada959b2fcc1cc8ae4952314cc26986c1150e0e3c009812d02123ea457646c183ba04b40848b2f06ce2a4420c86c1117a4a8436283870a220f0461346c5a5420fd41fd83c10376500c28846c1965e0774548841906ce04b408486c10d8a3ea41db801925420fd2362cbd5072e2efa360c1dd076e2a441c38b2f03ba10641b3812d0212134c26786c51f5200640188041254218fc28887190aae06d425583d1159a0e746018b0d16b21b0461a4acd89a6133c56e8acd15a22bac360c3ad04621b02362c6c5025a2f52548c12d09a22a4457684d1152207741db8c3909a22e9261cc1090a6647cc1c84b2f83ba0edc5d781dc964b06cc0dd929d09592b3e34983ed23021172500c1b507de12b20eec12d126607745678b25035a04ea0eec933025a07745004b259266133c09681dd09a22ad42698aa315920e1c47188e502121c64567845d0c061e0a567c4cf09a2048c55a4ac988b611640dd869907f5280626784d1156a1a64818434fa1e60d3a499c12d0afd17461bf859b07f5077609681dd0aff1ac420dc1db0afd0776096810909a6133c2688ab515462b3c549893307120e1c2298a0103ba070405b80bb127e101455d841b002e109426784cd15924ff435a8abc8837133c47184d1156a0d9c266802f08361f7428841dd89a6133c5518a010e32134455a8933070e0e245678a9311c60d9c096810907720eec98b85110ba2106c01781dd18722b262678aab099a11ac56486af27f907762678a931576101449f809b04a60772500c4cf09a22ad44998453159e134c551812d02121a2c2ca8631263907762678a0109a62a8c33f908901b227a488681dd060e29ec0ca8a5c9267133c2698aa309a22ad41b3812d12660fec34c91229267133c47184d31546134455a812d021206eca01893308bd2b3e0968109099e134c551877109a22ad44718367258a2b3c7cc836b07512b3ea018f8f12671a6430183f50f070ee4288412d89a6133c268812d12662c9455a8aa3159e11241fa936b0b2a24fc55d84050f052b3e096893309a6133c5928aa311c6134455a88e5021213345f3844f0ee20e1c5498acf0e32070405b893f080a2aec7fa8b2e9873153c55e4b2196422f42567c4cf12662c9409684d1156a134c5518be70ee22a4c2ca8abb080a24fc56783af088628b42ee847b15792f9e1fa83f70d3206ec2304b25825a2c9461c83a5164a04b45f38c3989822e825f3c12d26162c944998be7184e16542cd810909a2112496d8a9107222adc009801f080a3ea449e84c107b6075c2218f830265309e38c8c0d836a421a5f3cb25025a) (ReplayFast.packedGroup 6 0x194620851903ca302492e8b85098622420f2c065188214645888067007607ac0fa870f0dc21332032c2c916221a540dc84ad181249745c2806517ba4924614835f03ca036c10f80e709ce2cda256cb1103d60d740338bdd03ca087c25644e79732010c93282af022a0ca418241e5807607ac0f286c70dbe133604584c38196306a256c5251622070c0d884db166e010c7d483a3183603645fc80cb07ce2402164c04916dd07ae5ee81eb0a4a0b241ca84ad24ea2c42256c1eb046208b425642c983d60b2461e82311622130c5fc80410a4a0e8c7d444c383d60b2461e822f177608c45888ae90082145c2618b3703020ac408a80ed173247945d644c395d2012c8f38bac859307ac1ea8b11045a49a20f5cc4103d62e141128221044630f45dd8b1105920a041538291166e3f645cc42c996de2e141e78c090aba0d7462082c90a3207945ee8ae9006e07dc38384f30a4e139a0f5cc4124ba302426681eb1622019c153803d043e14640f291d724ba30241ae86bf16de012457441eb98821334153821f09864974604835d059214640378bdd09d22e642ce81eb0a4e139c5b7459d854e00f428c91d689d301bc153803d24ba30241ae82c90a320794178821d0aae13fc5b784e709e6475a273c4d909b614b45fc83a3071513366208b37099a497427383db249630a483f8c3308562c4401d84e9053a2eb2274c5192396480a273c3d517b913366208b3724ba0b2428c8c3d15d22eb41ec8037053a492c83f93a5185230cc386842b0c2a47a2261c6950d1a19b2256d2691879087e07180e1043d0b262df85bd043f2e648018c2883bb01940ee84e909ce1c7410541dd83ea077438384ed0e36082a0eec21f03e9074e258911283370d142ce86a2816f42e405b4109897a3e9a05bc0b70212134c26784d115462a7c46388cb0592066c1c283a50246130c22e85c50bfe43f40e98157022640b20e9c4d3016e04240ee81d30336134454f82c907060e941d189890246130c22e85c50bfe43f43938a6f118e232c2678aa30c7e12b4254905725ea199452a830f1769130e26884d3016e2a7c08481dd03360b241c183a31196231c2678aa30b922b6a20ec47920610696260911c82af055c590419b8592134426980b7153e2a1c20e8aed089e118c0e981dd099e2a8c08485d90d06066c0d2867b0c5a14cc55385550c2e424412c87e5147a29bc39d82d926f64b0418493ab04be0dd220ec0b70592077420dcfa9002648d2164c4d3016e106c5438acd09a602dc08481d3083a07742688a9f08f617bc3938a6f154e118c2678aa30bb21a0c0cd81a50cf6185c3f2873b09864b7418493ab02b2410c97e825f059228f2261c0b709a6134454f82d915f9107626984d1153e17242e290ee883702dc26984d1153e042420d85c52681106e05b84d303ba232c46384d1153e133c551841d0836048c9a08689098641b4348851109820ef42c1911d09560f7c3378fb325ad130e021813888371344269841a883b02dc26984d1153e11e41d4441b88f22a7a0e9c0b709a6133c55184c5021202dc26984cf1546134454f81dd03a6106c0a884c31f52010c20e44c3918e173446584c320da144220dc3c92615074e20d8109016e134c2678aa303ba232c46384d1153e13341f181d314aa191c1a085cd0986144430386630caa1a8c81b909a83a7134426980b7153e231c08484cf154617340ee88cb0986144430381510cfe1334331818f035e074c53786550c7616143518aa513be40dc0ca89fa883b073c0c5441b816e134c4ef841b0ae60f645a58225045e107481c8b7a883b0ca45da441b816e134c2678aa317c20f3c985412d880a24e205bc12d016e042432b90c6825b02dc35884cf09a22ad430c84cf016e106c09682d90d6629ea096c12d083602dc26786b314f604242ec8683033619ec20e441b816e1ac405b868f0d161a1c08484cf099a3eec55e43c183be137a1d7c4f91f1904b635880b7821202dc85b86ff025a13e42e385c90b8a0ebc5f3837d15a62c94500845d0e3216549e043af821204b42e486ff216e02dc1d781230f0d0ebe2e584cd27f20d0c5b48ac3075e28fa096c6ff216e02dc3c183c1025a234c0ee92a1076e2a12096c1090a3a1bfc3c183c1216e02dc26688d302590f061b3836506c6190a096d2a1025a1b1431f851107821c640e0841b0d451e0e85b80b715a51bfe85b80b715951b0625e90b4816f02dc26390b5016d17362e385c9257d02de26784d1016e2ad408484c1099e134455a863b076e360c2e48b7286eb05643238302834307641ac40b7834206b40dd80b706ea173487c84cf127e2af43608a93080a153c55d46c18bfe11dc7c745cd899e04240d083750b9a1b04549837d035a11e4564918d22fd1b061ba81a10b9a0424235851d0382133408484cf016e24fc2028abb0b2a4fe430785d90d06066c33d85ef0c2e1fac3ae872714f60d4c16c86198c1629122e6c1a1035a4e1a20ec353140e186220dc69108a628021bacc0d0343068423c83751f2204242ca935f08f606821bac1a106ea106c38c83f708ea165c08484cf11c614749de441b86ca0dd40d08109083a1094224802b08360fea20ec1a108ea107222ac59b070e0fea20ec1a108f6118c08485d9099e066c55e841d067e0d0c53d8a4505b2422a20ec10906ea133c47181230f0e)))) (q (q (q (ReplayFast.packedGroup 6 0x133c20b46db8db63ec48ef48119d660a4478641dd807607723e4c0370a2e1f22011c36106c64adc011457984d60b3c16686910af1008e1b088111dd60d849c5802d004600a4284801b10621384456886510a2086c74b8207111a0c7c81088be90630d84713938b005a008c014801b10a20d8465e83631e72012c9c5917b02723d6408882b1260220c2408d38b06c221cc713887f10220d845658eea90ff0d84439850d005a21fc13d8ec1051e09846d88acd111920469c584e1115a096412b8acf10212b460c080a0959f03147f5825c959b00b400d913702292b2e16a82db10fe4fb44614ac98d221a1c318404d8a5a0132563c6910cd52af612c88ad957a22b2562c80d00520d84265809d05cd2036260880c95870d8c1b2936a957b42bc270825d150b0d841b2858507ba006c0148a8509960282542c58506c20d941ec48b5863a408a270c25309c122c619781a0914f220c8b288de914723cc35388ee89c30944270489f9c8637ec1448e08901b0d941b3922a89c3095440684e11159103608c840d08891f461b18367024611e422d44e189c211fc9c544e1940a228c4588403113e076c1b186b1098e138486293d908c6229c3e888b4948b076c9ec4a0788fa15fa502c59f06c60d9406083fc94030d9c235846511e6212c46f49ff8c5a43f24fdd2410c7a0abc3364673818219ca4e3c1cf022206324e0d2590ffa03d47d3417182e20aea4dfcf051c7a0a5479649b58bde487224ec6a3093a1f924d8c65b0c9e1a8a4d7c07907850906a00824083bf077c9e249a38abe1584351499d853a0a54798499b8d0e175a4ccc4c11f4d10962e48424929317942f4851092671acc90c49019dd210ac77848dd885a464a425c1230bfe11ec22e4241848238b2423c1d91f71210e03d856f04351f969fe84248f77118c09c4797890604e23c3c4310889034e0e6831b010e034a30fc5f308d2187a3c1c30f20b91cee2ca838907f5068635c81a08e3b02849d647018d660cbc98646ff842e02eca0446c580ce49c2341d03505161c6c3838fc88d031d6c3be84030b1602a485980a908061d6c3ac86ed0fa6033c9f7807f0ae60f7a33fc2611d5919ee26c90de8c87437413f461988064e8a175c14305d517362de80e320f1167628c922e8afb1a9c3ab87590fce1f4c340861e8af306cc18145778152462a274c30f20ba050c8a344c582a24c2c2628fef079e063a273c21700e64d0a266c1c9216108fe28b823e86bf4c7c6c54349923e459219ac53f0a921442174ccf30442344a173c3db27ca0f8a163c23319c909b648f918d05690906a008ec5051e36d211fc03b04622daa104c4ff09ee15520fec1ed049d051e13682cc81b74ed474d8e2b0446350a006cb4901b6051c00681fd178600ec1208b1f04122e3c8f182a70b3908265b48343051e082411f89a084832d240fe803b1786051c00680db16d20d041a19127171e082411f84e7134108fe0f3826304c207ec42191cc84130d0c1a2899704c226620fec147001a036c1a0833f15f6041c4ad91b1171e2de417191ad1765051e06d8b490d1e06bc1a18345099a13a45d98afb236215dc5bc8225040e2f7c33384e313e5003614080db16922b1c5b4833506860d1419f81fd171e0d7c4cc89b1001a2bec4ad91b101fa2de417182e7047e2ecc158818117ca252428c85bf039607cc0b387070dea1cc436580e504cd00361408b49007607c41a281fd171e0a0406d8b4906821c1c3898579001a051c07280e101ce2c7c1048b79235e08645ef8557210908265e7833f06860d7c4d88847068a26640fe8b8f01b62d245638b69066a0b8c1748241047e08245d982b1173e2f9428c8203058e14b45de919708c611244da84450f2e1e4c38083490f7515e65a4803b17860d0c1af8847050215e45b4435fa1ea07f614080db16922da40f3834106860d1419f91b7020e2f3c01d835f0afa2c7c15591ed055e2e7c5d985bb0a0e2f9410c851903e22de4383870d0f96173430c81fd1339186616c85de8b9b0d0c19f89b1061e04444a4457d86860d048db8bcf06be2d24083803b17860a042be8b688b3b0d0c1a091b7179e0d7c5a48b69020e00ec5e1857d81c615e69e18ad481b72d245b481e706820d0c1a280db0af22c7c4ad803d178613a44cd884b03f615f414081f10e0e1afc07080e3171e46dc5e7457d8af2256c2748b1f16920d044d1828f241115e606d8b4906820d0c2bb8579224e268c2738b8e8af32d242bc803b17862da406d8345068215dc4cd81fb067e26ec42581e70d1e0d0c34e828103e21c1c35f8b9f057e0b645c789c7236e0abc3188bcf137e11ec20689c08af347f406d457796d213a40838c2d171d036e1a08343135e13a4083895b01b62e3a274cb4900fe08c48fb91af17bd036e06d8343068226bc2668bb3169213a41588be5241600dc56a44e986860d045a48a0509cf0a145cf40db86860d044d784cd1766036c5c784e7173d036e06d8341068646dc13b82ab179e038c58f44e7969200141a0834301c20a1458f8a0505622f9428c9211167513365a4822f04422f7c8d78b788987145c2bc91fa895b156c2be406580ca2d72164c62d090901965ee81eb00ca2fe20f5c4d909b60e8c3d7406580ca2f741e48c0918360f9c0f584d509b6277a10fc7c30aed01960328ae883cb18b491b40659622) (ReplayFast.packedGroup 6 0x2bb406288f3004e006405086b111762c243608858961307240fe80a703da021c6ee913891771ac40f781ed20ca1b0444a486183fa029c19e81ef0d96069c3a9872f27a219e4354824320e2218444d447d8d62143c01584dd09c611f423981a9117640fc7d34afd8d62435257dc1fd018a2b12576c0c503de07b4832888903fa009c00c80a1109a28161038a0495d72ba4575830f062a2132575c1ef03da419457488b911112ba681088f295cf22240a1882e91e7216c47981ef03da41940fe8add840e225a479c8f310b52b6e0fe8ac5847a0972479c1ef03da419444b81ed11e60c540f78e711c9639ec15f905f110123ce56281ef03da4194569830d11e64db44174ad383da07bc7388e4b1cf60afc82f882a958b009c00c80a1158a20e4502c1ef03da0c547388d07010e202c502880704c21c9c4024ac58032009c05081ef03da41940fe823d068e22e4561d2051a6d2af643d8a85113519fe18582d50cfd2a160f79070949702dc5dc420d8b8608349034861840e2182502c1ef059e0b3434481ab06b1280641680871011271e0ec904091e723cc4e38849063a20b24e3c3110626209a479c84110de0c5441448e583de417a02fc12300bd21a616688448c33118c09d41fda17221a444188c704aa23ac128825311562074472885b0c320c2418681fd112d18660e6858b03da15dc9d3861891df2eac19948e5a172207485c88691106237e20188c691af37dc70282871ad5232e4058809061e2002461c1ef03da4b2a45fc8e3107212c446948b99172209c187884891730c3418d882c915b07347e141fd83de07b417f8301036a1a4c0fe44bb89760f0a453c01909fa3ea244cc401080a2332446c1cd1401220e060859f03f90fae40188570a1e13f4285850510a621141f5933490d740fc95f4869a17221a241ece8b1a5d20860f78111056520360f78d7f0522358a1b1c15906c51e460f781ed064e4192315c599049d189600d936684cb080c27782648a730c0c17f850d8ada49e2284c6250c561a8a27dc4fb256d140e00d86410c8a14e227dc4fb196e0e5c65c44fb87360e7479a44e188563d3a1b8c43508523d4a1b3cd2f1e5205846cf436583960724494436383de07b4323830686c3072c0e4880a815f1aac928402d840e09847374029a7423292011c5f915b5006e56980231042096c00d88ee80472b4c00d88ef018a2a1200dc02915a6008c20280c50b462034472801b06ce212c46f802d068e008c1b188d7081609745028371119500a60118ad300520d94410402995a6143427d85090a062174016802300360d9c41088c31096237c129886b005215cc3c88ac30fae232c3be80ae8053094c014850904360d849cf402d915a095c270802d15a62082270cabd15a623ba016cabd115a2b4c12b8023080a22b4270802d1079008e00d88830046120445f48838aa6006a1b2c36306ca0ffc9b588ca907b143427d85090a062264410886b10ba23bc266913f10791a7e34f8f508e871d0c38448778d2619b2382c60105a50cde37a816683a70c84948402d803622b435c84e10052142431e832306b206a410d830480372b4c479850d09f614242818705101a006c5618ac503a6235c41e88e5005a0cdc0a281cb0d52154447788c310ee15cc42e831b272921de28684fb0a120d84281836507ba217403f8c488fa309ac166433783ae2b3c45641d395a6074c44c401b95a6074c44c801b0996053c194863d0a1a13ec56e89c70bde292c336402d907a12c4472401b901a1c1456988f3111a2b9c19b88a7104220f447288b90fa205140e484cf0036220c56d811b24c1006e0e98ad31132228c4568ae915a623cc286802d09f60d8400d83670bde045443b82db06bd2ba656981d325262262573cad311ad228e0ec8ace8e0b1c1412d92ba8e0b228c382858525752b96191825c91474aec014836100360d942c288a286e30dc47b04ae18732330a3e8c7d111bd186e2fa82d90c352b760a7850d005a0ca489b89c704f52b56348866c959b4bb43d248db83b63ee2451c0a107b91ef602592fa8f474be402e41d3901a074a3b6c5f30f461f8a0e9cad311ca074c479858502920b841b0836507b20f742578acd099601fc55e86a911b62be2382c36106ca132c1ec41d391de2394451833911e60d8c1b384cf0c6a229c46b88c30e0a1ef434287cd0eda1cb456a8add1106459446f840b03a52b7626788a3118623cc45387bd0f2a235c4468adb11be1f4495d41d383a62b3441e88cb06c20d9456283d9104215cc9f74adb88164b7a56ac50d09f614242818a05158621ac4109019040e2172479c8f315a7131c1b0836507b600a400d90bf215e0282567c3232081292e3449090914f0d8c1b385f30bea229a45cc0a9014e22e2011c88d00451dee3bd9040885b10b47a74a018b161862470c4291b5d236e525883c919f170c1344337866e0cf4270886a8b5b1aac2d6488d911a118c1b08363119e0ea445f48cf9402235a461c58b0b1a22e64658a0510d52236231938b111922de19181a0911b223445b846508d2236a45bc8b708ce4f1c461488d88c6223446f88cf08c64e2c45c846b278e2382566c4cb1079236e9e388da9597383474382231a5522361b18367242d21fe0438af890e706e435148658462386238fc2311a4d09a607382e304d21c7c814483189a2)) (q (ReplayFast.packedGroup 6 0x100498188a088fb4c0c44e447191322304457910711d50fae5f383e903c20fac44c88c1217623aa1f5c3eb03c22f9c87b88c70802154445e43eb868e0fac1408be703a207bc01381ed00320ccc0508bab035211c48b8883888e307b40f78347050207441998bab0352009c2858363078600ac00c91710b0a0f7c332811510b6234c043810319a90fae1f481d103de07b425f83eb10f221d487b833322e206a45d543eb897e2b6c25f81d10f220cc41f590b9118d0fae013801901422f9c0f0840108fa11c41f590b911550fae5f381e1080207341f544718a1e00ac013850b112e11c4445447d8a1e00ac01080270a16006442d885108e315fc8b884c70b0a11c40d483df207e3e9c1e143eb83a20c240fe83eb040e19d435490010e521d2c8649151028620d441c883f097a11f225fcbe707d2078425f8259119912fe20084bf04b223aa25fc2590d7a3f2c46043eb83a20c240fe82070b1e0d421f4c1e12172237a177c4ad1f46470a0f0c1fd07d6238c0f0823d0b464dc40e883090a1e00ac177833f065e0c8c35988391066209c41684d510b2081c41a83e90c7612f41d586a325321294225903e85df07f417788e287d7078447181d103fa2004409881d065e0ca445488091006081c0ca83e90c6618d41d584bf10310bbe2d18ac483c307f411e88e30b464dc4013802101862f841f58813103a2024401814309aa07f42c681d10612081c1f490010d620eac3948fff0e961d4c3e682ef0f0619d43198635101616ac40c833f03c215cc25e84a50d464a64334844b10ad0fae4718be110a62f940fe80a70b1a008428289b5072a0e3c447885b098e4a6423188e5218a0faa447c6b3004214141ca838f067e07240fe80a7047a168c9b8858d0a1e021c26690d3112e223c37286ed09aa1de43eb8fe725ee224c44d85ff08e61a8c31d92fe97cb07f442684cd111126d60e481fd014e2f9406786e51ffe40644da884d040e22224dac15d03a20cb418581fd17da081c44b888b0cf226d25f6d30310b52f96043885b26062132429c1c903fa029c0e883090d564f445e1885310b6131c34049b58a1e07bc27e8a0713692f8647185a303a207f411e8ae491c72f9c5f28be1217207f40e8830910b6225c41c808706c6072486988e30dce051437b88bf02d92f965f28be7a17220725f2cbe1217207f4463885b1072081c0e48087200242ac8694be197ca09645f04be5a17207440fe88a9118e0ca444b885b040e0fa480083ab0e524c2c3a5915111c522a60e8830903fa22841948889109a081c1f4900107561ca4985874b229e22a25f0d0b911d52f7e0e881ef260a43325eec32f03a1237e46f881c97b706fc0e1805297ab2d2409a4bcf80a24aba5e5c1590c8e45d421183029787021c84f4bbf82b2433a5decba503152eee0e7905103112ee605f802e976b1164892860304f52ece2828533175f014c0174b35a2ea0f3459a4bad852a07ca3eec5110fba15524a4d1d90ed514d629a93e28037006c4a4433580360cd231fc01b0c7d144e00d851282af006c0ab4ba5803643aa5cfc01b279114f600d853c8333006c0cc45fd803617f25ccc01b27ad2e5e00d90a6971f006ca0347f380361fca4dec01b13792e1600d93829703006c9ac4b7980364cba5b9c01b25412dbe00d92b296db006c8b94b6b8036424a5b4c01b1fd92d7600d90368b23006c2c84b59803640420c9c01b03252d4e00d8ff49697006c7cb4b4980363e5259dc01b1f3100be00d802e8a23006c2884b3783de417c43e4b2f91ca2112595c32310f52c9608a8138964307b49d44873836e21ca1a9c1cd06a5138621a84e08b5b16342d6461f8d4e187a05ec0bd00a52c7e28e93c08e7702fc39d4b118c764c4a2cec03b0b392c3608f8fb293cb1ae44f24147824a051a584c06f225502de05b8b2a960b02dc5e54adf816e2b7a57dc0b718312bb605b8b6c95d702dc5cb4ae9816e2e02569c0b716a52b0e05b8b04940b02dc60f48f3816e2ffa465c0b7182122ee05b8c20917302dc5f64881816e3052434c01b047a07f483942a985ae0aa2430c2db26ed215e2e4923e904310e47bf46c1817e4dd2272c1cb266d02463548090861707f443782071081074627290bf03da0c2c0f781fd10421b041038e711c960744265858521c639ec16782bf1101074642b84e5013a13944308ebd10ae074406c48618996139242cc149225d20860f781ed20ca139485f8896861713940f781ed20ca42fc360830b061a225a185c30b09ca42fc455430b84ae0c2a360c4e5217e216a185c82110b20c3418586c11081216642c8821109a0c443608870904307bc0f6906510b22224360882090b3096442bc4e5227e2b6a410c86f062e2122360c82109cb1b040f781ed20ca139441681fd104e081c56946c183de07b483284e515d222e441746798056006408a44e589ca07bc0f6906503fa08f401380190cf21b0440188cb01422b0a360d0af11e519e61a3825709ca07bc0f6906503fa009c00c88031012028450244e591e6408457580c503de07b4832802700322bec05084e51092161469b44e595f61b045768aeb11e621640a284cf03fa072405381ef03da419419e84e50d96069c43087530e5e1d3c42293d106960bb433c82bf0a5513960f7811710d2046c42b81db08ea139242cc0c5004e00640508b088d83) (ReplayFast.packedGroup 6 0x1c1c0f0820303ee13ac1338243273a0afc72742438056033440281d1065a07f411e9204840700ac066880503a20cb440181fd0f222024103823d03da48146f441e183da15cc1188dcd16420afc5ec820282db3384681816701fa00f407093bf0d7e344c0a4c70727490396066802b100a074419888010f2220240a1832d10060b0c0fe82071016072c19e81ef03da0394403816d1c8e2dd40a4416d83fa0cf40f6816d06c2069a0b6c1ed16ce0afc5bb40e5819a00ac40281d1066220043c8880902860cb440182c31016072c0fe833d03de1dbc1668817022e13440d340cd805607f419e81d103de009c0f68019014e033442080e510e20c8c197830b10de20a405081430392021c1618d0315e6069c682811705820b3443640e581ca1aac35488790a9e28c2072c3471082074418481ef03da03944148333175604fc0d4887f10ea12bc86040e5a17e21d2066c02b03fa029c0f081d10612009c00c832d0f220cc405080cd01ca209c416820702da4f443a98fff0e92090c8a8867d106a432409f908682db074419886a9107e4f1c41c40e581ca143c27e850b0a0a42e442e40e58056074419687910662009c00c80a1019a0d8c0f080e5058a1d6c0b6813f028a421c44a42c583a20c249e886a90bb505b604381fd03a20c2411e86fd02ce03f4472813910f6118c12e854f26f6226a072c0870056074419687910662009c00c80a1019a0d8c0fe80a706120cf40f781ed040e050c89c8ce11a0633dc57982c30ae6145c37e86ed034e05b40b387e901ca0b1401a9195241610dc68a86a1018e4ed2066c36303fa029c19e81ef03da0334573882f1112021c10382c315e6340c67b81a7058a045c166887c86c707340e4882e86c30b041628e48858707f410381d106121cbc3a78261848619f48644149834e0b0c73740cd83a22104196884c805705240f7802b04b2153c0668b3705b6417c44340cd857a0b5c35d402b829209640a4826103a20c240fe802b1006213405381cd06961d5c3ad87e70dda033c066850f09fa142c282854f0aa2218c427839d01222cba015c02b03a20ca40fe802b217e2b741f4836284c30984015814907d20d841f581d103de43345ef8185097d0fae03f81ed10b64eb4065802886c316dc0a44261805642fc40e402b82920fa414081d1061207bc0f68259066618f43578bab027e161433484af00562004401880b06c20d2c3ad86fd116a2052015c02703da006405083e907d6209c1308827050205241f4802703da07bc2c2802b00321c7408a84bf819631721f5c28103a2052412c83e9066618f4357850b0b0a19a428784fd0a0a0fac04384c710b90fae0e4828103a2052412c83e9066618f4357802703da07bc5d585850cd212bc09f801901420c240b686f70eaa0d2c426826187d62b2a11bcce51a560a4468b414983a22b6c19781d1046e05241f48027003202841918261097e212450083eb87d63392130c1ef03da3ae4565884504c2212225fc363050207f40f78207108a098433c8eb91bda11f61538d7e88e318ec9724237857a052423883e903fa143c0f784fd0a1614140f68a8510c60d8c16782cd040e1a440d9830715790526238814903c2074418481fd0a1e07bc27e80270a1614140f6801908fa0af483882cf059a23d434881b3060e2af44318859046e239c3db80a088fb11c41f481fd03de07b42fa86bd08fa217c25f88848d7b07f428781ef09fa142c28281ed110e218c25fc261040e12fc14e8dd888fb07f411e825d0bea0a040e8802700320cbc050823703a20cbc23e84810cf204e223ec50f09fa142c282885c846f05241f481d1061207f4103847d203212fc2b98729053a08da35dc88705aa22ca33ac5ff0c6117d60fe823d04ba11c40e883230bb7226c9e3889688fb07bc0f6847d053a0a2467185ab9bb208ac6fe447d87d212fc23e82230b1f08ac722447d87d207bc2c78d1e88e305240f7847105b60b5c59b8b2f0b560a74144829f1ac211f44728bdd19c6021c41545ab88e20b5c16d8b37165e07441f481fd097e081c4728b2a8b1f0fa414382851ade11f467a44bf83de07b473c82851bd511f60e8802700322b42238c47d0bba11c442a447d87d211c40fe823d03de3ae412e81ef20be0744422826106462122238c3e903a207bc01381ed003211c475c8e0d15960a3c05081811b2d11c60fe83e903a208f412e8363040e009c00c83eb17ba0284672832314010fae1f4836303a207bc013801904460a441538d1715a220321b1c1ef03da39bc89d8dda8293074418481fd067a07bc0f688230b1a0fac41286a706c620642678471100e0b3c16685f10d2206cc18388090c6a05244019169219111c61b1881910460fac41286a703fa16340e88309047a17d49278ae510110d8e1f5882506c620241f481fd03de07b482f880705ae098475c8e6f1ca237b42ed8207239e322a1f5c3e9050200ac00c847107d62b2409c811502720744287802b039e06147fc886a88e3206423883eb150a201c1f481d106122b2446185531012203c894874d0f26073c7fc8815102e11940114471850200ac00c8b2507d7120440e43e98502143c27e85ef0a9e0a0427e850f0bde074433181fd047a13f400c85531f5209740e88665004e006419780a107c507860f08be707d60fa4238847d04b222aa23ec6bb08fa))) (q (q (ReplayFast.packedGroup 6 0x1862213c5410a210fae28085ee87d3136426d9281074213d49424359806e4802164c26905920d645d88b45054e0dce58d907f17450d8e012821c86b3413c1648359171606fc34d82d31f150d66164835905162d121b0c39b05850d661ac82c9168a0a440b680650cca0b245d84359973a0b260b6806506b20b24332836116ca0a7c58c436185360a7459e43598d3606fc169835904d241fc5a6829d17d10d660b680651f1619945c68b4305062d1a185c2bf00990b8e11284ac85930b241718b1b052a2c72171c29b05422e72164cb4516320a5c5a342c58a660e4a161c43f04ce47548cc420d85c60832160c4270785090e1218bcc84cf10fc1bc426386e61daa121c39915b1080e26c84db074a1eba0f5c51905224bca0b6c243037e06c40b6862d027505b60df81b10276090c28e81eb09aa135c0b688bf0d2a1a340d881b9209e164c90985410406198c2c183030a22179c1318b8d168e0d6426442038486413c10184af0d2a1a34133866e819b033454e420384d2090c1d38525037e06c48c741eb8486135426c8203086210a40f582c1074e0b22160c2c5166507ae101842908621a5434684af03d619bc1218b2317ae099e1588243095e147431685ef0a0e0f8c93b83d88407090c9248bd304864924101826704d306fc0d8813a84cf41fc5984203848614940b6826924924a1c5718c1304062c2c1e4804118023ea41f383a117e1080e0e184d5036201fc0b080cb01b223ea0f5c16d04d2090c924820317a60f1c6008c1307ce07ac5f842038b06090c331816d04d21a540dc843108520b041618017004a099c0768303043a0c2c5db8bc7169a2e4c5be8b8d0b86080a185c1eb018e301460b83e717e90b0e21882c102da09a416181eb058a2cb459483e7164d0b160df81b120fe04ea161c4310582090c331816d095e1a3426a81b10372135c5db8bc7164612241ac8b4d05862bfc7c189fb27250b0e116816512a50b06121866302da1a540dc925d079e0f1c1828b7d176e2c8c57f9265044e05944a58b92848712bc34a868d09b2135c26d866904864f941e3802508420b045f4842f17a50b063468695095e19a42c2824324ba136c1e781c309aa06c454e89e10582033416142c197062c1c1118b54848705b426a84d70582090c162858515750b162588585132509a618584b109aa135c26d8aa284870b0416284d509ae136c12184b11546100c1ff893f152609a41f38361085e10a45fe8c3b07422fa2134c26907aa2f1a121c2c1058a05b426a84d909ae0c2c1ff898f13222614205836107ce303c600924b04850d861b084350486492c6128bf107422f4a1b0cc31201e2ff2185c4d509b62622162c2c51826492c61182438876090a162c42f18450b060b684d50582262c34a868d095e19b418485850ae6135426b84db153a2aac557848b091a162c18583e7058a427453942c589aa0b1426a86950d1a12bc336832314ae27842c28aaf0612446412889fc861715cc34a868d095e19b426a8585155e136c54e858b06123f8453982571272033494d8ff70b510b1612b893885831a5434684af02da19b418485850ae6135426d82c1065a262c54e8aaf14e6162c7f042c182da303c13182c11602070c26a81b11316278404382c381b224e2160cb4f054e0a445949357172909a60e181b101b1098e26a8a268487098c1214267885e10a459e8b33018e2c8a0b6c16d209d098e59e842f16622c8c1d39048848710d459941e188d22aa20b6c4d504c6135c55584db153a492c0b6818104860c2425786950d1a0ca41978a5714e618d40f086690ae616145578195111a27f4129893883c3198c0f04263a49605b40c08243095e099c214842f04d241fc1318be884d32c3c61d8663186e08c45ad4267a49605b40c082431616099c61284351862198c615823116ad099e925907f17a5098e33183e2848705b4121833104cd090e131816d061212bc34a868d09aa06c40dc84db031601fc04f809d120a277c121832f139a15dc4f585850cd249245988437184a031c5e9426782da06fc26a869b24960cbc12189ab139a2e9c16a82d3136d098e26a89e08487135426c84d713ce27a420589e082db06e425781b1031e1a54346866f07aa2f340ae81b9095e45f40d8818d2496063c34a868d0cde16141ea816d17ae12bc0d881b9031a1a54346818f0cde45f42c284db09aa462404b81d1074a2f6c5b54203844209a20b6c4af08c62f340b6842917a505b634684d509b62abc0b681e388062a720f0c1e303c249745c48b6104562d020f0cc0b046207820f1cb1315de2c2c112848915e907865a7848916ad05b649c916f11f1049e6ae82231d5503962c185870bf903362018aae815b05fc7d040ab8aba1b6c362402b853e173200ccbb5024e116a008c02b03a20c240fe80cd100a0cb43c883311016202440088030396050c008874f0eb63f8c864401183fa039405580ad019a00ac40281d1066220043c888090286200c103832d1016072c013801901421ffc18481ef03c607b437e816d03c2004413188e5100d078606681d100562014401832d03fa1e444048207047a07bc0f68dd904ba08c42c28e768023078c06681d1005620144018331100207b40f783090ffe009c00c80a1065a202c0e581fd0f222024103814301ca02b4055816d0112004439a87170d7e) (ReplayFast.packedGroup 6 0x31a41148c6e95e708941178c8285d334dc1748227045a37a2578cd531c7608b479547fd99de1ff46994aef99da08bc697497592ea1fca015c03500552b2e5658e2f1c6e0e6c63a4ae785020cca572c22119652b8e642839d1d2d2b768b38ea895b73a941108f2a8abb378c1148e1480d3157403483e71f5a49ba56cce8504423b82568ccc107323cea565ce31073a0e5c639495b8ada0862030c95b159601845af4acb845608c459f436188560d823fbcf2f0fee38fa562cc4b18da08c46524abd845a34a2551c22f04623482542cc7704623152536d39d14da08ac9dc4a6d99ca0894682471f9e161c7c7034a338246183217ac2f714660d0429a8a3305ea06e2528c5310c1928e60eb896b20cd28ce10c821709fe4cf2500c6af0cd50ae626d84bf057127ee2e982b490bf2a5c51c933b1309208e42f8823053a36fa4f4c4eb250526d644c82ce9363010c9ed49a398c60e6479e8dab08663cda4d0c07725a925fe17882790a0e4a5a229c45304d115c62b8851092fb01dc10e4975807e04e242ec85d07b1189604d80950c4922be28e864d09e50c1e1838641115d25ae0898b7892cf0b6c16a896a92cb25fc4af82d712cd254e2b286630bfa1974318494b8a36197432884f292371a6434586308cf71904322833485930d0413482c90cf523e62b8851291eb3d5c660839d1e9123ae34888ea9113222427342f78ada0bda475c5711131239e078880a8c8f191c97048e38b0e160c44c42f785ee086246fc4e5207d233e1dd8718919b021c4b248c780ca0e42461c0250185230626d85ef09ea183244ec653113922fe44c8268916b110c19942939c1a37b41498d62911f382c4478d9480333f9400c45618ac219ee32085108c0f19ec3038510905b20b454048b3923a0b644944273969209ca457c6450a2122ae0ec84d6915318fc99644938926496a450c48d207d227632f8268913714d41c748998c12181428848978c9a09a2255c63f02ae12aa44ac21d0a0e09fa449c56b04d1223e1478eb691171594288488985ea0712443c23d03fa0d1432e85830b0e139428848858ca21974134487d9e3232a41cc8f1490f728cc16b8a6c90f32e7c3374875835a06ec397813288af014422b487192fa0c54528486f810e25da436c12f0262071229cc06f0a72085a435c5eb10c71ab4335485f904635aa42ec06f0ade40e459a83c2909f1a4c58f866c8763384c42780670761215e0e7878c90ab3b8c1538d8890a717f421f48518caa136a427ce1307ce3842426d32b16dd212614f8e1e908b2e940e2484181da00ba41fc0d701aa071241acb530cd120ce2c5901a905f246c49882d9124920b616b8a36905726e44d089a505b228c240ec81d120920a6047870e904f110c21f482585b22472252c63f0949023e01c86f30dc2023a411c29b053e38f240ec9d90802277a40cc5192489205e8e391fa902b145c28c8dca902729a416c8a3888b72cec22d480f8aca4c22406c03b2445202e25f827a90130ffc4c44807943a28841ff8a2e8947128c40247e58fca201c6a482231d3d201e11282311a1520162b583c28943128443948039ed23b3c7508f27119e3d9a400c63f09551ffe1a0850304d111a62348a1c8ffb08bc3fbc22d1ab111a62348a2a8fd31fa414d82851b091fa66c8828f1d611f966758e33045637823eed31513b11ede31885fb04f5115e22b910a8f232db406c474f835a42a23a6c3430242071239ad243123d1cbe086811310d1188628986208e3b415c2b283dc8e2f0bc43fe46db90d2093a362d05f0d7f182c21146bd89ae1aee0b981c48d4717fc23d86308d3736cc6d7842f1b691a5631e83230cd91a3603b81c48d07146414791910fc21c44945467d94320c8c50846798a2e07ca032c065179d14d603285348c8701943ee450980ca14222fac06527fd176e03289a2893b019424e45cd80ca1f922dac065136115ee032857a89cf0194273459380ca190a0cdc06503351416032897489fb019495444f380ca4f82276c065173113ae032934c89cb01949fe44db80ca4fe226cc0652809135e03292c689ab019496144c980ca409225fc06521b912b60328b68891b01948b0448b80ca1fda21fc06516b10fa60328fba869f01942da42c980ca3fa202bc06500ad09a603286a2838b01940e2416b83960c3c1a7816a8487072c18c93f309c9080e0e793de838717f431841bf9bf20afc6eb41b980ca2f3c1c7408b801e001404541b189da0ec20b6c52d09e50196134806515b241fc827406580ca09a4827820320fe090c5e0406583620b240328037037e2fa428c81f70e1e1b5c13482031fa62f02032c269037e06c4164816d00ca0f4c1e883c507d2070c0d881b9006e0b2428c81f70e1e1b5c8bd91791fa62dc45788bef047e2faa0dfc1b1087e413c0df8bd7091605b43308064891706c421f904f037e05b40328665091a122c924803709aa1a6c101862d246e0e545db8be3178e2f045e68559045e0f9c025925f1fa512360d8843f209e06fc0b680650cca1474316921307ba49745be8bb717c62bfc3418b92837f05b403283d100860f141e980c7059230dc6028b0f047e305a0d8c1bf036204ec93e8b1920fe2d32245c16d079a01921b9c4671455070e6118c0f162e08fc62241b9837e06c48de81c3037e06c40dc843f06e62ea221fc1bf0362)) (q (ReplayFast.packedGroup 6 0x1c7417490d71836118c29d854504b600444b784850c86113c9c9887c8e3b096c008871d0a212fd629d854504b600440d785b30b720c0409882b90a220acc0e781a90aa22fd486b8c231836164a611c017259d2fd60e7825b24ae14ec2a28011035e16cc2dc830102620ae4288855708c60a0412a81ad0aa209642db85a3234a143442185790e32226c5fa8c21903a388c8e48f4897eb2fd443e8c211c4608bc7a44c21965608bc5684b2b965631c25faca6910be23ae18d89848ad7207477343018502095429d8545035e06b40d5855104b216e42db85b304b6004418088eb10860ba459e8eeb17ea0ad425f85110ad628025fac13904b600442d184db2426144482f855717ea2d1a475c5b707b9122e2ac9084860304e408685b90b6e16cc12d801108ae122c038830107b2308415a859311d64242610c5b90b6e16cc26d864b0ae1307e04f80971691306e3058484983304bc60bc4eb222d305607684fc92df26cc4b789db26f6272243cc25b002221e2609ceef1c0608c46914c11973e3f4224ec44b0939303e00f80c301e121be437892495e7210c1ed4ae595e62b924fdc9fb17ed30361518ef0981711c492d4b2183762c82604c63d0665301e1ee8b0f84aa210a57ac25b0022476c587905695b34c9c77748e191c22b6457a4b4196820aea480c9011dd5301665382a718bd107e272841e980724e449e8467128930066f88bff851238b25fecbfd053a0a246354bfd99260a1463d4bf99d5e380c1488ef097ef0ad48f582ba97eb23d48e492e2809f0e443d7804f07721c625d7c55b0f910dce5188373144d1d0e03e8b85175d0c0612d801106820b243488571097e0c0216fc2df0e8607da04cc607013218dc31d904a97872f0c7584bb58086135a4cec99d1769230632688c104d1115e5ba813917da01bc0eb897487fb115c1fe4bf383b21fca5f8c59504b630bc88b4bef8ab6130a5f6c1ed007e01bc8d88b4909150bde1ab82f704d10e161c28052918f14cc4634beb842a093a339c59f0ce603048a54be989aa14425f3c89905a52f96305838b257214dc1694be38b3e2f8a5e0c2cf08ae0b3256ecbc115ba08bc1128e8c97832f0471f4be38182093a5d5c21317552f8613890388b1f33d42c78dea95b308a41178dda957b1afc8db495383da254a470cad91c150b1e16388e1157a382a5efc1b5049d2f76078827e9547010c9f342c791c22a8c1634bdb886a3c1a5ebc171252d2f4e1518edc979f01bc5e6c249268d2f1e73f8f03044a38125e1cf05052238125e0cde5045238625dbc623087d26764ce8e190532390242ac8551c012ed67038edf05463c325d8c0f104f923866908e0104623b82432cb7307e90c3e4c58a73061e295a402d369158110b6216843711c110b62168db2892f125c24f83da89330f8c1ee849910091ff65ac815a8fef1fdc43287fc975721a43154af1849212fa4e1c9550286270a432c23310c92bbe5788aef046208cc70a42e99bba0ba25d4cf151e2e39740348e8896b72d6c7164b65885634fa5adce270856389220cc42b1e350dfe1bf8418831306cc0c44b4d82a226ba0bcc17f02f207124e7c69911d5255e13e932b09f903c60788b5a90e3255c43889ce8d372d3434d843b16c92e9e9b785cb160f03d40788b0704f12cde3598b3697474cac26d48938ace224a5cec805256a136206fca2f01be24525ccc43f110a074245fc6ad0cd90d0e1a188be972f3ca46a8815f1b792e5627f84f70a0e1c725c9c5eb0ce12e361fd8b8b8d321a4c2eb8b7289270f7424983e2897712ec1f14809930a20244c94a55880629525c4cb7307f52e0e2218884831306ac0c447ff8d6a1ffa5bec39b1fa52dde18d8bc2805710cc01540ab844e02aa5bac1ad1f89077611181dc89db073c276495da64a0c5c4ae48e7837a239a5b8c40527a521362d8884c85c7145c171461b8d52186a5acc64116b11a56090937c86771acc34a40bd823e02f217ec5d305f9037619d80dc85530c4c154487f863621fa261c23109852db615082a31b2d2da674b8f411cca3ce40348f44897712ec1ee457184b600442b84b679046461a07dc5cb01f52d962188f5296c30b3416981ef113128ee9908b9690f721ec16a8a3a96bf006c3184b5b81ea07125acc271060107860f08ab0949b29347734b5783a22db25aaca19141628c499d896290bf217c5344b4f8a0e15b452882688133026481845718b2215c25a6cf5d20d61a6a5a5c9c913b60b6c4d34b4793b6272416c89b2968b048c23d813a96870e6477246078c0e09a207dc5c901f52d0615b832704fd026634886068127024c04c802e967f136c87e4b3d93c2276423589ec967718f45004b378c7609a259ac6930cdd23e634888f8966727844f6846713cd2cc6089810d005d2cb62318ff90fb92cae1cc8e20965330bc4b54a4d872e3b924bcd1750846191a255ca4d062a25e21c1c383070a12aa593ccf1044e379a592c22d04423442591cedf1c0e08b46934b21836601f45a54b1d862a257a17ec2fd01ea09fa4aec30d0636257258dce8f1a6a088c70d4b19a6f22c64687822119dd2c66113822d1bc92c5e75182231c712c4e3549094961f180c1644b0b9aaa088c7534b0786820712572cae518f12c0601f84d695ff00dc8bb439380a2048c1c94ae595ca322257ace7b1c0208947704af395e6) (ReplayFast.packedGroup 6 0x97242acb251635212611682211a19089e6768de3044e3852152c2a5175e21544248d6490ab0a6414b8d6e854b21545b68e0d054a358a4dfcbb9137e0a6414e8e14977326fc5e98e048ac315841824baf85360a5414e8da88e771cec65f4ba997523c625cfcb8502752dfe078827696d732bc0658d3096d338546568f2d15ea397a596c71907ee166c1c84ab995722872583cb07087610bc6dd4a23965a4f545114b5196e61c62596c91107fe245a1b3c367007300e401e8cec86cf35ac01d8cda82c7058c1b34b0f960e3dac2198dbc960f36fc7b684311ee92c0e6e38f8108663de20a8d24702a224da43cc8791d7a014a57ac51922f1116e077845a95ab3dbc7b9842f1ed12b4650483fa957328bc202891495370d0413b4a77a4b60f6a467c02f1412233a448c53721d91e768df81f28ed31da479a440781962242000c0010f3a101a538c5132245058e0b1816519b52926324865509e504f609e802e90f3074443c82029187106479044d78ff6135c461811488a713942294a438caa28d65d185ee926f4114923850110011a7654d893714e22234556445da0621a7422e4a17880629ba504c0bb177121de34588768b2703c42c94a018d122b524bac46b08ca2ae20bec17d02ee071224ac5310b69114e825849508a613824b7cb530cd9174e2e9915c91cf239c71444e189ca41121b8c37109c1239e9fd8e2c8e7732ec2178cc286e30dc439d83711eb11176091845d0d231a2434844e19eaa13847ae46918d221a643034879831e05345b541e183c24932416c0f72735204e7db804c81570a2c68e8e751d963b54769803b01551ffe4c988fb080626223eecb0704f51cee2178f4c8e6b1cd48db471d96d6411a1b1c98b010e24e217dc56d05f60d8c2c940318a9e00c2321c5b30ffd0b2632182c905b60b54521468d90262a5a321c2c9146a0b5c53b45718216043c0bb886910d9115e22b8a1c8ad700749364457952e0b6c534438f94e628fc16c8ab0860f06e45188a1905b2282a180c91512520b6c4a242c99462285c16c8a08857327344f682d9136d087e5a9866a837320b416a82db1491060e3578878827b2d24029409991324242018d0b9006101865a49046809f01cc34640318062154412c85b7009e026403084cb07c5018612d8011267204442d18097030625d45b583d9090a1cec030860b103a20ac7818e05193a2ebc73f40998aa200c40278b2d0b6616dc12c85b904b6168c04c81b906020f7409e84850c1620ac7018eef189e145c2a2853b04aa07d457a870b043e39f20dcc13320a23ee43a791b3024620ac46383fb0ad502662a88031009e2cb42d985b704b216e412d80110b460a0404c83dd180e151409e9339090a0ae45cf81b90c0d0ae62db85b304b600442d181c1059220741fd873b05710b265818b51183a2fbc5bf42b992d60eec91a41b98aae0ee4610413da32e04ec8138ff91dd6048446384fb168d02662a88031009e2cb412c825b0a7604f409c91970276409c5f881b9024213ec5a38eea809f16dc2a88031009e4ce404c83e307ba061458782e88133013c2a88031267216dc2dc8181030621e2030cbed048e210a027c5b70592013c2d9803104b216e412d801101320ae409990511f72239c2a2853b00c20c1c19940618b6e018432140998062154404c404f8aa200c402781112671013e2db804f05930f7458780da835f21d4127404f8aa200c4027825b027b121499c8123001a305a04cc25b20aa4ce2027c0310aa216dc12d80110272465c8138ff90226095446387f308ae13ec92686a100e22da2018c5b90a7616cc2a2825b0022073c12c80990fba0ccc1648551071e013c098863d04aa06bc0d485b700620c1c25f85110ae20ee440e813d07c619945b389aa827b16e42db85b30279013e1c78259013214ec2a285510b66096c008804f167a3baa1c7c96f0a7616cc12c80990fba09542a885b70062036c0e7825901321f74199863d0a8a14ec2d985b70aa209542dc825b00220b244b78031035e06a418384bf0ae204f61e68b3f20b500c60988463039e0c240d6825b0b46210c86d871907b20f7482f866524ae02b493c838f0062155c42f8d6915a204f47a48e230e3a07da4b7c1cf04b202643ee833304aa14ec2a281a90272096c00885b708ae0c1c0768f8301b5115e421845707b91f7604c81af0c8716e42db85b304b6004459f8b9f1401013e5a5882b09f6182c848804f11310c0612d82b998463e0a04cc545035e15442dc85b70b66096c00883010c8602645cf828104b600442d183dd090a181c2ab83b901b6308204cc64306020ae4140853b0a8a073c0d781a9038e154412c85b90b6e16cc12d801102720aac82f830704b600442d18bf501321f74350896f11ea4b8c0758fcf0cf11f7606d87dc97eb0f742ab83b901b62cf440e8d4f1ee2421471b464386020ae418482810a8a073c0d7855104b216e42db85b304b600442d1864308c62e7c26484850c16181c47c844f0aae01c4050803110be2b447a48e23273e4722568cb2b15a24e9428b871da4fe1c2a321c1cf04b6495c18082b90a7615140d785510b6e16cc008813925062fc4038838f07b213ec44e88f9249a2da2180c2b904aa16dc42183dd064e469215cc53b0a8a073c0d781a9038e154412c85b90b6e16cc12d8011060204c415c851117ea))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bc25d80d503ae06e405893651472041e00684ea8163121422785330246096c0eb80af01aa301c0dc810d0976094c9e783af041203f403f8463018a02544b583890b4209cc155810704fe21b4921813f05fa26bc43983d90d4a12bc2519389114a2024058831b039605a437c87e7012226da251d005273e388c65c91cf1cc509ce0eb8273001a1e32139c2b5061203f412d813f036e22741ec84a310e61a94058939f106506e601f846316023e740db834111de235a091c25703ae04cc08e90511f7202bc3ee84830d8a06e409182b30b962aea091c1d70266048c08f91b320a23ee404a809b04e629442218659112d06e63ee848308c602bc36281d70266035408e90511f7243f45f8936f205e4e4c5aa81b926fd1b1636281d10c491b1606a86c5056e25e60f786248fbb075c05793390c5a189c31781d7267203542a4853f0fba074410f47dda3661b1415b81ef104d1b160eb87dd0a1e189225dc3a727d1125671482251d310c162f58587148503667418e09044a3c3a05acea7044a38f2059c52515ad02c6452880903964d3c1a840af83ae02bc23f9391090203640589067200e3ff412d907f041212ec9aa93f7092a443a057c1d701b202d4058939120ce41fc0578843227a0f72057c25b1ffa075c80380d9016a0c1443080af08f202cc058939120ce095c2a086c5088625ac28781d111ca294444246c58a36075c80380d92722419c83f80b501623ff4844846313921b1433385610cce07442c1809911af29dc46b456183a21582362c46308f20b9c4bc83331f4e108c362828d11af28345aa48618a36189c31785db0a7e12662d08b98860b095c24c84790906075c80380d901664e44833907f016a02c47fe825b060a25ac28781d111ca4dc4528889d07c50c160eb85410906401c06c939120ce41fc05a8ffd04b60c144ff8ba30cae0f8a182d39120ce42244cb83e307ba13040eb80d90162401c18283c30be3141c935430583ae036405a80b1200e3ff4844846304b60f741828ff3113a17c406d89ed1356273443089548933095c057862f0c5a075c80380d901664e44833907f016a02c47fe908904b6301c46b896b26e212642bd48d7932e03b446b827a932f23bc174828d135502be0eb80d9016a02cc058939120ce401c844825b090a0ebc9e7825712d6301c87e89970ede23bc14680ae9837146c129853f109a214a60bc65f1fe130361198c6e906725544e689eb1066277a603c60b27da12125fac8a12656237a1f5c4f507d52fc67dc9051174e23ba3eecfb920a21f744774abba07a09fa521c1d116a622fa44ac07701e20be444a49c984b614848048a42900f01dc17c9233176102be4038227015d253e9b0897a8487090c55d44618a26118218ec31d129e0c644e44befa33613ea5a1c09501362d2218ec317063a25da4ddccc1044a32124d6cb43192d02be41580ae932f0ebc96848d7a656202a3f4c7e911ad253610c84ff25b50c4e4dd8313129925b647781d0928f28644d5831b12c50b061278be326b503de07b82c0893f25b450642c180f2127c160430587ba12644218304841b156c10640af935a251c4d289970b1a072c0574beb844a34525f0c2251d11006689280188003032c0004bd399f6088c7264a179252285c53f4bbf941642845154a9b99da35541538cda90172a6c40540c380d6030a304c60903352ea62188ee894bf3bc41488eae94ab295452f4b97856a1fea5b4c2c5075102ae0558f268e5f06b40dd872f026d02ae0558e3696b3119c4c74b4f8dae48825a6c29518192cde152926b0519106e1d0841a841b08841064b2b9656388a53bd149054902fe05f910892670c8486c48f9867e2cda05cc0b917d523661918932849b15a412644a380f2128a420c1ef1081222e0f6888a915f004412d88d884e7143c13948ab83923f1a44cc69911f1213e2b48b4e8d83196445746bd8d16213a145c03f0d790836145820c8b9f0cfc4554345938e0d141e783d507ae11e423f801104ba0e9443b80bd0b9e308c3608b1b20aa108415d869b054a289a360c6db049e00fc3a745cf983e13b48264345874e271c1a24571850229da1a2c34507b6158c12e847f072a00442b886c10b9e0e945cb887722a6226415a8be1035d226606f8b691dce28344158bbf1131173e008834507b6158c2e746c1868a0f6c2b1825d08fe0a0436083a522a60a945e9828d24b6452417c8fe51f4d1b0600885cf8242424416685cf172d15c60e78f890ae2063c3608b4c8ae341347c484ec868b0e5423f825d07960fe42b883450022146c2a083a50b06196c288809916b2092425f82b5051a2fba5acc3f917e22d649c98ba897e32f4c5f7c0df060e3b9a5e9c9bf12e203348aa938d0bba2b4469c457184ba0d142b88bba97730a7476d40cd819a24e25d7c33b21952e5e28d8426964f167c1c088ce963716bc31d911d24d905460a884f920892b4674982231c3d29de15292d105190e061c08ad092e327ac482840313bd226653b822690ab21545938b1a85a32264168430d861a25c25b6cba5031d2c86043896292db0c744ae831112d92c7616981bb049d21265e6826882c7058c5cb45d381da4b442e98276907b0fe412e42d196420b420aac56502aa432a07ac27b04f203d481e4227844e212441e4a0d92ba283458e89a4849b09349884b258496) (ReplayFast.packedGroup 6 0x440c281a127da0d0417f8861021e073c049801104221fca17fc14f0ba60bfa1a0c6b50a060c0c7c587b6849b0fd412683f683a7024c1a081d3002219ec2bd824921cd074e31781d30126004412e86270c85240e0498902911309249d841b7836606dc4444107820e39524aacca70522322a489c03b0446478246bc8d3042209ac34c869326451a4619c86908edb14445ae80b88bc316f42f046918c6a133c3b644598d221162469c025002a084436d48bd8a4a49d245ac51d23b922960af868e9143146401b91ee913b2ebc12e408d913a0234764489d9ca6324c0248dff006e3b441cc8ec5113a016c36786d10ec21c249378ecd078e0f2476c91fb1a3d22767628c931da20e646ff80371ca6032c68f92010d9e1d8493783c91d990236762808d112f147c446c3a315ad02366c3888d011a324c76283a30a3e3b34299889724ea347a44bce53009237fc7688b9b0196016411882231db239e42db81ed0aca04dc5e6801527b502366498d871da237fc76283c9078e0f1468f8ed91dae032c28b82310119016601e880d0dba1b4402c488d9d9237fc6c38ed11ca63b1475c8c9305360e641ac91790d9e145c3b08ed924de0f1c766486b826221aa439c0930216308a435c0931831218e3708fcc90c3024c12e48358c0e05a2284c51d1069064e1348509220a064a10fc1d10d5a14fc2a4821e90931a24563460d83a2183241ac6570c96136c5f4483389fe13dc8828834904f39341128e6690131e7433447dd96ba09723dec9a9122627bc5128a2910b2283a3cec6390c6e0cd23c8cbe522c91dbe01d91c524cd1d46895824d04d11cde458825c8d8b146414e91bf03ed0ff60dd83fc873f0e7c6a046bf863e056a352c6af0a3a19242c085b110a22fa234bc57d11591a3e85c89548c8f09dc13c80252465189689588488c1b14f443145a799a633741128cd08b431ab4072858316bd143628c879c8a17146477841498e260522275c68b166904de28d885327ed03ce81f904501e604da251c2ab1f3907860f089752499127e01b91d0889f24c4043898688871afc39a43c1951e2994541888d12590e7e5b28d4487271ac4263858712dd0e2e265867086931a244cd431387aa0f4c33842fd87aa4d4a139c8eb14d1075e5838b0e837b4bdc3a8839e82fb257424f83131419027622688a0812b0d6c3de4093812a075c0858111013a06f412d827303a20bf40be809326ca465c1d2813e85fb09cc04a81d70216044404e86970d1e05f48d3866c84e702740eb809503023ff209fc62d027d075e04e81bd20cd05f67fe809d812a027404a81d704b6094c139810f02164e448038791027605f483f82fd279e21841f142fd83ae4e4409d809504e6042c08787910a1e41fc12d900704a64dc447281d102fa154c23c8a51110a0f8a139c1d7272204ca0bec18516ae05f20efc68b0d2619aa0dcc429086a3db204ac095232e094c0dc82fd154606e404a81d7161a3fe45f7834903be22f404a81d704e604ea1a4c09503ae04ec9c8825b279e2d0a17ec095027106e604a81d704b604ec5ba8139204e3fe408e93910aa60bf41d183c907a609cc9b583c103a206e425385a685fb075c04a813b2722150409c803f16ea2c0458683a907260bf41a4884085fb02542a081d702760ea41c98b75272204e4580855304ae2c3417e82b103a225ac1a4c443185d0bf60eb809502764e445ba813916022c3425681211ff20ad417e8b430a1e183439b834906e2234a1a4c44311390bf60eb809502764e447fc8139161a491c82286470a1e22d4594427396864e42120c51726a247ea0dcd247182e2fd20b4c535072104fe1d790fc82470904513410780923252058cb2b016226b414e82851d8902c648c8bc2815f0d243b74095815e0254083847b08f202c2083c1d7015e035404a91b1020e2c04097825322861434444886b012a02bc129927909fe46c406a810703ae04bc037910d095a048c23f838b26c9048e2428107015e02548d880d503ae04bc25683a526c9041e057809503da1892058c25b0412094c93c4095a172025204dc43b1ad5025605780b1013600fc1e7812f01aa075c083810d08861c6412984bb01aa096c04a8bb30246003443041238a36096c2aa8479074a00349b28a390a1e07444728a511705041e25d813e813702c4057809b12f24efa04dc1d7026602bc12b9051012a026c312938512d902c60eb80af01aa12ec09180b1090604fc097810702d2025445e8a3882d3048c058853f0a92075c05780d5097604fc3138021001a209a083c1d7015e035425d8123016211ec241862d027e04bc01f809502d2003408341698502401406288411472466c59581b915fe01240b441b9992e330463e8c85191e089415f8b2e820f048c05780d5016214fc2a481d7097604fc3138021104d02c612b8123025e02bc25d80d503ae02c41d281b926ca04fc15881d1020e25aa0dcc1d7015e035425d8123016204fc1d28095037223945c0896a8373048c05784bb01620e5409783a508f2075c06a813f021a00fc04a8bb30502401412d80c504a600349b28a390a16143c0e8904514a2234c0dc889d079a4dac2d041b991ce1cec4e288f102d3012c730413f801a2c02058c123025e02bc01f84bb01aa075c12d83af016214744ff8555021a041c5d940b18246096c60393cf025e)) (q (ReplayFast.packedGroup 6 0x340c94835801a20d2284c00d0a11116600684588c4b00343124137801a04da0b4c00d02d127160068a34935f003460d4895801a2252403c00d100d26b60068bb4813b003404e49a9801a2c0224cc00d0931269e0068b7e89c300342704453801a114a26bc00d09ad164e0068592867f003419f499b801a305220fc00d083d0bee00682fa893b003424e48df801a237a4b0c00d176103c600680f082f300340bc4893801a224a442c00d1109213e006884e8c0f003430346c1801a1b02436c00d10d9252e006894a9137003444d4857801a215a429c00d10a520fe006883e80cb00340324535801a14d21a7c00d069d17d600685f48bb700342ed45cd801a17322dac00d0b6915ee006857a89cf00342734505801a141227ec00d09f913ce00684f289cb003427244db801a136a3c6c00d0f19135600684d48993003426444bf801a12fa246c00d09190fa600683e880af003402b4269801a09a20e2c00d03892576174897090bb093442e4957855e3e724a4d03f001a4cac272492d853a099a489c00d12ae0094607490b925a2a3c5298a8b10b227e2422c0151f5d203e5428ccc8fab179c2f685108dbf00340e788448d6b2d9c8d587e886ff0dfc5a84417801a2bc44074413801a18a4311853f0bb6006a126d15310860932166cd99059a0f246b98d9918c201246b280371b3e367420983950746366c4a4926e882736649f482cd99b231846b282cd1b4e47ec1668da71aca08c428b870f0dc2367c0658fcd0016104c1ca87f488271c3c37082cd1b4e367c3d48d791aca08c47e6800b0a2e00ec8e38d9d0196022c91387070f12366428f86b50fea368c1cc8d9b0a66415c2dd91f31b32466c8ce843d1b42104c20b84b1078a3692369c00d167d0b366cc83d519b21b4c6cf83a31b360b3463083c703623672369cd9f03a2242c4ad8c611ae601241ea8cd9059a359401b80cb00b61b4c36f89131af21f542bf892e921735941338c611ae60124166917b1b110b3663082cd072a0744485895b801a18b417f42cd872a31844ad82cd1b360e646cf495b98c2242e6d1839d1b3d0b362db853327ee074428d83d105990c7618e89a714260c6c4b048e591ca242c70f82311e65242e11682331c89239667a8d5d045e34e214bc00d12b90a0e14a8283052e358246ec43323fd222693d804c8bc31c343e585e090d72b5c27c919e8a0714641538502801b468c00648678126242a410c4490f5d08a61148866893f28241fb443199620f14655435b893e208421d84311ef905b61ad816c845308a41178be08453377c1148e0e8e572b6c71d47098e1235ac01a8c7485970b2c39542f78e720bda3b6cc47181a31e21fec84309ce256c39c83fd04d109162c68244860b0c145c941b1809606c2343c51116a6176c337420d8a2e0832002c00503f1140e01e8819232a2d3c387428b8e1e00f415388dc8383140c14541558cc60552013c0270ed901ce0e08072836f06d40db45698ad22222301c50310d50e064728098804300841c0450f8a1e180a17dc68705f5060e2db81828b33024c5f6441b8a3e106a256c50309590ff634c83fc8173166405c4997807e028435dc17b0a061aea43cc1cf10f1127628e8bb6867f127446f42f7867e0bda1c0c0130701261e1ca8a2292f3140c4f446038a02180a4bac53322890bee34982fa885b10b46d848139026498a4b6c311212d25ae00d93ea92bb013c10d493383a2073c5b648c780863e6a454c4c3134d21462a5842688e71ac47e584c70d62161c2bf91af10a211cc279863d0fe5214626386b10b0e42fc2bf91af01262144331865112961354313857b11161fcc17885d71152092442148a99636108400b8c2327b91fce9f890390fe649b2428c4c70d62161c8d7856503da1af409b84d50c7a49b41b68814905f161c27984d50b4120569f893ae8fe700549ee4155a35e21442e5824902a91f5633185210aca07b48d786490caa135428885cb04a6055235fc58716a6181a195c32b0d7d1f260e78bbc8ea32c5c6a840b5816a3dda384c037007a3192261c90f010e258224fc8211605099e6da8c6709860e8c6db804b074e37241ca8d971ade00dc5be86cf0da21d8438487511b9620549d2849f05020a941428225011a35f438b8d7504ce37123a8c751098736fc09c809318ce2ce46cb874f20a24f9c0208cdf0196130c0ed93c708ea1d344638db700960e640d8882f1b720f143ea44c39b7e130c09c93e70026024c28f918913ae11ec596919b078e0f1494a83fa85df122417741b180ce00cc06581b125a5130e01887f319be1f246be85b71b96168c12a88431b7215642618d6e8fe71f246be825500de086c27b855124e91f262db8dcb0ab6319c2d18d6f044a1f223dbc28501191d4663383951b7e35bc6ba83590d9e1d846da8395078e0e8c6dc926f1b6d1ad6065839d0fe91a965858e3c8c07180c454464382c61a3a1c6cd2502c236421bbc1910d1d06c67d8876100960f9c0d8837685832f8c1c682c0859b18bc29f896e825304a416645d39de23bb42178ee88417156c031820a887f438c275843e8a07140c04991a08a071544551803085ff14843528a488033006421141d385fe074c09c407380e61d4217fd0e7039e074c087834105fe01bc10889330126153c12e4341812600443f942ff8222042c0e9814f0126) (ReplayFast.packedGroup 6 0xc4615685cb0aa643f20c7c14b031a308c326818e85cf2a3450e8985020610b20c7c5cb055a09ec17881ef0a3a13244e783c9006106362e582ad0296308c13e414d8cb2193426c8b8f1739052e2e581ef07d2052c19783310cb2199419489c104fa00940c6814d079200c42a38833078506362e5814b06620ca413c827d024a0b4c0a583290b960cc413e802504f204940a68179029e19940f789cf0a4a0f620a7c247042d05360a5832924ca172c198866504fa005c00f81ef0f91052e2e5814d0bda053c13e814b24ca073c265818c829f053c873814d0bda13dc0e7907b0e9a2e9a0a6c4cb267e0fa489a40ab8c92195421f8269069e198c0e88661039e4cfc26980ab0496307c0e0904c8157192432a843f04d20d3c269859f0cc6024c0e784c50cc24cfc2ed81d107d242fc0c88f891d7a40ec8af818f231a10dc932814d256a0b9c059841d00a60e840558971019a455406f8b1910aa119c601842914b60c445b540ab844e2ccc055880285cf073c0c7814d05cd134e0499140887f10fc3308663267d10fe2e285210bde0fa62f4843f0c92198c0e883e90b0217f41a743e98d5a17ac21f864907d217942f481fd0c3110fe21f85e90bca170c0fe84d28c33024c39b45c38bd610fc32686ad07d1168e009801d068114ae0c0813889a70cbc2f285e90126004426941fd847a07f45ae44df84921ce2269c59104b910fe0e885e50bd21ab43118093087e192c1348b5d0b221cda21fc1d10a7e10fa035c06b1f69037603580dc834f01ac0d344d180d61b2a267c06b0d0912de32c864d04d112d62f385ed16e50fa61f486d28317073c828818a894f1ab4404446d920a276420289ea886f043c36f43b58b0616142998136870718f44cd437b8b0a46220f5cf111c120a4475a40eb81262412073cb77033e21fa05bc51d09b61442035c0eb00d612ec582406b91022c1403580eb09a20f4c57d843707060e54236879907aa0f247d88a0517f623ca035c0b706f601ac0d480e703b62c14075807103d602cc588877081cf03ac0d681ab0126265a035c093002203ac01f846300d62d2430c406b81d607ac035807100da1d343c68f8b21d2129c1e983b517a2039c5c844a7899e134425384df15690dee1bd88b888230cb480e437b960a0dec1c1c1eb0a4a49d4075437b872a03ac56f841107aa0f243b28a050a5623ca131c5210caa160c29a851081cf3eac07340eb960a0e0c1ca8ac30b8607ac1e3852501660f1405b8afb140a2b7c0b084b504c6168c075823115a5098e26984d10aaa2bb42938533009222e4569826306f512d60f584cf09a2183c3168881086e12d4237879b0f5903ae26784b70f621f1407545c387060e545828ac30b86074437181eb016602dc4798a0507a2256c57d8881086e1e3a371c6e31585170e56185c30dc71c5c47945c383d6198c50243838b862b0c58280b70dc61d8c57d816103d6149426984cf09a21d9c1b590b9131220e44c8898f076e0e0c5d0476789a6133c4c08985253e260a3b1c3c507a223cc50287178f161ddc38887168dc7057456184cb15f61b8c3d587b51f621c443ba8a050e2f47ec56945c3958607ac2e18b05074602ca2e1c8b9160a07ac02184cf20fe220456f84110ece1d943b187b10ee61e2c47983c515f6170c52582b10dc60574463895711962bac2148af68dc7133c25b45c3899e059425b40e78b86039c418452b8ee62fea208c4d309a2503a1dac07100de0ed20f5cb05082207ac1e98ac288232c140f58ac315f61b8c2958a050792104447946e38a56281445d81eb158610d421d8b05110202dc5698adf006e0f24479855913f208bc525840f8302180a0f5c52b117628143718afb15a608c40f580b70876058491c82a7105107ae0f58881160a103c4658a2311720e8443541eb881e232c21a8b150f6a1ec43d987110f8a1f7c7e4859d23f207ac1408a4b15d21c5c5754a23960a134c268907f110210d458a87ab15461d841ca940f15bd1b8e45d852b140a2c141e288f315a6134c90d87770e221b8c20788cb007608c491c8fc92382289405b440f960a288c479840f078a2bea511c4d314462b4a512c28102ba231a511c51504623e923c7c06709a6133c82c8a248a572c1451183a70a551dd61e3878b11e514ae51183950a5622ec2688ac311020f1c1e888f315f61e2c21a878f0ee90ed65bd83b51789288e5118b04944b133c91e4a23944614ac45d8523158623cc51283d115f52896267878b0eea1ec456b80b7087648f2511c3c7160914ae1ea8b0484cb0afc142826485970b2c295456d8ada15ea17bc21905ee139c27f8507024228ca0f5c43503d5287e8a9825c942722b4999929a941f073480b4a0d80ca48d24fed0b913f90ffe2c583ff21390c361a3895106360c32226c44d0389282684589ec8d5f1abc36949ffa6822cca17fc66303a20bfa4fcc517210607d24f7d03907bd27a66c68d910362363a35fcf051df606c477b44c38ce23024334435b8d7e0d6c6e1826688fb169c11582311abd0a4e26189e8851f0a4c23e8267051e023223ec29108f927a64878a13143e15dc50d49d7963a097247ec68f0396072447e46bf86b62c0c133842f1b81003600686be905f00344174687801a1a1a1fec00d07f927260068bdc887f003421f42ff801a0bfa027c00d009d230600688c08327))) (q (q (ReplayFast.packedGroup 6 0x105c182851b0cce19842b9800b0afe003434c85890abe132c04983d7204e271c1e88091080e15444809317060621c476d40918122101e4e68a8114e6101c830892b142d078e1b2897a81231f640e6836511f5003604985b5060a15fc005865b0c9e135420b866703a2198409c89c716ea160c1e583d707a2238c1d484530e3200345998c031122240420381e30121105e2a983048733161432d864f09aa146c262866703a246242c189ae860b196c32784d50a361314182866703a219840728583072616141eb85b50732167c4ec8407135e4622203cedd1a4a08b470243998cce024c4e384a4860b196c3278395060a146c2954321938e0972182c3050b620e5433383d1098e0f2c04989c71dce20f48c44305872a0f4432d864f09aa146c33381d10b6a15ec42985ff0016158c4ba8a4c844714fc18240698d660c8c1fe405b89ea227a005c00b194101669e391888017002c02c93e91dd5016600580591df20f2477540599dd6396c024800b1c0e01647858517072a00dc1d18eff1dea49bc034876b1d021b3436c871100de48ec02d91f5047a031411791a5094a4d2c1908ede80b3002c1ea8eea8017396c0c182231c0e349c7ea8eff1dd601641e38f0b0a2e002c203839507323a0477a88430a66094c262846d078a1ada02ccd271c0e3bfc77580cb0092088c77c880d00b21b7437082f30da21c3ca0591f5072a14640598f0c8447381c6938fd50e3e088c59185b71d02254c33181ed0aca252c32e8f0d1cb63bfc4288395082e146402480cb102223c22aacba91dd913761d292da86a72554636416b8ba613d44734091a0be060c53a855315661aa4049893b148238d40b5846301221fac3ae835282d7060c2a98ab3148238d407e8a750d52409c2aa8a590cfe28a4088898d02d612bc26e8aae8aab22bc2aa83030c8219144284555830629d404985530a82152c909855195661aa449d88af16a619b425784cb0982278c4c6854d955a051443f454589fe13dc262453b8af614ae26a84c488fb11f42d38d6d044635ea292c1a911dd0a8601e822f054203a2290c231001512ae15592d0861b0c3425544db8c92195426d826289eb0a743db43ad8d620eb226cc62b04b913160c185548857024c2628312837306e47b5842b1ee9131602083d3098a13641ea832d1f42129494a86da89b34fa41d3852a898b010400893e9074e0094611928302fe2f52252c18304b9128633d857a8913308c7d086da88eb1c4c3988bd92259106e28b82310edd0bce6c88d8b05e6335c25d813885e7317c06582f31b2a358c28b8231239e35c2179c2f30196362c1e3841b074627a220dc093217224ba179cd8b1ac616dc1ce83991b2636341e88533086e106c1338519080e35dc04983c707f222720a7c093002213d427f8098824b060c45a40ad85e24a5c037897f0a0e053c13e82f312c2005c092883f0159117e3118893016d10fe21f834f180910fe63692bd18b510de1d288b48017032c28b92670fea1c3c0058862885b41fc059863087d31ab41f4867484c3050c1038260833306642bd441d83b22d1220ac4230c163f92002c2a30a3216f43bf84890fb61f843c48711000a1052200c56d06690e5e2008c53072e3142200c39d0736351a19fcc57188e08bc62642ad87f606ec22f418383061544018825b954604e20c1c1830061095638684f10d91071e7a58ae11e79060e23185450a9e15442db853b04b6004483f82590b6616e420e818307a63ea41e28017055a0cfc21682550bb21abc14090b90cca4ce40e3843708020b1c50489cc8803096c21f92ad103a1004475443f95de0ae2200d2ad103a0c6c20088fa886f10fc40e885f086e0b1a21fcf2b1c2a34bc2458f24886f4ab420088251289100620092ab05b22a9a216d08d039e4ce2156c5cd11be112c15642558aa210742a281831f52004c91a825b04aa005c00a83c50b7216cc12c907f08c6153c2db8011067e10b421b92371132085c0b88b3b10160c245aa828f1ad221ea21bc475085b15442a790b909090cfe3c888db0909060e20e85b90b6615142a785510a76096c008833f03061e441de41838b72153c2a883bd04b615442a2841d04aa096483f84630a9e16dc82884750e9e4fa47d4885707be004c421923503060c2421b842d0d3e1f941cc885e886f207434782b9062110b61ef8843275910762a2855124ea10742d985b90b6e14ec12d801107be0ee405b8c10883b41fc1e2874f0f010cfe944833e877b42d4242433f867e237c2e68801089612821c6c39903610d3e14d892c855b18fc1344209877a12920c9c62d163e0824284418f89be13f4012814f01e1053643680448033198c049814d003219941f1418d8b960ab42f7414d80320ab433285cb03de14940c6827d04f2270401285ef029a0f7a0c6c5cb055a063400b818f0a4a17bc2a68fa8831f0ab40c680ed0a4a196432681ef031e064c09c4311871a3c020c7c5cb064614940f787dc831b172c156827b0a4a196432681ef031a164426c86d2831b172c191852503de1f7433285cb055a09ec29286590c9a07bc26c88330685006615686590c9a052c2e5818d0646308c13d818f04ba182400c8525004e4d2a173c0df22aa0b6c50b4019855a052c0c68c231f060c8c0c782f104ba2f8c92b86650cb21934188889b027e137427d801905cd) (ReplayFast.packedGroup 6 0x2af434d446788ce13722afc399017514b600688c688270df41e043e98ed2398a1e5c08721e10ee60c88642875b147c1d183ca86570d3c716829f1acd09862658097801a025a02fc6ad08f6017c42583e90d4617242f4826116e64ac43fd813885a317dc2968446852f289c4b184b1145904d609a81d901260f8c1d19153094904d6049801107c60da41bf83df07760dac5a483b9076e04d414b82d106d6024c0088fc10b2a440c1d088cf00ae2f52168c203012600445a481c504ba04cc4d6810d06561ff209ac36b22a619141d08057026907761d785b110c905560ec8b9e820f041c04980110a8202ac2c187d4815702ac083c2ff0cc6074420940ab8aa644140c185530126198c4e3825d0abe0e9c1d680ab07aa0f1c11e80110a82147428881550b960dac81582d102fa0c1c73d8e551c02041c0ee8d208abf060c2a980930cc6271c12e80ab0022198428e86af16de157c12485cb136a40ac0be9053060e3b6a357c5530caa1b4a344c73305b9180630590910d1218041de438fa1720e3a34fc5fb0bad110e2218f428d0f4ba422d44dd8126300c26e8a9e8cff2d644ca467391863c72320c58f04622faa2e1cbf704f116ae1408b368aa307444b745358126154429a832f065216dc2a345358d5a194429a85c30722004c9ed86ad0ca214d42e183910ff6199c2a885ab0271170e35686a28b570e442bd83ed24ae0f6a2a8c5b10b56154442587ae8b6314cc18d45ab8d5a19d43d745a78a620c6a2d1c479084513b62d8928c896f03b4006811488b742e44f5437f86fe2e22214c6ad0bd61a8a1facbc30b4e2742147c35504b90a1e143828e87830fd41e083f7037606b405d849d12f21d3a143c287053a190205dc523078e0fe41fb80bb06d600441fb81ad017e134c3a78b79118e14e21e0c30510ed0efe0e886b30ce219b431b8a010a461a1a1dac1250a6214bc25b435b96de15ea1a0c18314fd080e006818a838300345dd41b9801a080a0d9c00d0271065e3ca86ed088a068c0cb80ce82ef154c551417583722b52088c02508b5043e69586bf194d042e3f989ee80b713d411b858f051216aa029c5c305a5003608890bf012600440c180530aa615042a580bd1f0e44fc5a981770216043c0e78341012612949b18b750222168c85f837318060c1c0ba800d01560704322911d1266491c19482770366016c5ed84291e1105d61838b3302ea238403782c682eb2ccc0c2818102ea01ec1ef41b3955e2a749298a7282ef0c1c0054175860e29b20a8c3a3258902f689f8053025e0e9405e813f8306218205ec093002202f4276413b92323b9a029c053021e4f9c0c1810b039e024c89f84d310d221b43c685a3233604ec184818503020ca433985b907c615cc0558151078104ee8cd810f0996178433f40538306043c08881cf012600440d981b502ee05d45d2813b00a604fc35e83b50ce10546085810f039e024c008878d038a21b45a4835b08420efc0a841c1812604440e78011183e070204bc1cf012600440c585ff012e307c38e46978466229223ac2bf08e90c6618c83170d1d0d6e1b889b106b51a1627a88108b6313e42d8437780fe0dda1c2c12b070917fe08f813282db079c0b645b3802a17fa21bc533086d052e055814a836f06a40db45698b6615a2327c1b50c9d192e0da864a813b06ec04e4021803e0082287c4f90a1d19fe7c488788cf713d452f465b880a1a5a1c9c1d10725193e0d488948c9706a4403409d83560272322c883164d1906144829f1ac10a1e133808d050e0a3a2d8c5070b9626d211bc23709ea16c467a4619887610bc0b3819d088918260ec9338844f058c0c882270d1d0cfe19f876d046208b4659436d86da44aa2ffc02500de1b6a2aec72b0aba08bc88045ed853e0a746b645e1812e073c1a045cd91c2185456e45c59cc6013479a45c3a0be181493545b9872a2fba2dac351203e20122d8c28919c5169e27a8bc28b23388c01d8d3c8b034dac008849e8adb313c638803319d109a635680e504d112761ed830507b9098629f849c83d73ffc3a4826080b7016c0f54563827200a4652822f192a01e6049928e80eb01d403c81c48aa30e94410437781fa12bc0b083768a730fd424f80ed171513ce049918882e7074482a806f02e605ec420802f0a72091c02b42c388520b0a26ec403156d114e1dc88648833178440c4417a7ce2fba003c615057e0b743a087470e621b5c0039200861b0c344a844078c5a0e9c09285330a6242e491b43d78a6613721e5c53309890e6633189c7143d0d1601288d304f90c6e28d84c4860b199c18281d111c64242182c4cb07a20f5c1e584c7098216142c385830126003433381d10cc2271c182825d07f20c6c2a98249068a04e4813903d14ee0e6422e826d1056037c1134399a48e0e644b880cd06062c641cf841915a10e661138b331e890c6e1e580930cce271c2c2825d07f20c1426583d10b0e160c0e8865b0c9e19842da860701ca0d1409c83a916d222445cb43058cce271c2c285870cb6193c18284f308f6160c33381d10cb6193c26a85870a2216ec2c284f30c1e04dc1e883d70796131c049866104ba0fe412482c1073226fc11389d9038e143459543058cce16140e8865b0c9e20ba181c7ff12e20c6c50b400d8b6e0c1400684170cce1984048c0930689003632d864f09aa)) (q (ReplayFast.packedGroup 6 0x2dd4021800d0e4e173a07dcb3312e202f205bc0d9013a02dc5ba810703b2003439390410cca26a41f140b781b202dc2f3800d0126004404e818310a22dd407d905509b103ee05b85e7013a2dd4049801110a2060c5ca84d8816f02dc2a980d9001a024c008809d0a3a46a407d81072426441482189b508ba03fc0be8f1d21760c1c1638b3281ff00344398f8281f7027481340b7813a409c04980d9001a0ac432c864d09aa03ec00884a50666092410980b681f7154c28e818d01b20ac400688ee81b3027409c4027804e1292063c67f131502f67678ea11ed23dc4793820d1c6d027604e851d012600440c18437018e03fc2f38192813b03640498183086e03fc962809d080e041c07d83e3017a445a07dc093030610dc07f91530cca0c8206cc0c7030610dc07f915301f6134c126847f0a3a024c00881930b96027420381070c5a1294276874f138e4e5c332812501b20a5c993888e824b134c0928a2715620b5c51f4125824a0a5c24a8f5a824b418c14d82851b0103ee063847f0a3a024c0088183086e03fc0c992c5013a101c31684ed0e9e41441fb80fb029a0f344d589e1136e27b416b812481f72d2407d419388a6214207dc0fb027906264598a470d0228f207fc0ff0e4e03fc0c1862d0a3a1acc12889c481ff062485f80ff0326031c04e84070306041c04980110c5a118c28e85d903564e7c77384ed105506ae8aa8a1705ce25c406f93690c3a0c5c1a6418981fe064c06381070306024c316851d0bb206240d5851d0c5a041c0c980ff0312027420385ef220a172c0e586650aba3aec4d541cb87c60f6403883c322ea05f41998f18831317bc35885c70b96131c8b885250cdd03fe063847f0326027420381070306024c07f818912e200449be8c1f01b5062607f809d080e060c21b810701260044316851d1dce00349be8c1f0312063406940ff8126031c2ec862d030606ac0c9809d080e041c07f855d1dce12940d7869921220ae207fc5d90c5a024c0c180c7035602742038437020e14740c680fe8357118c8aa8a170ffe0c0c9b481cb06a21d5c3f3861708f217cc92a8ab68327060c049819304ba041c04e84070326210c1ee862d24f21c9c8824193832619940c98107013a101c0d583dd00de18b432b81e5179a1b4a0f2c107018e027420381ab07ba024c0c984cb098e1304008854100fe12bc0c1862d0faa084c12893931e32455450b87ff26d22be458992e68357064c260925a832702742038183086e041c42e83e2824b155417940c7824a041c063862d03061b0457e80930022064c2a284370a3a06aa092c1250c5a0faa07cc58b25ed031e0928531013a060c21b81e4813b172404e862d21fa14740c18093002207e406384bb01f210942608a9110a22f9c3608735267e180c15940f981f203bc61183310565031e0fc85c9020e060c049801104124f34212844b002e031c1ee83e30326195c44988508413041c0c180930c5a13041ef83e3076e0e9c05990b90d82462411341f98b9218b487e809d0a3a060c21b81070126004412681f90ade01ec1e19039108621445f384c108220c9c8708bcb06ea08f48c4843d055e082457783b8841322f477383e9165621f47a4822f057107e6083809303f21094260930b0c7644741ec934b07bd07e60c18437049a041c0498017018e124c1ec84cb1845074e436810d02b506ae87086b109c60ef40d58461157a46341594195a5e201720a4c6cf0e26171209ac04b0f4503fe77380d39e92029665c8e231cc63afc01b82bf050a05242e2405f820e329464b818300be02946368c9d2172034c42d80ff0792010404985e108da25c461183a3093d03fe0c1809316ea11b409a897081a7145c1e283d31936312c01d8816814b31b42b18ac480bf18b40c1805f014a4f3c0c9405f80be02961d38c9680bf328c3168183020e325c83f84bb05e6312c56286c106ed01567e781f8801309844c584290186002452b8055144e29cc3c187570e7a00449f68a3f05aa4d1402f8aa880ab030c53984290012295c49c898b02860c3c35580110bd627841b1887f0aee12bc54e805527d615cc13487210b3e27f202ac4290c66065427489fd040a2f8a004c55313c224e400489fd014e10a45468405018629cc3558b7703a6262a004ca8d085224e420280c314e61aac0e688d111aa08f44f08209144e0c5c80f87570eb61e4c39e86fd03a64fb44c58363147e034c5bb82d5001201540cf81a3014a059c07e80ff02721b0c231847b0e2a2aa48b582d1040108265468939018629cc4f08429080a1aac0e9898b01ce12bc1938222825b081417540c3a78e22c44c581a103b21ae49e382510e4e22dc29f815d01e6030c2418a27151a120c008805f27da0e440969127076a05dc058412d89064fb41da8133050e047413b40f38ff617fa061c01100be057418484290aa603cc3de80c313c204b448540c38022017c9f682090c9a17942f486650cc6135428887cf08a6117c92b80c313521ad222fc3df0ace117a104c91b0bea0fd2079c0110c76135426085a10a9a25ac2f285e901e608222a6c91b0c622b24134905a88532abc9e38428897b1e7445f4429955e116c559930314ea1aa487d8645131a024c49d84af097a153202fc4290aa6017a322d0bf155d104631d84108c870df42fbc3b717411656006904689bb) (ReplayFast.packedGroup 6 0xf449f3862720fe004c3a783c5165a07e434984c9012601642b493ed275a116c4ec890513ce277c9e589b683f3024c2bd80110f39069e0a181a683df4a9c1a7835e83db0c644a341d1842218920e7c51b0a7e189c24c41bd81de25220dbd115073e08c45ad417580ca031408a804b0ce242e41e983c50c1a0e8c83f8849137e2bbc4ff8d4f1c6e3d9c2458f708097012c0e880430a460f44049801b10ee0f1c2c2858320fe0e8c42885410aa20efc0068a71204e2dd449b8175069209741868f9d03260a5c127406f80de0696049911680973b7465683a31e46012c1ca801b1e5a45ec70a418d84ae030a08acaa300c9035e006860281ab057420d40d38a3e1312062c00700c902b60498fa0809b21cc7eb4027808612da003c51f20fe02b414082b1055610ac0038e6b0016331c7b98ecf1c6e228415f87070e2601344468f62800f41fc0628897000e327463f8c91198a31d462982bf0076013490791d2800f034c7cf80271c0a37546fb8acb000d009e28c81f70e1e1b5c0138b7d1cd1009e28c81f70e1a1d1438786d7004e2df48dc8ec6804f1464013917881a7185472c8c9d004e2bd470240c58a3e3c146658e6d011a38f47cf82bf018a183c1d68f6511122df2062d1b90e8e1b5c56b8395240102b683f80ad0a860034296804302ee4f9c25183ad16ea0e5482f85cf060e39640058efd1e023ac41618ef2815b0034296907f008605dc2518115075a19945ba905f00ae173c0d28e5900163bf464e8f051d620d8477940a589560fd2035c5050bad01960358e9503da0294032830503f22054124863d04d101960358e951dce388c7a480c5046208bc69e8f19015a0634947825301aa035c06981b700ca12b20c6c0ad1d7e01ac74a8e231e9203141188d3d179e02941178f19161215ec773860f00363d2c6d6818d0d0502b60358e95003602947a480c51c4608c469e822f1e324fb47738f4b053a183c28c82f1015a46dc1558f43083236b2062cf491c463b9c00d8f4b053a146406284f1210619e2062c01b1e96388c773829d014a183c28640a5818a006c7a581bd09fe14cc0528ee6837b060c0f784f7039e08f465c8e630092388c00d8f4b0a323b9c0de829d11423d14383870d0c2a1c4c3e5820109de177a0e7c0c51e9201ac74a8e23108649e479f8d3d0ab209020deccb91c46006c7a58ee711421c1c7d8871308c601ac74a81ef09ee41ec27c80c51e92398c024854b014a0dbc1eb8221047a094c128820103fe14a415e82bf1d7e193c0e281bd1a7a073c611929720aa05c413d41bd8462116c5a381bd03b627b2110c06b1d2a210c10d92791e7e00749128d3c814b398c65c8e2311421c2c3e187070e263d240358e951e6a029491d823d10864c2493c8f3f15de156480a41ef9c4632e400d8f4b098a0e54731804922f63b9a062ce2300363d2c28c806b1d2a159428d8ee7053a0c1473181f9102a08f41708cb911420124383870d0e261cc43e5923b0402099479a852709de3afc2d885e3262e0e940ba406b9c460abc7a48ee700d63c6400d8f4b0a320a740f480c506360e547319179197103161578f4900d63c6406281e98a6214bc44240c5855e3d247738e2300363d2c65c88a10e1a1d1438786d7006e183c14e85190a3616dc10281e91e8a246c2a98b7d05be0b7479a8e63068e0afc0248ebf15fe07bc0628853094a13645f1934883d30abc7a48ee71c46006c7a588a10e1a1f2c01b860f053a146428d862f0c4e176c3628e910b7e3d0c98b8ebe80d7388c00d8f4b1dce0a541108309040a01ac0f48a31056a14342de844283d3006c18482af1e92074418284bc80d70abc7a4806b060a3d1a035ce230442006c7a58519055e3d2477385b7175a1c3c37087070e362f2422d806b1e7e0f3c69e859124e501ae81481e905ca163403542af8036388c2ad82251e96388c773829d0cf21c2c3e190148537185416e406b8c22184c035429784222cc406c8170841b27347e1857d13d908264a684e683f3450c57941e58742208203bc07710d9072e00884b509b60e620d5c2bb056e0c7c8db41a583b60c1a0c9c0930022004c00e801f16ea04f20c6cf451e9610e46d6417d8fe2030a092c56f0c5503ee55c80df017b0e948a940b79bf20a2472040b38a8a086a04cc55d24f22bba03ec63b034900c66648c75046208946438c52804f0e6c1ce8ef28037027409c8027003600c4083800d0166024c88b887300e20f642f591a68063009c28e8183001a006c0499055002202742a284c5075e4c7417f86c1013214c42998b750a123e2c891854321d200445c4918903c202f200dc0270126004404e851d027202cc018801b0a8a4c74083850907c5006e04e81390c4618a401380b301260044083853f07ba224c00d40278126004404e851d01b200342a980b70746010c8138b75242601f482a81070a82417c01380fa81ff00dc7ef835881f703fc07d4027813a2dd404980110a3a29c40888ffb0a0e009c09e40fba1d2266407d40ffa2a6210c1fb40fb8ad2496c1ef8657109e142203ec0ff0a3a154c06c9213013a2dd4813800d012600440c1810700fa129426c824f10a2179c47784ea80fb041c0c180ff0a3a154c06c80b7242602745ba902700860e8c04980110cca0f4c1e282e9170a01f41fb874309b241dc31080ef01f503fe06c80b7013a)))) (q (q (q (ReplayFast.packedGroup 6 0x24c4a1422d81262442113c0931239088604989388423024c47b41e7812623ea0f2c09312510776049894083b7024c49f41a78126249a008c09300210156112805505c5058670182a71de1035619c81a6811f060c0ed403b98de32a46568161003632d40ee8c4d046232b428b857300760354166875f054e1c3c8e3808f0861035606a8c9483bb006c1894161806632ca047c33f189a0584047843b03cd03566378cad01aa15cc00d867081ab010c0f283d3078a077462680d51955079e00d8cb483cb0f4c1e28c4d047e32aa0eec281050a3e7464641278b1e19040934107820e42fc53441dba1722a520e0d1370652052c33841b9845e08b46a141b198da329411f8c9702e70f1464d40e1904600643f44067a7763c0a015c02b02e63872015c06700562a8c166402b81fa00ac3dd8e1880cf0e8c0338e1b07a638546378ce7078a38441c68e1280cf06c425785730bb219c2015c02b0976339a019c5b701c900ae0dc809d00560f14338402b813a387c70e851520fe0b3428f83a718de00cc03f8e1301c20d7403385591c2e00ac26283ad0a4e373c6e981e70e0500ae04e8e1f0c1e00ac70040e19c3a384c2ac8ce701c2486c1f281e507623852070c1db19ce384c03380fd00661dcc0e080e11bde027415d841483b701246e741c19c260d7436381e71b9d06e670781738b6e05ca0d8c01b1c3d05ce0728e1482db25ec47d89930293073486140e5812603920a3c03f02e5034e24383b28137076417b404b85e2063a01ccc0b07b9003e676800f1a9e00e466d801b1aaa10e469e804b0c1e0eb462983970a05012e01c8cdb0036355467688190e1e1bcc54d800f1a9e10e48dd80e11a361e7c1458d4d084610f42374039803635540628d2f1a4a0a640078d4f0c2a34f408a804b1aa614546768aef175a143438584f10f861e12007c09d19da355469e800f1a9a41fc66d836715363efa007cd3d1aaa41fc1d393e719b62a6c0098819233a1c1c3868d470ec21f2c01c8423123e10f467e8379001e10ec2608d5080730e9c9f38013233a351c83f8cdb0a32346c04d85bf1aa61fbc6a883c51a9615640b68cfc801f0e5408a8cdb1aaa34f49f38017103200e438786f3054e146438687cb11ba35340078423207e346c28091910c1e034a007c395022a336c6aa8d3d27ce005c40c80390e1e1bcc153851911ba3534453844b028e003c68d80e12329003e1ca811519b620643838d3d00721c3c37982a70a3223746a687b31f62247c243800f1a960f142598d50801f121c6a983b3001e46520a3c09b07a20f1c48f85d50b5e2dbc13e88850575042628f83a706da3ea42bd801503b9028e01880a281e704fc018c545036200c4090909110ea1f4434c9156806306c4129860b03060af400a801d11ae03cc8cd81b913b204840a790910b2a0c6c0698699091216440188149032903ce0d880a3028e048484881db0d3203cc00a804f0db503ce848869902421f440ee81ae8147115c85f831d169606c430581db217e03cc0e0905f0846424434c8093030608441108257049e028c0da810905b6089c5444109924a29ac4bb886f14c629940838403019e1b9c08486f72262299a12bc1b120be192c123874c844f0b6c4988a99089e15da110c0c117c6192c3a64211a17e024c0c19153052507762a2821c83830e4429b90908373024c2a39188836342e4346415581260e62083c1c9039a25da06cc0d9193103960088523217205541bd83d1078e160c0ee86ad01ca10b4008852303ba14fc08386ad0aa2070c1fc8fa90136005c12e860106760cb413b4155878e42e4008852307aa0f442c1836b074e0e8c2a988510abe062c0aa8188831703348aa801114e2119a0c4d15526d2285c00582e705b209bc0dc87ff06060d940c4835082ab041c0088251175e0552087c9b10135042e48b88cd08b5030e1ea81c107aa199c0c5409b813609840d8409b80361614087809300220adc05590b915721c242c183d107aa042c113894b0c1e0cd42dd80c313561a949db87510d8a026a085c3d106760f5408541b180360adc08780ab217216140498ab90022160c1e883d5094a06c4124813703d2058e0b189628363024c00d810f0b0a0adc85c80ab15720f441ea822720a223ba087c3a7027103661f38c9a815703644d880d920fe0a0405583f50a5a010c2db8523072a024c2bf83a30aa600441e3853922aa0f5406685dd0b0602340878459050a119c72040d980360a1a035c093003601ac1e38df080d716dc6fb821100d60ad414680df15720f041828877074a2dd438c406b9bee37d43338dfb0cba0844008851b01b22d4c6f883d519c6080c035907f105e31ac1ca81b1074637ca035cded1ac24efc035816112c5084606c86b10726199c85a40d99bee37d4008851b0a0214c42978533059e22146f988650ae20ad41f38585130e037c85d8a1a8013024c004406b850e0a0c3318dee80b3154c9f38043040204e400b8059148a024c04e82b7050e2ae4035862f013a11ec522809311be0882035c20101264f9c02180590272027423d90510e9e0044253852f0d26189c04e851f078e0d6c400806a80b3154c551874f1f7204cc08f80f101b204e423d84230906080452280930d5a084483a83c702d20fdc02c822183ae0022108d3eb1f7241d2100c55304b60f4c231847b0902) (ReplayFast.packedGroup 6 0x22fc47c8091003616dc430902716220f1c3978877049e2f2c40a407d94aa0a2a003c663018e16dc0038001004e0e941db83c0800f031c2c1837b0aa616dc193832d06620b4400383a3058a0e9418e80650b6e130406682c308ce0622003c5b7065a21842c1807d064e0874063837b0a82198c31d84c101ee0adc181810b110e0d8408783a90066001a087c3a7092e21b2085c63b09524c6c5ef40f789820522063c4c10b6e006c28d80c7129607a4170911d01ee189c317835b0c4a042c4308be3004e13cc08781498556175482884a8821f05d415b410b898216dc063894b01ee160c00d8251065a073c29a85f681ef16dc06381e906da252a063c51b00361304063853f1485031e00d85b70b62271c4309153004e13cc15d8aa31dce00c424284fa818707040f1409788464a9a013c027000216dc04b80df08fe0a5a04bd0b90002027404b8001051a0a1c20780970b6e009c279830500660f6c1438001026202ac9b18287004e00cc00085b7019a05ac27081bd01ee092c43640ab8b6e195432e80c2812f16dc01384f30002025c055865501871ab404840ab812e0c1400d8148812f0c142c385830cba198c2db802709e600cc0f4837b0aa64c5c25f932b04a20b9c2e980cc804f02ac0638663012e2d9c013813a812f019404b8395018e161c328865d000214ec2b985b7012e0e5405580c7004e030c1ea800f02160c2417b8251021d025e2c380c70ca219740558583012e0bc432384df0631025e0638667012e06fc1ea8064837f02ac06381bf0cce003c1f490b903ae3b9c9db802706221a3a0ebc55303ae02ac063865d0b6e07845678251071907862c1858707020c1a0ebc0ab018e160c2c386670cc600041aa81310702168c3cb89ab03ae0e3c9db41bf818e198c0b1c17516cd05261528877070619b2063c01b01560c142c38a01029218dc31e85c3018e09f20a4c01b137e00042db88bf0cda1ac4048806515ae0f540618162821f043c14c8211055e0ffc116410f8b521f5c376814912be28544d281c9079502ae055810f00c902ae03283a7000315fc2db806b00020f541e7806501be0fe409f89c70002013409c4001815615fc0f0801b0aa601ac1ca80010272003482f82ad052a26ac4b18a0b060e021c0df82511ab6315467f89f103f645ea156c0010afe078400d855320be04e400680ab00d628c430a808d811a0a544d589631416021c15f8d00815715fc0f0801b00d60e5409c800d052a26ac4b18087001e312c6728cf90066142c8bc406b8002006c0558bf909ea2ffc03541e18b6e0c5c2d385b10a364c74000857f021e006c03284f306b20ab40f080b681eb25d427d40b780161a1405b40c7802e009451d40018afe03d4186827b0a0200041b6831a800303d4186827b04ee4dbc28384f91fca0d0c2db81390aa6409c006830513320cec4308413096e0bc41b58371059210a4776800b26620dcc5998001018d104e07a830d26de09ec2db83050ff609dc19d886109f214045f1856109460dac5b44411860a0cea203cbe3027d0c36076813881eb3fac07a414f8d6612fa07ac0f50b6e218409c9027212204842ca814f0a96014c302830d11161582186c33304ea18f42c38583061a19740cd828281eb006c07a83178a7e0db207ac0f50b6e0ebc968813881eb03d42b2851b070103d62db83af04c6271c13185b710c2161c18280f503fa280458e42638b6e252a11cc5b7035a03048208860840b16dc2f2864904c60552000c28d22b61d5439182eb062e15cc10282470c9608e443689bf007626741ce93950b160002015c02b1c1d05e60bc831c83a721b4098812f001a0f741f180750936074a0e0c1cd03cd024e04981c082db024c0b641478126051a0c4c09303110a5e04992ea8217024c085418b8126062a07dc09301f5072e04981ca8023004414b417d812605f2200c09308250fae0088bf28603024c1804111802204421e0c09307810d6e008835a87d3024c45443e780221f52147c093051d0f9604988b2827b004409e40bb812602ea1e8c0930d0d0b9e04982e68787024c4ae43bf802214e20f1c09303c50ef60499306838700440e143b9802212821dac09309110ece04984d8833300440cc414b8126052a1d8c01108010eb604988fc86c7024c1b142638022098a1cfc09313ad0e6e04987bc87330044253439780222e321c9c09308d90e36049891280c30044030437f80220dfa1bdc01110a10de6008882e86ef00445984375802220d21b6c0110b4104de008813686cf00445c543658126285a1b0c09316490d7e008842686bb00444da435981262ae21a6c011119d0d26049869c8687004422e43398126135a19ac0110a250ca60498c228643024c819431d8126495a06fc09301bd0c6600883428627024c3ff40cd81260332187c0110c0d0c3600888e28607024c94142ff8022214a17bc01110990bae049836485cb024c4b842e380220cd2170c0110c7d0b7e0498b6282af00440ab42dd802214f216dc0110bf90b460498546859f024c95142cd812624d2161c09322a90af60088b528143024c05042b38126207a158c09310350abe049890c8533024c487429581262452017c011005d0a4e04989068517024c491428581262482141c0110a2109a6049890884cb024c4a2425d812623fa12dc093125d095e049893c84a7)) (q (ReplayFast.packedGroup 6 0x984003804500361ab40b681890ca6002423d832b072a1fec0b481c7053a2caa004c0010902001c09b818302aa00240a6816d00361ab4773840508e2090a0c4c26100361ab4261416d8902001c00d8201073105ae00d83988003006c00086ad159219a4100867504c204e43fd85b882ab0554202834082ab04dc0a68a73020611ec53c826101860a042318007008a0c2400d86ad098627349f684af010e28dc0b786f90df61e4c37590a12146434c1b78a6f22a627da0a6c261018604dc2318007008a0c2400d86ad12f611ec9f6898b131e25a416a834b0eae1e4c0118471132104de2418261011a04dc0a689630d5a0524003801b04c2130c25780e7029f060c51740e7852a286435580e6829b04dc046848304c2011412c832306b209444f88963052a28442668a2e8293060c1ac41379356023624180070036023409b8399040206641c98064826f01142c482610d1e0cb4184854f08b60e4c80d89cc811b0114193832d0906001c00d8399030607e404684df10c2167c27993ac811b011419683d310c2167c04641238306002208fc6ad05ba19a2022c01b008a087a08ed041203206a487f411b84b20632088c4791ff5041e0e68106821742ec00340f7802e044206ac0d5071503c606a870081270354049406b850201aa072ca07000d035685f8006818f4fd430c40bb83060eca057c473000d02ae18a81ea81232ff41a94005885e0012030c00d00c101b628b8fc904aa4212022d3c7000d00be2bf800680432614043825a803f072407540078b6e011400380210c7a160c2c3801f0c160cd4430802f0ca227ea022c01f0b06001c2c383350b6e0084430802f008a197403680ab206241b498b82b480db161c0368ad7008a1ab42db802110c216c48a9808d89e60192036c0450cba007c2c180070b0e0cd42db802110c200bc15d40458b6e008443085830b0e001c1878305003e0cd4017866d008a066c18d847b06f10116010801f0662030c19383090b6e21842cf858703fa160c0038335005e182c1828553008a0aac287806d00ca0b0c066836506260b949b483510eb61d4c37e874902920f940ed84b11dd901b62db80e502e901160038479027100be32a864903360f9a010c727003f001c2c1802700420e1c2db802f10c2167c00f8136805f00bc33189c6805f001c0138583003e161c0108387057a0e2435983750002112418283ed24560fcc89f828308a20cd4208866d0bae0d5407881c502b6005403693dc8043001c2c38305004e16dc8a9815510c21acc010855104721152010c007004e160c2c38335000222142cd847b000e0c6c00fc5830b0e0cd41828027000216dc23b837d170e006c43084010c861044048913f015e22141aa802f134e0e5c416844c800f16dc0638021021603dc063801f0b6e001c05e8860800f007c2c3858304a20d7c063801f0042198c07b80bb060a011489f860307b60eec19d8131000e02341f8805702b621b2046c5830042161c328865d0632053c272801f0042198c18280c701ee02ec19d8815008a44fc30183950612001c06a85d30e76239c0b589ab17a601248bd808c81ab16dc1cd823704422784043898a808b031c010866301ee007c05d8587060a001c3a780d502360d5419d8847026614144d3811d023e0d9c1a68719079e011208dc0c70042007c2c380f70e9e0dfc06a85d1060a198c05d865d0b6e21842cf8887097e1a6c091410b865a0c9c16840bb8b6e0e8405d402f8b6e0fc41f983c0803f0c1401086630b6e031c00f80c110c20cec0dd81ad021603dc328800702661214923835b27da449c34f401f800e0c1401086630b6e031c08d859f10c20cec0178015227e005c0ad801f01ee2cb41e383cf029900be063811b0b36007c1c880210b6e167c14786630b0e4b1401789bd091a0d9a00fc5b7018e046c2cf83050042198c430833b0b0e1a640858007003e460c13b842106cd046e07b80210ca219742c3853a82170084328865d018e161c2c185b7065a0c9c430859f22a60b042b5837481ef0084063800101ab0cb419385b705a1008606383050b6e08e407b80d50002072c43b810b0272008438c83bb06ed042e06382390b6e03dc06a800103960c1443b85b107f503de11c8587060a081452188770f8d035624285b700360242063c01b018e0c14013822301aa001c2db8139248e05d40728371019903562db80910909030e17580c2818f009c198832d061216dc07b80c701aa116a063c309004e0cb419880f70cc6031c2a985b7064e0c14003810b14fe043c1a8875b0ea61bf43a4811b0626094c0a4c5b701ca0c24013857314aa021c0a1816701fa0adc12f84dd05da0d2208dc5b7021e15cc0b6825316ee02a4552410f8d522b02085c309004e0cb419880d501ef16dc1758313021503562c18587004e16dc196886103d20a0c1378331064e0c24182857301aa03941b28815272a16240d740d58ae616a486187d712f629bc5278a79146e0794054811b01a9031e01385b7065a161c2c181e9050609bc328865d06620c242b984f306f204dc23185890216031c04793a314d1031e2b980c701ed042e2db857305d605b207bc5b7148e2a941298677156d031e9d181e514de29e49e58a36800f130406380070c7603dc000802701560edc843866d2456054c8f840f78c7616dc00d8a0110ee) (ReplayFast.packedGroup 6 0x18c433a81c30bf602e482282df036e048a070c08d0271033609f8a970a92006c08280270002033408c828721b62f8c0bc80e1178d04660008ad70232047411882370652469a08ece2d00022fe400082891be1046609f802721b603b45f18179234e4eb2066c0010036009c0028ad71c56009c0008005019a3c4c27a90db01da3f5c09340cd8002009c14e82911d6e436c0768fd714d900160668e0b000a3c4a082ca97004e05aa02fc05f1a5903ee15b82870001039e1f8874c81c7003443987271f05037e4dd9179104d037634d811a81ab07bc08d40c9854a0aec00040c18b824482000d0b9000102fe1db908708e2130491581530c8647c202ec01b08e1000613089ab00ba030414a81cd029e1aac064830906a21d6c37e8001017e001c4b181e901ce2ddc257819f02ce03f409c8137015e0c1a064c00100ba26ac0a780bf000e0114183905f21222124871814b095e039c4b1405d81aa0a5489f8963039226ac0f48347029e02fc86990ad0dca284433e80359ffe18f408e4001829e02fc14a800113e21634053803501821aac0e691332732283c11589aa806b037c09c81370006037c0ec8133022e00040a789f10b1a0a544238a0b0e9e41443c68a2b0bf20b2c02480a70272118c1798035017e28c408c805d0daa03ec3789185020a4b0407180dd0e7e03240cb4119a59a187a000c251052a053c06088ad0eb61bb43ab879301be04e423182f3000602fc4d580011462196c50e84791456289c2f991630866047c2228441023207aa06fc14f017e0a540a480c1115a1d643e980df0b5a27c206fc295029e052406088ad0eae1e4c0008a31001a037c0ab8a2122a62e1c004836f06e62efa0abc295029e1a9c4b180bf01522ddc4d54149801a258c07dc251029e02fc14a89f1135613344518a1081bf000451880df01f6002c0a7800d017e26ac06b81e91a4903ee2318ffb08d1037e14a800d12c6072407e814f017e030435588ad0eb61bf44d581ed03d241f45bb40018aa6037c00080c081bf287420e8a2b026e002c232812280030a5450e83470001035612889f0817f03540a480bf0aa628c206ac0bf278e28c205fd0b9052a42e40a480df01aa0edc05f80fb06d6055c58840fb800e037c1db84c107b1035685c80d501f60304088814881f742e406f814901aa2e1c078c347027d035685c8a2d01be100c202860f145603541a38373144e03c409f83f90756123c030896281e3102c2f987a50f4e1e4c396844500464e3c0d1836f22a6204c12289f081ab030485c8a2b145a001c353860f06e6289c20580f10bb21acc06a88d912c6284425886910b1216342d2841f13e203ec7bd40f1a172183c060800703f2035619780f10996035431b806121ca0f620fcd0b9144e183c1b98a2b0be628b43538963096207e456687e283f342e4060867d138d072e4d18064837f27ec33540afa0be424400c905a813f06fc32c88c080c3132c101809f00c101c62658093207101860388060804f042c017800703f2408401380450d62027428d93550b4e14ac05781cb0c7a27ea013c1fb000e07e4810802722a604fa0fdc007278e16c20fcc0072176001c9e3826283d700d408286ef1fa507a65908294814b15c40528b6683c708f409f4183880a0992019c183006501f60c1807c821f060c08740098306002202cc18300b1062e0c1818a81f7060c07d417d830605f20f0c183085100a60c1802883bb060c14741db8306116a0ebc1830785073e0c185b48397060c1cf41c783060e4a0e0c183071902be0c180ae837f060c9c041bd83060eba0d8c18306c9037e0c180de8353060c189419b83060b920ccc18305a106460c1932a831b060c9ae418983060b320bcc18309e505ce0c182c282db060c552416983062ada0b2c183132505560c18a46829b060c129412b830629f2092c183157d03be0c188ec81d3060c47440e583062b0206cc18303b9034e2c080ef077d03361a785ed1c890286098804306710246095817880c30184050406d8036039202fc1b919d100f662c8ccf046231ea014c029058500ee0d980c28067116c1e889d308060972014c4670199001615382f2800732746368c970066053402f8ca7000a000c6518ca50052312c01d907f001610d4036809105e240e402f8029189600ec64b8033158a329c65285150a3e326c06c8ad68077325c019814d194e328c65282f3087e10ec0364029992e00cc02f8ca5000a000c03c83c905e610fc64d803d01d212ec2b14005829a328c64b8033194a320463680290a2e0014625803b05e60f2464d805f085614b41778c9e8077017c636803d01fa325c0198ca50a2e320421f8054800b31b464b8033194a32042ad82408007017c6538c97006632940928c9b0ab20534651803b18da0a8411782a30f0a0bcc00280e90f82327c0018fb10a5a034c13641258076325c09282f3079205346518c4b02ca325c83f805f0016329c21a84b90f6a1c442ce8c6c824b00ec0a680fd192e00cc65283c9024a312a0a6c05f192e0f4c0a68c970086055414084b7012105566258c97006606c206ccfa5074603620a6c14d07a6325a0a6cc4b192e00cc6528c6d087e08fc0b9412583221a5a08fc0870dfa065c219842f0ff10396072811e818342e450c400981820fe42e882d1024a152c141827506b900060008481026e))) (q (q (ReplayFast.packedGroup 6 0x12bc063861b00a228f2033c0090186012409f801d08c6009c077814d068203a42418479039e043c07281690eae1d6c2f987930fce1bf4023816d0152423c02584af018e186c0aa8051a12202bc871404b881a04fc00e839510fe05bc0ce8141020204d4223404983c2011c1108a730aee2a72023c13f017a0072004c13f003a11fc1b1813f003a0024043847f09060c8423c846304ae030c04380890106008e2f9813f003a0e540a681e505660ac480f87570ea61e4c3a4840d0046000c020c3e521221a64180905f04be04843e881af025a0a2a011c7a3012a011c2234009827e00741ca846300820204042804901860d8c41b897b02ca20ec80f848308f21d5c3ad8321131e1e4c376877d0be6103400481a91312034409a929a801341bc0048991004625a2024c13f08fe0072020c47f03cd009619082d907ca021c4b4401d80820124002802700360074010c12714da1854350401d8082007402580050c1e151455182510092008401392e309f623d408c810504620e3c2358d40803b012c002860f0a8a006c0de8049004203ec178821d002a0074012827f0c16105a020c04b000a183c2a2801b008201e494b82f101f5010600d804b00920014307802117c60144020842b031a0ed4000818103aa0522028cbe300920084028824f036a06b450684fa80a32f8c02580490042092c27d923501220b02025c049000a009c00d804b0fee0b1c30a88e48097001401080490096091c00d80c9023a183c0de8147011a2e04968842b09f5012e00d802715ba2b942e6839d01690126024804b00a2006c06b82ba80a3012c02480050c1e103c00d854517ae0944025804900a2006c20780fb000a183c18e84bb00422f8c3df8067035e1a648488071217a108c0e5838e80e305e40324067804e2b62028c04902fe012c192840f000a183c0de801b0d2a1d3c066404b8092035c00d80050c1e15140de8001004203ec064806717c642e40a44049804e006c024800100a229b4093804b053e11f2028c0490002006c002860f0a8a06f4123805100ce0a1c83f807680cf092417883450439014600085ab051a019c06440498036012415d907f004e0ba4123811d00a209ac0e9405180360142033c2f910d9014608e82bb0c9e21b2024c0050c1e0124094818d035d012e83f8128809300143078545048e268443680050c1e151400d80fb02e248c410e801527ce1272010c251004100d61968000804300d4002860f014601fc85c802700920f7c010809300e206640bc8066804342e40104049a172132c0104035806a42e404780050c1e028c02484af099613040618fc30eb61bf40618a9304e6404c4c24049a172012401a80050c1e028c12d90b9000a023c3538107115a1a045434049806a2f8c1fc906f011e42e403880050d4e2a4c1398985028a2be42588a8c806b42e45344005800a4f1c01a403f83a2084c16d4005809604fc01f8035000a009c024800104c2006c0b58333040214fc2a48051031204ea028cbe30b3e084c17f40498502012c01a813f047a00fc013801b00a2092406a80fb02ee01cc802804881ab4fb415582fb0af604e2028c04b000a101c028818927d20192024c56d004e304c06a804903ee1c343a291b919f608c4733404998e2374402482bf0d1207fa06ac0271d8634641188df080ef2fe433d8c0080e70c0c207891b0b650146025813f000a009c5f181892759012e03980510096038c09440738036012c01f80350d720354313862500e601da06ac0350d7219d448d8051000a094442180f480a300fc1aa80590069012e01f8355006a016400d803527da00fc07d803500960c7c1aa86b9004e06ac0be805103760f5c4e4859309be094406d819107ee0f3406e4051807e0d54099404b806a00fc1aa86b900020a1c0258005278e05245f180510baa03520a4c18916cd014601f8355006a0004143805111462582028c2e303761c147f2827b04f205f41de8597077100fe0a78149006a001400d81a10192047448d813f007e03b41da88690db6014455184fa829f053c0a4c035000a009c1748aef067e0e740a487f681c3009c070414f8036035c064414980360684317813f023a092425f83b081c306e402f82331c550236123805100dd00d60028027006a04fc85c808d01c20524123801b019216645774149804e1572070c0052172023401a813f004e04543a7801b037a03841278699252a2d9c9d690910002061c1948b4081c3001401a90b9011a045400d80fb037a151409f824905e24a5c10e834506620382094c02701b5048e1938000823f009c064860302620ba4123804f038a08740ac93b3023b0ad4146800080a305ec35d8051095904660138c12820b182c160919b003a48b409440e1801e42e419040cd939203ea015c027005634b41188f1e806b094401a408d8306039201ad0b904ca001485c913f140603940c18321132a072426690d314c21b941918034800b42e4130800480d303ec3a789a6800b2a5c013801b0a92023412886b90342077400289e511b2000403480cd01c60ca414393ed04ed01a6000802711b20774034818f02f20fd2066c001004e29b4320829f08fa2b5c9da400583ba009c4f288d900020014071884527da085c05cd12700b7016c536408d952e011409f8a970a92006c0828027019a038456b86ad011a) (ReplayFast.packedGroup 6 0x4fc00d808700722f8c1fc9231207208dc0914039800e006c03180190012021c0088d430aa6017c32f8021000e00e2010c007004205cc84c406380be0c24039813f047a006c00c8009072a021c00381c902ba0ca418e807b0d321a2c3498249252a167c23882fd095e2da4802855307520dbc09c80fd0606469c0b78063050240c437a86fb0dee037c20487790f421c943aa82350476156c03e85750f821c6c107849102562c4c092407da536407c537407b82ba01cc09f8019001201ec09c405f803603240ae8007010e006c03981df027e017c03dc5b30349017e008805e80e70064028c25100b9012e12880428033021c020804b00a2271c020832d0032000400780e30fd10146043804b0082001c00e800f0d660144196800101c62d9a028c66b0c720262025c041138e0574003804102f201cc00e86ff00360cb4000804b00f60ca4076805080f71acc27e82770d324242039c01b11b101a60e3820c80cf03ac39389cd03b6011403382b9115a1d6c37687570e7a26dc09f81cd13da001c12f92c1223e068c08b89e70b2a1a3c9c9827100d248540fe406991a606bc43a82f900d221b41bb800b070a2cf2034c2f30272057c23c81c7019d019e393800702420b4c82f85791092052c9c940619206272c50989dc80bb441c00381d90222154c4e38727114600a404d805d1666018400d806880c300040069127003602da02ec0010052002409c80e3003602e2021d0b901e227dc4e380f113ee0c8c02190b9133d010e39381d90086016e09080530265010e85c805b008609a4501913f12b2021c0e48727000227cc15489fc8087183c021405ba17227d2021c553000900a64238025801a3faa008c05b074e04e400d817500b60e8c1d38193003604e40218b750aa642e40308011027a0ddc42080f7000200a405b401180b60e9c2a990b900c205cc0cd83a30326006c09c805d005e2114215802100f60f7c257806700161fdc155905f0022094418f809a802306a40b9819b027e06c4008807d004a2c4a033c05b074e00bc00d90b900c2066c2a981730746017409c88450856008428f818b00520854088813e80c3016c1d3813900860e8c126840702a20faa02ec05b074e06ca02dcaa302720274551851f019203ec02d8aa1217201740308001035e182409f4061a172027455180c900b6147c55080fb097601745b38051038d0176178810880b74f1c04e860f000a071c0b18136806701040194017a6920fbc1ee400d802e018400687fb108a017406b800100b6019c039847b233501ce0ed81bd0526006c8cd84050c160292033c0d700ba003442287fb00c2016c000860f037a006c8cd90bd0c16071c052405b8002009c00e80050c1e006c8cd860b0a8a06f410d92d100b501860308043001a211402e80d70002005c0398067003602c2039c027003a001406d860f0165019e02e8067037a0214968406780c2010c02e800109024fb40e38f8b0275005e0308043002e0034422805d02620004040808300ce275400080731366021685c8c0681070014020860f037a1dea040c081003a0014020860f003602cc0254081a0be010c4ea89b300ce01ce4ed801b0bba0b5c778406789022762030d07f096e000400d807680bb0e9c02e847f00ca002405e819a80bb11fc00380d700ba0e9c1f1405d80ba0034332806100860da41d080a1078a034a030c05d0cca04fc1ab800d108a11fc003800901ae04c400083dd114611c40308077001a03b44cd912702b6039a030c001033607041fa405d827e04c4820404980920e5408a4049872a271c0208047a172071a020c01d027d008e2358220801301040048049027e009c00d80231092032408e9091025e170c283811e804701241d3813f0012453423f8309004606a4032400988fe012409f801b074a454c020805d06120c9c0048023000206a40238603001d017601380c90c0604bc1748213023d0146013812708fa0a7c536404b804e03ec071805a809311fc2a9804b00a2050c18a8251227e1c9c000805d14060b3c0248321156202ac081833680bb09443598727138e006c451809b0002012c0288315004e11c403085dd0206099c071805c80c307844fe822110b22aaa02ec027024d0146451804b08f20a2c53080870e4e295c00085dd0206006c52b86b314b6009c238826714ba491c071840b1aad012e89f804b114625ca025d13f02ca079c128895922421ca43a582070d66009c025813700ba25b44c8404ba27e059423c898f04a225640f391210e5a163419e86b3004e265435385f30e4e271c26786351322130423880bf015e027a024c1c909060992023c01b16cd0106013806109960f6425d83de8047030c004813f003a118c0248067008e079424184790d560d4413282570eae1d6c3a985f30f261bf43a48023018e0104906402383ca0d443ad86fd04ca2be40b781410202008a023c0670012030c024813f003a118c025848308f22a0453c85f300a201cc02381b1019e22ac374819d028a050c3c9844514f6293c20484c122e901ce061813f129e41bc0d88a6f019e1bb43eb80f880a302a40238a6e8097019c00480c3009204fc00e84630aee1aac1a887570eb61e4c37e8047090611e45538a9f0be6012c0cf81a310fe1e1c0b3404b8be6231446480c306a21d6c37e87570fce1e4c013908f0096)) (q (ReplayFast.packedGroup 6 0x78c0048011036604e45ba800f0a96154c017801302422d8402980370175004e4dc80550032259c02b400f8082076c0078009007600440f1804f00d6004a007c00916ea06cc00d81e30006152448d8039008a1ab401f8ae68013000c006809d0022010a001d0b9000e004400481e3003604e40158031001e00542a58541005e008408e884921220e3c001931700ba46da010c007001204e4008802b0366048c0238009027203f400780070022006c0178309024600cc82f838f057200f400c80030812009c0f1840700be0084345929500fe11c4257816f0dea1bdc3d08755051612440d3915b01b100f60088009000e04e4091802b036600f4023c0ad20720f7201ec009036604e420381a90189005600780090076078c00880410a8a076c009803d00d1003e00485530022013c00a4009a172078c0088009001e0e94023819b00c9003e0f180110012118c03683ad026e1514031800f007b0ae401e804880db00442ca83d700920052031c00913b100f63058bc12336018c01e900c80870cac017401d803a010a02dc28100b50036140800c80530a04014406b8146010a01fc03f008500060df800080a70a04029406981e60002033c23d0135018e16080428007000c5ad40618502269a02fc043035e000202ecbab0085015e140896480ab0a04433404f80064b8a024c0031655011e8a98042807b09ac0004039849e010a01bc213008500ce155800080630434000402f8006380a015c1130001009e0018e2a804b000c6ed40178006025c07d401580822762009c04100bd003e020806903b5000e00a800f0006004c0088025002e32f400d8553023a03ec661806500f2185407190b9080e05ca012c011002a004c00d811d01f601e407184070066019200bc01b002a004c08e840f01f500560138011189e003c00180150502004c00d900503ee1c1c38687130e8a005c63e8c8f198600941d2802f1979005e85c801107ba0f8c0158533002e004c00d80fb023a003c0018015006201940e3880f007a18540024031830a00441eb813100ea015c0e2849b1f0900ae0088c4f002a0a0400d900503ee1c1c3898025801e000c0098c7d191e0c2c65b400f804e003c0128037002a0a04009802b0022006c08e9005081e00c2015c00f006e00541408013002200ac00d9005006307dc38687451dde3b0c7338f571ebe0afc14d402b802200ac009800f013a401401b8015050207dc383870f1a861b8408e83a507ae00c4004801d01b6077418f84e680633bbc03280cb1d86399c0458474805700440078037002a0a04009809d200a07dc38387131dde3b0c79d830b1ccd003e00a8281001e00ac0088037274a1c343a280250026006c08e8039047a011c1188225006201e40244047802600dc00a8281274a1c1c08e870d0e8a1c6c031803100f20c0c10580488073004c08e8015050200dc9d2870d0e8a04fc071831f006208c401c82190aae27e2007c02b00220094027801b072a011c009811d072a00dc00a8281274a1c3c370813f03ba038c1ab831f001e0ff417a404f802213ec015c025013a0044027802b04a2002402a83a52172276202ac23d002604742078037002a0a049d287070e26018c977402b802a0a04009809d023a103c01b93a50e0e1c4c09f81dd063e018c0158055074a082202accfb1a76348c1858d18809f00441ca804f008f00740328395008d013e009809d023a04fc1968014807300dc00a8281274a1c343a28039009100ae00a8281005501260098e9d1c9a3a5c739802f1cf900e601b80150502145c02a40318026351467d8d231a323504017c6152371003e00780650f522b8a007c00f073a3502015c51700aa3422012c013003603ea00ac0010022006c00980768013002402040138022009400d801300290096009801b005e009400e80090056009c0d98038805f004c00d82bb01da00941288113008a0124018802f04e22eac1bd402f8502006c009802504a200bc15d805d008a0124018810b200a07cc38687cb236e013c1c786732172019a018c2810062000c07f8e568093004c024405d804a0944009801b057621d40178281047a035c4368c4f0c9e07c4203870f0dae018402e810b074a11fc0eb81950f7101861ca805da17201c2027c0130b8646dc2dd8edb12020172017c0250026006c15d80ed04d621d484893ed0226048434c86db009e00bc424404f822604c4436804f12fa04f41d2854480bf2cf4034402b81c200aa02ec7ed1de10096009801b004a005600a8000809b41044249372804b1c9c09f4015969a2ee4790401380be01b40098251002a12ac02e81bc802b017c15580248027017c15584b7002a01bc0268c4f082a006c036800d000201ac009813f080e08f403081b7071e29b2030c00100d640144dc81f503b6240438380610e2648ec72b406f85560bc42f8821c802701bc305805f055612dc009800d080e2da2037c06d00be0aac00681bd24d60bc409f8b7521a24242036c05f05560034076801b12364fb4356880a80bf04e404e813900da0004032832d00be00cc23f80090335017e02f813e80db0d3c0b082f280c71484032405f833205c45f14039819201bc114401980be01cc00d80190012021c003815d00c600e403680111a8601ec03e832720720f8203ec00121b608da03dc407004100e6031805f00e6) (q (ReplayFast.packedGroup 3 0x14307801d001200440ec89c71146019c02d874f00c2089c1458007005a0002008c003000e0014004800105ae0764451805b044d0026004800f80a2000a004d0b90006001c89f8019114605940018019227e001400e898512e603045b84007a17203ac00180510006271c0038b3d0012001c0058003000227b416b8029136d00260018355000e012c000800d0006029c0ed858d067a071c4f692f7227e0c8c3e6868f1386007c26881170265001e00181a1000e071c00d800306ae4fb400086310bf60292003c00306aa016420e811b0002003400d8016800342e4003801b000600d4359804d11b20002001d0b90006) (ReplayFast.packedGroup 1 0x3c00180012016000c00380050c1e00740048011138e228c033800b050a081c012400b8012001c00280010022008c0054001a172000c0038001001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29746 : (runProg 6 (evenMask 217) (s29746,get4 s29746 0) p29746).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h34 h48 h76 h84 h86 h88 h102 h104 h106 h116 h126
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u88 (R u84 Z1003 84) 88) 116)
  have u82 := (R u116 (R u88 (R u84 Z1009 84) 88) 116)
  have u92 := (R u116 (R u88 (R u84 Z1014 84) 88) 116)
  have u68 := (R u116 (R u88 (R u84 Z1015 84) 88) 116)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29746 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3978,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z940 u20 20),(R Z5499 u48 48),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2037,Z6608,Z2037,Z2037⟩,⟨(R u127 Z3051 127),(R (R Z7227 u82 82) u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z250,(R Z4454 u48 48),Z250,Z250⟩,⟨Z1288,(R Z5748 u48 48),Z1288,Z1288⟩,⟨(R u76 Z2287 76),(R (R Z6781 u68 68) u92 92),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u63 Z3241 63),(R Z7429 u92 92),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z477,(R Z4791 u86 86),Z477,Z477⟩,⟨Z1495,Z6072,Z1495,Z1495⟩,⟨(R u113 Z2531 113),(R Z6931 u83 83),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3463,(R (R Z7669 u92 92) u104 104),Z3463,Z3463⟩⟩,⟨⟨Z714,Z5149,Z714,Z714⟩,⟨Z1798,(R Z6323 u104 104),Z1798,Z1798⟩,⟨(R u126 Z2781 126),(R Z7097 u34 34),(R u126 Z2781 126),(R u126 Z2781 126)⟩,⟨Z3691,Z7845,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4036 u48 48),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1081,(R Z5562 u48 48),Z1081,Z1081⟩,⟨(R Z2131 u106 106),(R Z6651 u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3097 u52 52),(R (R Z7248 u34 34) u82 82),(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R Z294 u86 86),Z4522,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1305,Z5825,Z1305,Z1305⟩,⟨Z2340,(R (R Z6824 u68 68) u92 92),Z2340,Z2340⟩,⟨(R u127 Z3261 127),(R Z7469 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4839,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1529,(R Z6131 u34 34),Z1529,Z1529⟩,⟨(R u113 Z2572 113),(R Z6971 u92 92),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3527,(R Z7696 u34 34),Z3527,Z3527⟩⟩,⟨⟨(R u15 Z734 15),(R Z5327 u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1846,(R (R Z6455 u34 34) u92 92),Z1846,Z1846⟩,⟨Z2855,Z7122,Z2855,Z2855⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4258 u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1142,(R Z5635 u106 106),Z1142,Z1142⟩,⟨Z2210,Z6700,Z2210,Z2210⟩,⟨(R u127 Z3163 127),(R Z7286 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4578,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1344,(R Z5869 u48 48),Z1344,Z1344⟩,⟨(R u126 (R u102 Z2382 102) 126),(R (R Z6846 u34 34) u68 68),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3318,(R Z7592 u34 34),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z620 15),Z4895,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6176 u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u116 (R u84 Z2683 84) 116),(R Z6996 u34 34),(R u116 (R u84 Z2683 84) 116),(R u116 (R u84 Z2683 84) 116)⟩,⟨Z3581,(R Z7743 u34 34),Z3581,Z3581⟩⟩,⟨⟨(R u79 Z754 79),(R Z5357 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1911,(R Z6536 u34 34),Z1911,Z1911⟩,⟨(R u49 Z2927 49),Z7158,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3810⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),(R Z4306 u86 86),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1236,(R Z5703 u48 48),Z1236,Z1236⟩,⟨Z2241,(R Z6737 u68 68),Z2241,Z2241⟩,⟨(R u126 Z3220 126),(R (R Z7353 u34 34) u83 83),(R u126 Z3220 126),(R u126 Z3220 126)⟩⟩,⟨⟨(R u1 Z414 1),Z4688,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1447,(R Z6007 u68 68),Z1447,Z1447⟩,⟨Z2503,(R Z6902 u82 82),Z2503,Z2503⟩,⟨Z3378,(R Z7641 u92 92),Z3378,Z3378⟩⟩,⟨⟨Z689,Z5105,Z689,Z689⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6228 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2731 113),(R Z7040 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3642,(R Z7776 u104 104),Z3642,Z3642⟩⟩,⟨⟨(R u79 Z794 79),(R (R (R Z5399 u48 48) u86 86) u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1975 102),(R Z6563 u34 34),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2989,(R Z7193 u82 82),Z2989,Z2989⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4002,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1038,(R Z5514 u106 106),Z1038,Z1038⟩,⟨Z2083,Z6616,Z2083,Z2083⟩,⟨(R u127 Z3062 127),(R (R Z7234 u82 82) u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z264,Z4470,Z264,Z264⟩,⟨Z1292,Z5766,Z1292,Z1292⟩,⟨Z2300,(R Z6791 u68 68),Z2300,Z2300⟩,⟨(R u127 Z3249 127),(R Z7434 u34 34),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z484,(R Z4809 u48 48),Z484,Z484⟩,⟨Z1500,Z6079,Z1500,Z1500⟩,⟨(R u113 Z2535 113),(R Z6936 u34 34),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3489,(R Z7677 u92 92),Z3489,Z3489⟩⟩,⟨⟨Z718,(R Z5168 u48 48),Z718,Z718⟩,⟨Z1809,Z6344,Z1809,Z1809⟩,⟨Z2806,(R Z7107 u92 92),Z2806,Z2806⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4134,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1085,(R Z5569 u106 106),Z1085,Z1085⟩,⟨Z2137,Z6660,Z2137,Z2137⟩,⟨(R u116 Z3108 116),(R (R Z7253 u34 34) u82 82),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u15 Z309 15),Z4534,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1311,(R (R Z5839 u48 48) u106 106),Z1311,Z1311⟩,⟨Z2344,(R (R Z6829 u34 34) u68 68),Z2344,Z2344⟩,⟨(R u63 Z3271 63),Z7481,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4855 u48 48),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u126 Z1536 126),Z6140,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u49 Z2607 49),(R Z6980 u92 92),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3538,(R Z7714 u104 104),Z3538,Z3538⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5333 u86 86) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z6474 u92 92),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R (R Z2882 u24 24) u52 52),Z7127,(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4266 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1159 88),(R Z5648 u48 48),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2217,(R Z6716 u68 68),Z2217,Z2217⟩,⟨(R u126 Z3208 126),(R (R Z7295 u83 83) u92 92),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z364,(R Z4635 u48 48),Z364,Z364⟩,⟨Z1364,Z5935,Z1364,Z1364⟩,⟨(R u102 Z2389 102),(R (R Z6867 u68 68) u104 104),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3324,Z7604,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z634 15),(R Z5075 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1625,(R (R Z6194 u34 34) u82 82),Z1625,Z1625⟩,⟨(R u116 (R u84 Z2688 84) 116),Z7007,(R u116 (R u84 Z2688 84) 116),(R u116 (R u84 Z2688 84) 116)⟩,⟨Z3589,(R (R Z7752 u34 34) u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z760 15),(R Z5363 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1957 102),(R (R Z6541 u34 34) u104 104),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2946 113),Z7166,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4354 u48 48),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1260,(R Z5713 u48 48),Z1260,Z1260⟩,⟨Z2250,(R (R Z6749 u68 68) u82 82),Z2250,Z2250⟩,⟨(R u126 Z3224 126),(R (R Z7363 u83 83) u104 104),(R u126 Z3224 126),(R u126 Z3224 126)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4709 u48 48),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1465,(R Z6016 u68 68),Z1465,Z1465⟩,⟨(R u49 Z2510 49),(R (R Z6907 u34 34) u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3394,(R (R Z7646 u34 34) u92 92),Z3394,Z3394⟩⟩,⟨⟨Z693,(R Z5123 u48 48),Z693,Z693⟩,⟨(R u102 Z1750 102),(R (R Z6254 u34 34) u83 83),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2739 113),(R Z7044 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3649,(R Z7818 u104 104),Z3649,Z3649⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5408 u48 48) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2001,(R Z6568 u34 34),Z2001,Z2001⟩,⟨(R u126 Z3002 126),(R Z7200 u82 82),(R u126 Z3002 126),(R u126 Z3002 126)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4012,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1063,(R Z5528 u48 48),Z1063,Z1063⟩,⟨Z2105,(R Z6631 u104 104),Z2105,Z2105⟩,⟨Z3075,(R Z7239 u82 82),Z3075,Z3075⟩⟩,⟨⟨(R Z273 u38 38),(R Z4486 u106 106),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1297,(R Z5775 u48 48),Z1297,Z1297⟩,⟨Z2318,(R (R Z6811 u68 68) u104 104),Z2318,Z2318⟩,⟨(R u127 Z3253 127),Z7442,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u76 Z497 76),Z4818,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1505,Z6088,Z1505,Z1505⟩,⟨(R u113 Z2540 113),Z6942,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3496,(R Z7684 u92 92),Z3496,Z3496⟩⟩,⟨⟨Z722,(R Z5183 u48 48),Z722,Z722⟩,⟨Z1815,(R Z6411 u34 34),Z1815,Z1815⟩,⟨(R u127 Z2834 127),(R (R Z7111 u92 92) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3718⟩⟩,⟨⟨⟨Z35,Z4152,Z35,Z35⟩,⟨Z1095,(R Z5582 u48 48),Z1095,Z1095⟩,⟨Z2143,Z6672,Z2143,Z2143⟩,⟨(R Z3120 u92 92),(R Z7260 u82 82),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u79 Z328 79),Z4544,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1333,(R (R Z5848 u48 48) u106 106),Z1333,Z1333⟩,⟨Z2355,(R Z6835 u68 68),Z2355,Z2355⟩,⟨(R u127 (R u126 Z3293 126) 127),(R (R Z7571 u92 92) u104 104),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u76 Z604 76),Z4866,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u126 Z1545 126),Z6148,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6986,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3553,Z7726,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z746 79),(R Z5341 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1894 u38 38),(R Z6492 u92 92),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u116 Z2886 116),(R Z7132 u34 34),(R u116 Z2886 116),(R u116 Z2886 116)⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4276 u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5660,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2224,(R Z6722 u68 68),Z2224,Z2224⟩,⟨(R u126 Z3212 126),(R (R Z7320 u83 83) u92 92),(R u126 Z3212 126),(R u126 Z3212 126)⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z4657 u48 48) u106 106),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R Z1390 u92 92),(R (R Z5963 u68 68) u82 82),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6884 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3352,(R Z7617 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5081 u86 86) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1630 u24 24),(R (R Z6206 u82 82) u104 104),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u116 (R u84 Z2692 84) 116),(R Z7018 u104 104),(R u116 (R u84 Z2692 84) 116),(R u116 (R u84 Z2692 84) 116)⟩,⟨Z3613,(R Z7757 u34 34),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z786 79),(R Z5371 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1967 102),(R Z6547 u34 34),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2955 113),(R (R (R Z7178 u34 34) u82 82) u83 83),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4378,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1268,(R Z5733 u106 106),Z1268,Z1268⟩,⟨Z2273,(R (R (R Z6754 u34 34) u68 68) u82 82),Z2273,Z2273⟩,⟨(R u126 Z3228 126),Z7412,(R u126 Z3228 126),(R u126 Z3228 126)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4714 u48 48),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1478,(R Z6040 u83 83),Z1478,Z1478⟩,⟨(R u49 Z2518 49),(R Z6913 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3417,(R (R Z7651 u34 34) u92 92),Z3417,Z3417⟩⟩,⟨⟨Z697,(R Z5131 u106 106),Z697,Z697⟩,⟨Z1770,(R Z6288 u83 83),Z1770,Z1770⟩,⟨Z2750,(R (R Z7056 u83 83) u92 92),Z2750,Z2750⟩,⟨Z3663,(R Z7825 u104 104),Z3663,Z3663⟩⟩,⟨⟨(R Z885 u20 20),(R Z5427 u48 48),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z2019,Z6580,Z2019,Z2019⟩,⟨Z3018,(R (R Z7217 u34 34) u82 82),Z3018,Z3018⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4030,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1071 u86 86),(R Z5538 u48 48),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2121,(R Z6639 u104 104),Z2121,Z2121⟩,⟨(R Z3093 u52 52),(R Z7243 u82 82),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨Z284,(R Z4500 u48 48),Z284,Z284⟩,⟨Z1301,Z5786,Z1301,Z1301⟩,⟨Z2329,(R (R Z6820 u68 68) u92 92),Z2329,Z2329⟩,⟨(R u127 Z3257 127),(R Z7449 u34 34),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4827,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1512,(R Z6104 u82 82),Z1512,Z1512⟩,⟨(R u49 Z2550 49),(R Z6961 u34 34),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3506,(R (R Z7690 u34 34) u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z728 15),(R Z5314 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1825,Z6436,Z1825,Z1825⟩,⟨(R u127 Z2847 127),(R Z7118 u34 34),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4174 u48 48),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1100 u24 24),(R Z5613 u48 48),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2152,Z6687,Z2152,Z2152⟩,⟨(R u127 (R u126 Z3152 126) 127),(R (R Z7274 u82 82) u104 104),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4568,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1339 u82 82),(R Z5858 u48 48),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R (R (R Z2374 u38 38) u48 48) u62 62),(R (R (R Z6841 u34 34) u68 68) u104 104),(R (R (R Z2374 u38 38) u48 48) u62 62),(R (R (R Z2374 u38 38) u48 48) u62 62)⟩,⟨(R u127 Z3297 127),(R Z7577 u92 92),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u92 92),(R (R Z4885 u48 48) u106 106),(R (R u76 (R Z615 u68 68) 76) u92 92),(R (R u76 (R Z615 u68 68) 76) u92 92)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6166,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u116 Z2678 116),Z6991,(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3566,(R Z7736 u34 34),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z750 79),(R Z5350 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1900 102),(R Z6507 u104 104),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u116 (R u88 Z2903 88) 116),Z7151,(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4294 u86 86),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5690 u106 106),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2236,(R Z6730 u68 68),Z2236,Z2236⟩,⟨(R u126 Z3216 126),(R (R (R Z7336 u83 83) u92 92) u104 104),(R u126 Z3216 126),(R u126 Z3216 126)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z4662 u106 106),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1401,(R (R Z5992 u34 34) u68 68),Z1401,Z1401⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6890,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3359,Z7632,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z660 79),(R Z5098 u48 48),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1655 u92 92),(R Z6215 u82 82),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u49 Z2706 49),Z7029,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3617,(R Z7762 u34 34),Z3617,Z3617⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z5378 u48 48) u86 86),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z6554 u34 34),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2965,(R Z7189 u82 82),Z2965,Z2965⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4410,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1283,(R Z5739 u48 48),Z1283,Z1283⟩,⟨(R u76 Z2277 76),(R (R Z6762 u68 68) u82 82),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u63 Z3234 63),Z7422,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4761 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1490,(R Z6054 u92 92),Z1490,Z1490⟩,⟨(R u113 Z2527 113),(R (R Z6920 u83 83) u92 92),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3454,(R Z7662 u92 92),Z3454,Z3454⟩⟩,⟨⟨Z705,(R Z5141 u106 106),Z705,Z705⟩,⟨Z1789,(R Z6310 u34 34),Z1789,Z1789⟩,⟨(R Z2776 u38 38),Z7071,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3680,Z7833,Z3680,Z3680⟩⟩,⟨⟨Z889,(R Z5466 u106 106),Z889,Z889⟩,⟨(R Z2027 u104 104),Z6588,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3037 63),(R Z7222 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3986 u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z941 u20 20),(R Z5504 u48 48),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2040,Z6611,Z2040,Z2040⟩,⟨(R u127 Z3056 127),(R (R (R Z7228 u34 34) u82 82) u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z255,(R Z4456 u48 48),Z255,Z255⟩,⟨Z1289,(R Z5761 u106 106),Z1289,Z1289⟩,⟨(R u76 Z2288 76),(R Z6782 u68 68),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u63 Z3242 63),(R Z7430 u92 92),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z478,(R (R Z4792 u86 86) u106 106),Z478,Z478⟩,⟨Z1496,(R Z6074 u104 104),Z1496,Z1496⟩,⟨(R u113 Z2532 113),Z6933,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3465,(R (R Z7671 u92 92) u104 104),Z3465,Z3465⟩⟩,⟨⟨Z715,Z5152,Z715,Z715⟩,⟨Z1799,(R Z6324 u104 104),Z1799,Z1799⟩,⟨(R u126 (R u102 Z2787 102) 126),Z7098,(R u126 (R u102 Z2787 102) 126),(R u126 (R u102 Z2787 102) 126)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4038,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1082,Z5563,Z1082,Z1082⟩,⟨(R Z2133 u106 106),(R Z6652 u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u116 Z3099 116),(R (R (R Z7250 u34 34) u82 82) u104 104),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨Z300,Z4524,Z300,Z300⟩,⟨Z1306,(R Z5828 u48 48),Z1306,Z1306⟩,⟨Z2341,(R (R Z6825 u68 68) u92 92),Z2341,Z2341⟩,⟨(R u127 Z3263 127),(R Z7470 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4845 u48 48),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u126 Z1530 126),(R Z6132 u34 34),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u113 Z2573 113),(R (R Z6972 u34 34) u92 92),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3528,(R Z7698 u104 104),Z3528,Z3528⟩⟩,⟨⟨(R u15 Z735 15),(R Z5328 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u116 Z1847 116),(R (R Z6456 u34 34) u92 92),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2859,Z7123,Z2859,Z2859⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4259 u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1153 u24 24),(R Z5636 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2211,Z6711,Z2211,Z2211⟩,⟨(R u127 Z3164 127),(R Z7289 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z349,Z4584,Z349,Z349⟩,⟨Z1349,Z5903,Z1349,Z1349⟩,⟨(R u102 Z2383 102),(R (R Z6847 u34 34) u68 68),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3319,(R Z7595 u34 34),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z621 15),(R Z4898 u48 48),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6184 u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u116 Z2684 116),(R Z6999 u34 34),(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3582,(R (R Z7748 u34 34) u104 104),Z3582,Z3582⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5359 u48 48) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1923,(R Z6538 u34 34),Z1923,Z1923⟩,⟨(R u49 Z2932 49),Z7159,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3813⟩⟩,⟨⟨⟨Z194,(R Z4308 u86 86),Z194,Z194⟩,⟨Z1247,Z5709,Z1247,Z1247⟩,⟨Z2242,(R (R Z6738 u34 34) u68 68),Z2242,Z2242⟩,⟨(R u126 Z3221 126),(R (R (R Z7355 u34 34) u83 83) u104 104),(R u126 Z3221 126),(R u126 Z3221 126)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4694 u48 48),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1452,(R Z6008 u68 68),Z1452,Z1452⟩,⟨(R Z2504 u104 104),(R Z6904 u82 82),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3380,(R Z7642 u92 92),Z3380,Z3380⟩⟩,⟨⟨Z690,(R Z5111 u48 48),Z690,Z690⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6231 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2732 113),(R (R Z7041 u82 82) u92 92),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3644,(R Z7777 u104 104),Z3644,Z3644⟩⟩,⟨⟨Z811,(R (R Z5400 u86 86) u106 106),Z811,Z811⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z6564 u34 34),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R Z2990 u62 62),(R (R Z7195 u82 82) u104 104),(R Z2990 u62 62),(R Z2990 u62 62)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4006,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1046,(R Z5517 u48 48),Z1046,Z1046⟩,⟨Z2084,Z6624,Z2084,Z2084⟩,⟨(R u127 Z3063 127),(R (R Z7236 u82 82) u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z270 u38 38),Z4474,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1293,(R Z5769 u106 106),Z1293,Z1293⟩,⟨Z2303,(R (R Z6806 u68 68) u92 92),Z2303,Z2303⟩,⟨(R u127 Z3250 127),(R Z7437 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u76 Z486 76),Z4813,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1501,Z6080,Z1501,Z1501⟩,⟨(R u113 Z2536 113),Z6937,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3491,(R Z7680 u92 92),Z3491,Z3491⟩⟩,⟨⟨Z719,(R (R Z5174 u48 48) u106 106),Z719,Z719⟩,⟨Z1812,(R Z6404 u92 92),Z1812,Z1812⟩,⟨(R u63 Z2814 63),(R (R Z7108 u34 34) u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4138,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1086,(R Z5573 u48 48),Z1086,Z1086⟩,⟨Z2139,Z6668,Z2139,Z2139⟩,⟨Z3109,(R (R Z7255 u34 34) u82 82),Z3109,Z3109⟩⟩,⟨⟨(R u15 Z314 15),(R Z4538 u48 48),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1320,(R (R Z5843 u48 48) u106 106),Z1320,Z1320⟩,⟨Z2345,(R Z6831 u68 68),Z2345,Z2345⟩,⟨(R u63 Z3273 63),Z7488,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4857,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1538,(R Z6143 u104 104),Z1538,Z1538⟩,⟨(R u49 Z2609 49),(R Z6981 u92 92),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3539,(R Z7716 u104 104),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5336 u48 48) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1871,(R Z6476 u92 92),Z1871,Z1871⟩,⟨(R Z2883 u24 24),(R Z7128 u34 34),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3742⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4267 u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1165 88),Z5653,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2218,(R (R Z6719 u68 68) u92 92),Z2218,Z2218⟩,⟨(R u126 Z3209 126),(R Z7296 u83 83),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z366,(R Z4636 u48 48),Z366,Z366⟩,⟨Z1366,Z5939,Z1366,Z1366⟩,⟨(R u126 (R u102 Z2394 102) 126),(R (R Z6868 u68 68) u104 104),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3325,Z7607,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z645 79),(R Z5076 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1627 u24 24),(R (R Z6195 u34 34) u82 82),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u116 (R u84 Z2689 84) 116),(R Z7009 u104 104),(R u116 (R u84 Z2689 84) 116),(R u116 (R u84 Z2689 84) 116)⟩,⟨Z3591,(R (R Z7753 u34 34) u104 104),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5366 u86 86) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1958 102),(R (R Z6543 u34 34) u104 104),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2947 113),Z7172,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4356 u48 48),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1262,Z5714,Z1262,Z1262⟩,⟨Z2256,(R (R Z6751 u68 68) u82 82),Z2256,Z2256⟩,⟨(R u126 Z3225 126),(R (R Z7378 u83 83) u104 104),(R u126 Z3225 126),(R u126 Z3225 126)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4710 u48 48),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1468,(R Z6023 u68 68),Z1468,Z1468⟩,⟨(R u49 Z2511 49),(R Z6908 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3395,(R (R Z7647 u34 34) u92 92),Z3395,Z3395⟩⟩,⟨⟨Z694,Z5125,Z694,Z694⟩,⟨(R u102 Z1751 102),(R (R Z6255 u34 34) u83 83),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2743 113),(R (R Z7046 u82 82) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3651,(R Z7819 u104 104),Z3651,Z3651⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5412 u48 48) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2002,Z6572,Z2002,Z2002⟩,⟨(R u126 Z3004 126),(R Z7201 u82 82),(R u126 Z3004 126),(R u126 Z3004 126)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4018,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1064,Z5532,Z1064,Z1064⟩,⟨Z2107,(R Z6632 u104 104),Z2107,Z2107⟩,⟨Z3084,(R Z7240 u82 82),Z3084,Z3084⟩⟩,⟨⟨Z275,Z4490,Z275,Z275⟩,⟨Z1298,(R Z5779 u48 48),Z1298,Z1298⟩,⟨Z2326,(R Z6817 u68 68),Z2326,Z2326⟩,⟨(R u127 Z3254 127),Z7443,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4819 u106 106),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1506,Z6096,Z1506,Z1506⟩,⟨Z2541,Z6944,Z2541,Z2541⟩,⟨Z3498,(R Z7687 u92 92),Z3498,Z3498⟩⟩,⟨⟨Z723,(R Z5187 u48 48),Z723,Z723⟩,⟨Z1817,(R Z6412 u34 34),Z1817,Z1817⟩,⟨(R u127 Z2837 127),(R Z7113 u92 92),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4158,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1096,Z5598,Z1096,Z1096⟩,⟨Z2146,Z6676,Z2146,Z2146⟩,⟨Z3124,(R Z7263 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z331 79),Z4546,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1335 u82 82) u92 92),(R Z5850 u106 106),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨(R (R (R Z2369 u38 38) u48 48) u62 62),(R Z6837 u68 68),(R (R (R Z2369 u38 38) u48 48) u62 62),(R (R (R Z2369 u38 38) u48 48) u62 62)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7573 u92 92),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u92 92),Z4877,(R (R u76 (R Z612 u68 68) 76) u92 92),(R (R u76 (R Z612 u68 68) 76) u92 92)⟩,⟨(R Z1547 u86 86),Z6152,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6987,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3557,Z7732,Z3557,Z3557⟩⟩,⟨⟨(R u79 Z747 79),(R Z5342 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1896 u38 38),(R Z6494 u34 34),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u116 (R u88 Z2892 88) 116),(R Z7133 u34 34),(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩,Z3747⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R Z4282 u86 86),(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5665 u106 106),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2229,(R (R Z6724 u68 68) u104 104),Z2229,Z2229⟩,⟨(R u126 Z3213 126),(R Z7331 u83 83),(R u126 Z3213 126),(R u126 Z3213 126)⟩⟩,⟨⟨(R Z379 u24 24),(R (R Z4658 u48 48) u106 106),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R (R Z1392 u83 83) u92 92),(R (R Z5983 u68 68) u92 92),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6886,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3353,Z7618,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z657 79),(R Z5083 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1631 u24 24),(R (R Z6207 u82 82) u104 104),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u116 (R u84 Z2693 84) 116),(R Z7020 u104 104),(R u116 (R u84 Z2693 84) 116),(R u116 (R u84 Z2693 84) 116)⟩,⟨Z3614,(R Z7758 u34 34),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z787 79),(R Z5374 u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1968 102),(R Z6548 u34 34),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2956 113),(R (R Z7179 u82 82) u83 83),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4384,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1271,(R (R Z5734 u48 48) u106 106),Z1271,Z1271⟩,⟨Z2274,(R (R Z6755 u68 68) u82 82),Z2274,Z2274⟩,⟨(R u126 Z3229 126),(R Z7413 u34 34),(R u126 Z3229 126),(R u126 Z3229 126)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4716 u48 48),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1479,Z6043,Z1479,Z1479⟩,⟨(R u49 Z2524 49),(R Z6915 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3418,(R (R Z7653 u92 92) u104 104),Z3418,Z3418⟩⟩,⟨⟨Z702,(R Z5134 u48 48),Z702,Z702⟩,⟨Z1786,(R Z6291 u83 83),Z1786,Z1786⟩,⟨Z2753,(R Z7057 u83 83),Z2753,Z2753⟩,⟨Z3665,(R Z7826 u104 104),Z3665,Z3665⟩⟩,⟨⟨(R Z886 u20 20),(R Z5439 u48 48),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z2022,Z6583,Z2022,Z2022⟩,⟨(R u63 Z3024 63),(R Z7218 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4033 u48 48),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1072 u86 86),Z5543,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2125,(R Z6640 u104 104),Z2125,Z2125⟩,⟨Z3094,(R Z7244 u82 82),Z3094,Z3094⟩⟩,⟨⟨(R u102 Z286 102),Z4506,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1302,(R Z5818 u106 106),Z1302,Z1302⟩,⟨Z2330,(R (R Z6821 u68 68) u92 92),Z2330,Z2330⟩,⟨(R u127 Z3258 127),(R Z7451 u34 34),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4828,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1514,(R Z6124 u92 92),Z1514,Z1514⟩,⟨(R u116 (R u113 Z2568 113) 116),(R Z6964 u104 104),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3517,(R Z7691 u34 34),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z730 15),(R Z5315 u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1827,Z6446,Z1827,Z1827⟩,⟨(R u127 Z2849 127),Z7119,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4175 u48 48),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1102 u24 24),Z5615,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2155,Z6688,Z2155,Z2155⟩,⟨(R u127 (R u126 Z3153 126) 127),(R (R Z7276 u82 82) u104 104),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4570,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1340 u82 82) u92 92),(R Z5863 u48 48),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨(R u102 Z2376 102),(R (R Z6842 u34 34) u68 68),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3298 127),(R Z7581 u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u92 92),(R Z4886 u106 106),(R (R u76 (R Z616 u68 68) 76) u92 92),(R (R u76 (R Z616 u68 68) 76) u92 92)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6167,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u116 (R u84 Z2680 84) 116),(R Z6992 u34 34),(R u116 (R u84 Z2680 84) 116),(R u116 (R u84 Z2680 84) 116)⟩,⟨Z3572,(R Z7739 u34 34),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z751 79),(R Z5352 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1901 102),Z6520,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2912,(R Z7152 u104 104),Z2912,Z2912⟩,Z3765⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4298 u48 48) u86 86),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5694 u48 48),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2237,(R (R Z6731 u68 68) u82 82),Z2237,Z2237⟩,⟨(R u126 Z3217 126),(R (R Z7338 u83 83) u92 92),(R u126 Z3217 126),(R u126 Z3217 126)⟩⟩,⟨⟨Z406,(R Z4668 u106 106),Z406,Z406⟩,⟨Z1407,(R Z5995 u68 68),Z1407,Z1407⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6894 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3372,(R (R Z7633 u34 34) u92 92),Z3372,Z3372⟩⟩,⟨⟨Z669,Z5102,Z669,Z669⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6216 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2707 49),Z7030,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3618,(R Z7764 u34 34),Z3618,Z3618⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5380 u86 86),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z6555 u34 34),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2980,(R (R Z7190 u82 82) u92 92),Z2980,Z2980⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4422,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1285,(R Z5743 u48 48),Z1285,Z1285⟩,⟨(R u76 Z2278 76),(R (R Z6763 u68 68) u82 82),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u63 Z3235 63),(R Z7423 u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z455,(R Z4764 u48 48),Z455,Z455⟩,⟨Z1491,(R Z6062 u34 34),Z1491,Z1491⟩,⟨(R u113 Z2528 113),(R (R Z6922 u34 34) u83 83),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3455,(R Z7666 u92 92),Z3455,Z3455⟩⟩,⟨⟨Z708,(R Z5144 u48 48),Z708,Z708⟩,⟨Z1791,(R Z6311 u34 34),Z1791,Z1791⟩,⟨(R (R Z2777 u38 38) u62 62),Z7080,(R (R Z2777 u38 38) u62 62),(R (R Z2777 u38 38) u62 62)⟩,⟨Z3683,Z7835,Z3683,Z3683⟩⟩,⟨⟨Z934,(R Z5484 u48 48),Z934,Z934⟩,⟨(R Z2028 u104 104),Z6599,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3045 127),(R Z7223 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3994,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1023,Z5509,Z1023,Z1023⟩,⟨Z2049,Z6612,Z2049,Z2049⟩,⟨(R u127 Z3057 127),(R (R (R Z7231 u82 82) u92 92) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z259,Z4458,Z259,Z259⟩,⟨Z1290,Z5762,Z1290,Z1290⟩,⟨(R Z2289 u106 106),(R (R Z6783 u34 34) u68 68),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u63 Z3247 63),(R Z7432 u92 92),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4795 u48 48) u86 86),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1497,(R Z6075 u104 104),Z1497,Z1497⟩,⟨(R u113 Z2533 113),(R Z6934 u92 92),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3467,(R (R Z7672 u92 92) u104 104),Z3467,Z3467⟩⟩,⟨⟨Z716,(R Z5153 u48 48),Z716,Z716⟩,⟨Z1800,Z6336,Z1800,Z1800⟩,⟨(R u126 (R u102 Z2793 102) 126),(R Z7100 u104 104),(R u126 (R u102 Z2793 102) 126),(R u126 (R u102 Z2793 102) 126)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4042,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1083,(R Z5567 u106 106),Z1083,Z1083⟩,⟨(R Z2134 u106 106),Z6656,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3100,(R (R Z7251 u34 34) u82 82),Z3100,Z3100⟩⟩,⟨⟨(R u15 Z302 15),(R Z4526 u106 106),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1307,(R Z5832 u48 48),Z1307,Z1307⟩,⟨Z2342,(R (R Z6827 u68 68) u92 92),Z2342,Z2342⟩,⟨Z3264,(R Z7472 u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z550 79),Z4849,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1532,Z6135,Z1532,Z1532⟩,⟨(R u113 Z2575 113),(R (R Z6975 u92 92) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3531,(R Z7705 u104 104),Z3531,Z3531⟩⟩,⟨⟨(R u15 Z737 15),(R Z5329 u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u116 Z1852 116),(R Z6459 u92 92),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2862,Z7124,Z2862,Z2862⟩,Z3737⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z4262 u86 86),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R Z1154 u24 24),(R Z5643 u48 48),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2212,Z6712,Z2212,Z2212⟩,⟨(R u127 Z3165 127),(R Z7292 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z353,(R Z4633 u48 48),Z353,Z353⟩,⟨Z1355,(R Z5907 u92 92),Z1355,Z1355⟩,⟨(R u126 Z2384 126),(R (R Z6849 u68 68) u104 104),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3320,(R Z7596 u34 34),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z622 15),(R Z4899 u48 48),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6188 u82 82) u92 92),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u116 (R u84 Z2686 84) 116),(R Z7000 u34 34),(R u116 (R u84 Z2686 84) 116),(R u116 (R u84 Z2686 84) 116)⟩,⟨Z3585,(R (R Z7749 u34 34) u104 104),Z3585,Z3585⟩⟩,⟨⟨(R u79 Z757 79),(R Z5360 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1955 102),(R Z6539 u34 34),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2940 113),Z7162,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3814⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4332,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1257,(R Z5710 u106 106),Z1257,Z1257⟩,⟨Z2244,(R (R Z6741 u68 68) u104 104),Z2244,Z2244⟩,⟨(R u126 Z3222 126),(R (R Z7357 u34 34) u83 83),(R u126 Z3222 126),(R u126 Z3222 126)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4696 u48 48),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1456,(R Z6011 u68 68),Z1456,Z1456⟩,⟨(R Z2505 u104 104),(R (R Z6905 u82 82) u92 92),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3392,(R (R Z7643 u34 34) u92 92),Z3392,Z3392⟩⟩,⟨⟨Z691,Z5112,Z691,Z691⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6232 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2733 113),(R Z7042 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3645,(R Z7781 u104 104),Z3645,Z3645⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5403 u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1977,(R Z6566 u34 34),Z1977,Z1977⟩,⟨(R u126 Z2992 126),(R Z7197 u82 82),(R u126 Z2992 126),(R u126 Z2992 126)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4008,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1048,Z5521,Z1048,Z1048⟩,⟨Z2087,Z6627,Z2087,Z2087⟩,⟨Z3068,(R (R Z7237 u82 82) u92 92),Z3068,Z3068⟩⟩,⟨⟨(R Z271 u38 38),Z4476,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1295,(R (R Z5770 u48 48) u106 106),Z1295,Z1295⟩,⟨Z2304,(R Z6807 u68 68),Z2304,Z2304⟩,⟨(R u127 Z3251 127),Z7439,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u76 Z488 76),Z4815,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1502,Z6083,Z1502,Z1502⟩,⟨(R u113 Z2537 113),(R Z6939 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3493,(R Z7681 u92 92),Z3493,Z3493⟩⟩,⟨⟨Z720,(R Z5175 u106 106),Z720,Z720⟩,⟨Z1813,Z6408,Z1813,Z1813⟩,⟨(R u63 Z2815 63),(R Z7109 u92 92),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4142,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1093,(R Z5577 u48 48),Z1093,Z1093⟩,⟨Z2140,Z6670,Z2140,Z2140⟩,⟨(R u116 Z3111 116),(R (R Z7256 u34 34) u82 82),(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4540 u48 48),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1321,(R Z5844 u106 106),Z1321,Z1321⟩,⟨Z2347,(R (R Z6832 u68 68) u104 104),Z2347,Z2347⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7567 u92 92),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4861 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u126 Z1539 126),(R Z6144 u104 104),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u49 Z2610 49),(R Z6982 u34 34),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3540,(R Z7717 u104 104),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z744 79),(R Z5337 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1892 u38 38),(R Z6480 u92 92),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2884 u24 24) u52 52),(R (R Z7130 u34 34) u104 104),(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩,Z3743⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4270 u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1171,(R Z5656 u106 106),Z1171,Z1171⟩,⟨Z2219,(R Z6720 u68 68),Z2219,Z2219⟩,⟨(R u126 Z3210 126),(R (R Z7297 u34 34) u83 83),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R Z374 u24 24),Z4638,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z5955 u68 68),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2401,(R Z6876 u68 68),Z2401,Z2401⟩,⟨Z3328,Z7611,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z646 79),(R Z5077 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1628 u24 24),(R (R Z6196 u34 34) u82 82),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u116 Z2690 116),(R Z7016 u104 104),(R u116 Z2690 116),(R u116 Z2690 116)⟩,⟨Z3593,(R Z7754 u34 34),Z3593,Z3593⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5369 u48 48) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1959 102),(R (R Z6544 u34 34) u104 104),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2952 113),(R (R Z7173 u82 82) u83 83),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4370,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1264,Z5715,Z1264,Z1264⟩,⟨(R (R Z2264 u12 12) u48 48),(R (R (R Z6752 u68 68) u82 82) u92 92),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨(R u126 Z3226 126),(R (R Z7382 u83 83) u104 104),(R u126 Z3226 126),(R u126 Z3226 126)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4711 u48 48),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1470,(R Z6027 u68 68),Z1470,Z1470⟩,⟨(R u49 Z2514 49),(R (R Z6910 u82 82) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3397,(R (R Z7648 u34 34) u92 92),Z3397,Z3397⟩⟩,⟨⟨Z695,Z5127,Z695,Z695⟩,⟨(R Z1762 u106 106),(R (R Z6267 u83 83) u104 104),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2744 113),(R Z7051 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3658,(R Z7822 u104 104),Z3658,Z3658⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5413 u48 48) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2015,(R Z6575 u104 104),Z2015,Z2015⟩,⟨(R u126 Z3009 126),(R (R Z7215 u82 82) u92 92),(R u126 Z3009 126),(R u126 Z3009 126)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4022 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1065,Z5534,Z1065,Z1065⟩,⟨Z2108,(R Z6635 u104 104),Z2108,Z2108⟩,⟨Z3087,(R (R Z7241 u82 82) u104 104),Z3087,Z3087⟩⟩,⟨⟨(R u102 Z277 102),Z4494,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1299,(R Z5783 u48 48),Z1299,Z1299⟩,⟨Z2327,(R (R Z6818 u68 68) u92 92),Z2327,Z2327⟩,⟨(R u127 Z3255 127),(R (R Z7446 u34 34) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4822 u48 48),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1508,Z6099,Z1508,Z1508⟩,⟨(R u49 Z2546 49),Z6945,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3500,(R Z7688 u34 34),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z726 15),(R Z5188 u48 48),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1818,Z6420,Z1818,Z1818⟩,⟨(R u127 Z2840 127),(R Z7116 u92 92),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4170,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1097 u24 24),(R Z5601 u106 106),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨Z2148,Z6683,Z2148,Z2148⟩,⟨(R u63 Z3140 63),(R Z7264 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4548,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1336 u82 82) u92 92),(R Z5853 u48 48),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨(R (R Z2370 u38 38) u48 48),(R Z6838 u68 68),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u127 Z3295 127),(R Z7574 u92 92),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u76 (R Z613 u68 68) 76),(R Z4879 u48 48),(R u76 (R Z613 u68 68) 76),(R u76 (R Z613 u68 68) 76)⟩,⟨Z1553,Z6155,Z1553,Z1553⟩,⟨(R u113 Z2632 113),Z6988,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3560,(R (R Z7734 u34 34) u104 104),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z748 79),(R Z5346 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1897,(R Z6495 u34 34),Z1897,Z1897⟩,⟨(R u116 Z2896 116),(R Z7136 u34 34),(R u116 Z2896 116),(R u116 Z2896 116)⟩,Z3749⟩⟩,⟨⟨⟨Z148,(R (R Z4286 u86 86) u106 106),Z148,Z148⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5683 u48 48),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2230,(R Z6726 u68 68),Z2230,Z2230⟩,⟨(R u126 Z3214 126),(R (R Z7332 u83 83) u92 92),(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4659 u48 48) u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1395,(R (R Z5990 u34 34) u68 68),Z1395,Z1395⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6888,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3355,Z7623,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5084 u48 48) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u88 Z1646 88),(R (R Z6208 u82 82) u104 104),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u116 Z2694 116),(R Z7021 u104 104),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3615,(R Z7759 u34 34),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5375 u86 86) u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1969 102),(R Z6551 u34 34),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2958 113),(R (R (R Z7181 u82 82) u83 83) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4406 u48 48),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1274,(R Z5735 u106 106),Z1274,Z1274⟩,⟨(R u76 Z2275 76),(R (R (R Z6757 u68 68) u82 82) u104 104),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u63 Z3232 63),Z7418,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4722,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1481,Z6044,Z1481,Z1481⟩,⟨(R u113 Z2525 113),(R Z6916 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3451,(R Z7655 u92 92),Z3451,Z3451⟩⟩,⟨⟨Z703,Z5135,Z703,Z703⟩,⟨Z1787,Z6299,Z1787,Z1787⟩,⟨(R (R Z2774 u38 38) u62 62),(R Z7067 u83 83),(R (R Z2774 u38 38) u62 62),(R (R Z2774 u38 38) u62 62)⟩,⟨Z3666,(R Z7829 u104 104),Z3666,Z3666⟩⟩,⟨⟨(R Z887 u20 20),(R Z5450 u48 48),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z2024 u104 104),Z6584,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3025 63),(R Z7219 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4034 u48 48),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1074 u86 86),(R Z5547 u48 48),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2128,(R Z6646 u104 104),Z2128,Z2128⟩,⟨(R Z3095 u52 52),(R Z7246 u82 82),(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R u102 Z288 102),Z4514,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1303,(R (R Z5819 u48 48) u106 106),Z1303,Z1303⟩,⟨Z2338,(R (R (R Z6822 u68 68) u92 92) u104 104),Z2338,Z2338⟩,⟨(R u127 Z3259 127),(R Z7452 u34 34),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4834 u48 48),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1517,Z6128,Z1517,Z1517⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6966,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3519,(R Z7692 u34 34),Z3519,Z3519⟩⟩,⟨⟨(R u15 Z731 15),(R Z5316 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1836,(R Z6452 u92 92),Z1836,Z1836⟩,⟨(R u127 Z2850 127),Z7120,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4176 u48 48),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1129,(R Z5628 u48 48),Z1129,Z1129⟩,⟨Z2189,Z6696,Z2189,Z2189⟩,⟨(R u127 (R u126 Z3154 126) 127),(R (R Z7277 u82 82) u104 104),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4574 u48 48),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1341,(R Z5864 u48 48),Z1341,Z1341⟩,⟨(R u126 Z2377 126),(R (R Z6843 u34 34) u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u127 Z3300 127),Z7587,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u92 92),(R Z4890 u48 48),(R (R u76 (R Z617 u68 68) 76) u92 92),(R (R u76 (R Z617 u68 68) 76) u92 92)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6168,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u116 Z2681 116),(R (R Z6994 u34 34) u104 104),(R u116 Z2681 116),(R u116 Z2681 116)⟩,⟨Z3575,(R Z7740 u34 34),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z752 79),(R Z5353 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1905 102),(R Z6534 u34 34),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2920 49),(R Z7154 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3773⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4300 u48 48) u86 86),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5698 u48 48),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2238,(R Z6735 u68 68),Z2238,Z2238⟩,⟨(R u126 Z3218 126),(R (R Z7343 u34 34) u83 83),(R u126 Z3218 126),(R u126 Z3218 126)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4678 u48 48),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1418 u12 12) u20 20),(R Z5999 u68 68),(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨(R Z2501 u104 104),Z6899,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3373,(R (R Z7636 u92 92) u104 104),Z3373,Z3373⟩⟩,⟨⟨Z671,Z5103,Z671,Z671⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6220 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2719 49),Z7036,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3619,(R Z7765 u34 34),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z5390 u86 86) u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z6556 u34 34),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2981,(R Z7191 u82 82),Z2981,Z2981⟩,Z3847⟩⟩,⟨⟨⟨Z244,Z4426,Z244,Z244⟩,⟨Z1286,Z5744,Z1286,Z1286⟩,⟨Z2285,(R (R (R Z6769 u34 34) u68 68) u83 83),Z2285,Z2285⟩,⟨(R u63 Z3238 63),(R (R Z7424 u34 34) u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z459,(R Z4788 u86 86),Z459,Z459⟩,⟨Z1492,(R Z6063 u34 34),Z1492,Z1492⟩,⟨(R u113 Z2529 113),(R (R Z6925 u83 83) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3456,(R (R Z7667 u92 92) u104 104),Z3456,Z3456⟩⟩,⟨⟨Z710,Z5145,Z710,Z710⟩,⟨Z1796,(R Z6312 u34 34),Z1796,Z1796⟩,⟨(R (R Z2778 u38 38) u62 62),Z7081,(R (R Z2778 u38 38) u62 62),(R (R Z2778 u38 38) u62 62)⟩,⟨Z3686,Z7836,Z3686,Z3686⟩⟩,⟨⟨Z935,(R (R Z5490 u48 48) u106 106),Z935,Z935⟩,⟨Z2029,Z6600,Z2029,Z2029⟩,⟨(R u127 Z3049 127),(R Z7225 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3998,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1025,Z5510,Z1025,Z1025⟩,⟨(R (R Z2052 u38 38) u48 48),Z6615,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u127 Z3061 127),(R (R Z7233 u82 82) u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z261,Z4462,Z261,Z261⟩,⟨Z1291,(R Z5764 u48 48),Z1291,Z1291⟩,⟨Z2295,(R (R Z6786 u68 68) u104 104),Z2295,Z2295⟩,⟨(R u127 Z3248 127),(R Z7433 u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4797 u86 86),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1499,(R Z6076 u104 104),Z1499,Z1499⟩,⟨(R u113 Z2534 113),Z6935,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3488,(R Z7674 u92 92),Z3488,Z3488⟩⟩,⟨⟨Z717,Z5155,Z717,Z717⟩,⟨Z1808,Z6342,Z1808,Z1808⟩,⟨(R u126 (R u102 Z2796 102) 126),Z7106,(R u126 (R u102 Z2796 102) 126),(R u126 (R u102 Z2796 102) 126)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4126 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1084,(R (R Z5568 u48 48) u106 106),Z1084,Z1084⟩,⟨Z2135,Z6659,Z2135,Z2135⟩,⟨(R u116 Z3105 116),(R (R Z7252 u34 34) u82 82),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u15 Z308 15),Z4532,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1308,(R Z5833 u48 48),Z1308,Z1308⟩,⟨Z2343,(R (R Z6828 u68 68) u92 92),Z2343,Z2343⟩,⟨(R u63 Z3269 63),(R Z7473 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4854,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u126 Z1533 126),Z6136,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2594,(R Z6977 u92 92),Z2594,Z2594⟩,⟨Z3536,(R Z7713 u104 104),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z741 15),(R Z5330 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u116 Z1858 116),(R Z6472 u92 92),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R Z2881 u24 24) u52 52),Z7126,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4263 u86 86),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1158 88),(R Z5647 u48 48),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2214,(R (R Z6714 u68 68) u82 82),Z2214,Z2214⟩,⟨(R u127 Z3166 127),(R Z7294 u83 83),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z360,(R Z4634 u48 48),Z360,Z360⟩,⟨Z1356,(R Z5915 u34 34),Z1356,Z1356⟩,⟨(R u126 (R u102 Z2388 102) 126),(R (R Z6864 u68 68) u104 104),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3321,(R Z7598 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z630 15),(R Z5074 u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1606,(R Z6192 u82 82),Z1606,Z1606⟩,⟨(R u116 Z2687 116),(R Z7002 u104 104),(R u116 Z2687 116),(R u116 Z2687 116)⟩,⟨Z3586,(R (R Z7750 u34 34) u104 104),Z3586,Z3586⟩⟩,⟨⟨Z758,(R Z5361 u86 86),Z758,Z758⟩,⟨(R u102 Z1956 102),(R Z6540 u34 34),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2943 113),Z7163,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4342 u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1259,Z5712,Z1259,Z1259⟩,⟨Z2245,(R Z6747 u68 68),Z2245,Z2245⟩,⟨(R u126 Z3223 126),(R (R Z7360 u34 34) u83 83),(R u126 Z3223 126),(R u126 Z3223 126)⟩⟩,⟨⟨(R u1 Z426 1),Z4702,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1464,(R Z6015 u68 68),Z1464,Z1464⟩,⟨(R u49 Z2509 49),(R Z6906 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3393,(R (R (R Z7645 u34 34) u92 92) u104 104),Z3393,Z3393⟩⟩,⟨⟨Z692,Z5116,Z692,Z692⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6235 u83 83),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2738 113),(R (R Z7043 u34 34) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3647,(R Z7798 u104 104),Z3647,Z3647⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5404 u48 48) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1978,(R Z6567 u34 34),Z1978,Z1978⟩,⟨(R u126 Z2998 126),(R Z7198 u82 82),(R u126 Z2998 126),(R u126 Z2998 126)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4010,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1049,(R Z5525 u106 106),Z1049,Z1049⟩,⟨Z2104,Z6628,Z2104,Z2104⟩,⟨Z3071,(R (R Z7238 u34 34) u82 82),Z3071,Z3071⟩⟩,⟨⟨(R Z272 u38 38),Z4482,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1296,(R Z5771 u106 106),Z1296,Z1296⟩,⟨Z2317,(R (R Z6808 u34 34) u68 68),Z2317,Z2317⟩,⟨(R u127 Z3252 127),Z7440,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u76 Z496 76),Z4816,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1503,Z6084,Z1503,Z1503⟩,⟨(R u113 Z2538 113),Z6941,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3495,(R Z7683 u92 92),Z3495,Z3495⟩⟩,⟨⟨Z721,(R Z5179 u48 48),Z721,Z721⟩,⟨Z1814,(R Z6410 u34 34),Z1814,Z1814⟩,⟨(R u63 Z2826 63),(R Z7110 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4146,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1094,(R Z5581 u48 48),Z1094,Z1094⟩,⟨Z2142,Z6671,Z2142,Z2142⟩,⟨(R u116 Z3114 116),(R (R Z7258 u82 82) u104 104),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u15 Z320 15),Z4542,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1324,(R (R Z5847 u48 48) u106 106),Z1324,Z1324⟩,⟨Z2348,(R Z6833 u68 68),Z2348,Z2348⟩,⟨(R u127 (R u126 Z3292 126) 127),(R (R Z7568 u34 34) u92 92),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4864 u48 48),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u126 Z1542 126),Z6147,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6985 u104 104),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3542,Z7725,Z3542,Z3542⟩⟩,⟨⟨(R u79 Z745 79),(R Z5340 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1893 u38 38),(R Z6491 u92 92),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2885 u24 24) u52 52),(R Z7131 u34 34),(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4274 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1181 u83 83),(R Z5659 u48 48),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2223,(R (R Z6721 u34 34) u68 68),Z2223,Z2223⟩,⟨(R u126 Z3211 126),(R Z7305 u83 83),(R u126 Z3211 126),(R u126 Z3211 126)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4652 u106 106),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z5959 u68 68),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6883 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3351,(R Z7613 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z647 79),(R Z5078 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1629,(R Z6204 u82 82),Z1629,Z1629⟩,⟨(R u116 (R u84 Z2691 84) 116),(R Z7017 u104 104),(R u116 (R u84 Z2691 84) 116),(R u116 (R u84 Z2691 84) 116)⟩,⟨Z3595,(R Z7755 u34 34),Z3595,Z3595⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5370 u86 86),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u102 Z1960 102),(R Z6546 u34 34),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2953 113),(R (R Z7177 u82 82) u83 83),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4374,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1265,(R Z5728 u48 48),Z1265,Z1265⟩,⟨(R (R Z2265 u12 12) u48 48),(R (R Z6753 u68 68) u82 82),(R (R Z2265 u12 12) u48 48),(R (R Z2265 u12 12) u48 48)⟩,⟨(R u126 Z3227 126),(R Z7411 u92 92),(R u126 Z3227 126),(R u126 Z3227 126)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4712 u48 48),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1471,(R Z6036 u82 82),Z1471,Z1471⟩,⟨(R u49 Z2515 49),(R Z6912 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3413,(R (R Z7650 u34 34) u92 92),Z3413,Z3413⟩⟩,⟨⟨Z696,Z5128,Z696,Z696⟩,⟨Z1765,(R Z6280 u83 83),Z1765,Z1765⟩,⟨(R u113 Z2745 113),(R Z7052 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3661,(R Z7823 u104 104),Z3661,Z3661⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5424 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2016,(R Z6576 u104 104),Z2016,Z2016⟩,⟨(R Z3015 u106 106),(R Z7216 u82 82),(R Z3015 u106 106),(R Z3015 u106 106)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4026,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1070 u86 86),(R Z5535 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2109,(R Z6636 u104 104),Z2109,Z2109⟩,⟨(R Z3092 u52 52),(R Z7242 u82 82),(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4498 u48 48),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1300,(R Z5784 u48 48),Z1300,Z1300⟩,⟨Z2328,(R (R (R Z6819 u34 34) u68 68) u92 92),Z2328,Z2328⟩,⟨(R u127 Z3256 127),(R Z7448 u34 34),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z512,Z4823,Z512,Z512⟩,⟨Z1511,Z6100,Z1511,Z1511⟩,⟨(R u49 Z2548 49),(R Z6959 u92 92),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3505,(R Z7689 u34 34),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z727 15),(R Z5313 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1823,(R Z6423 u104 104),Z1823,Z1823⟩,⟨(R u127 Z2846 127),(R Z7117 u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4173 u48 48),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1098 u24 24),(R Z5604 u48 48),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2149,Z6684,Z2149,Z2149⟩,⟨(R u127 (R u126 Z3151 126) 127),(R (R Z7273 u82 82) u104 104),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4564 u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1338 u82 82) u92 92),(R Z5857 u48 48),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨(R (R (R Z2372 u38 38) u48 48) u62 62),(R (R Z6839 u34 34) u68 68),(R (R (R Z2372 u38 38) u48 48) u62 62),(R (R (R Z2372 u38 38) u48 48) u62 62)⟩,⟨(R u127 Z3296 127),(R Z7576 u92 92),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),(R Z4884 u106 106),(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6156,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2634 113),Z6990,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3561,(R Z7735 u34 34),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5348 u48 48) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1899 102),(R Z6496 u34 34),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u116 (R u88 Z2898 88) 116),Z7144,(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩,Z3756⟩⟩,⟨⟨⟨Z154,(R Z4290 u86 86),Z154,Z154⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z5689 u48 48) u106 106),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2235,(R Z6729 u68 68),Z2235,Z2235⟩,⟨(R u126 Z3215 126),(R (R (R Z7333 u34 34) u83 83) u92 92),(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4660 u48 48) u106 106),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1398,(R (R Z5991 u34 34) u68 68),Z1398,Z1398⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6889 u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3357,Z7629,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z659 79),(R Z5085 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u88 Z1647 88),(R Z6212 u82 82),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2700,Z7026,Z2700,Z2700⟩,⟨Z3616,(R Z7761 u34 34),Z3616,Z3616⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5377 u86 86),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u102 Z1970 102),(R Z6552 u34 34),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2961,(R (R Z7183 u82 82) u83 83),Z2961,Z2961⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4408 u48 48),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1282,(R Z5736 u106 106),Z1282,Z1282⟩,⟨Z2276,(R (R Z6759 u68 68) u82 82),Z2276,Z2276⟩,⟨(R u63 Z3233 63),Z7421,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4754,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1482,Z6050,Z1482,Z1482⟩,⟨(R u113 Z2526 113),(R Z6917 u83 83),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3452,(R Z7659 u92 92),Z3452,Z3452⟩⟩,⟨⟨Z704,Z5138,Z704,Z704⟩,⟨Z1788,(R Z6303 u92 92),Z1788,Z1788⟩,⟨(R Z2775 u62 62),(R Z7070 u92 92),(R Z2775 u62 62),(R Z2775 u62 62)⟩,⟨Z3670,(R Z7832 u104 104),Z3670,Z3670⟩⟩,⟨⟨(R Z888 u20 20),(R Z5460 u48 48),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z2025 u104 104),Z6587,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3035 63),(R (R Z7220 u82 82) u104 104),(R u63 Z3035 63),(R u63 Z3035 63)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4035 u48 48),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1075,Z5548,Z1075,Z1075⟩,⟨(R Z2130 u106 106),(R Z6647 u104 104),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3096 u52 52),(R Z7247 u82 82),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u102 Z291 102),Z4516,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1304,(R Z5824 u48 48),Z1304,Z1304⟩,⟨Z2339,(R (R Z6823 u68 68) u92 92),Z2339,Z2339⟩,⟨(R u127 Z3260 127),Z7459,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4836,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1527,(R Z6130 u34 34),Z1527,Z1527⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6970,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3521,(R Z7695 u34 34),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5323 u48 48) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1839 u34 34) u52 52),(R (R Z6454 u34 34) u92 92),(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨(R u127 Z2852 127),(R Z7121 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4182,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1141,(R (R Z5634 u48 48) u106 106),Z1141,Z1141⟩,⟨Z2191,Z6699,Z2191,Z2191⟩,⟨(R u127 Z3162 127),(R Z7285 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4576 u48 48),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1343,Z5866,Z1343,Z1343⟩,⟨Z2378,(R (R Z6844 u34 34) u68 68),Z2378,Z2378⟩,⟨Z3317,(R (R Z7590 u34 34) u104 104),Z3317,Z3317⟩⟩,⟨⟨Z618,(R Z4894 u48 48),Z618,Z618⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6174 u82 82),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u116 (R u84 Z2682 84) 116),(R Z6995 u34 34),(R u116 (R u84 Z2682 84) 116),(R u116 (R u84 Z2682 84) 116)⟩,⟨Z3578,(R (R Z7741 u34 34) u104 104),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5356 u86 86) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1906 102),(R Z6535 u34 34),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2921 49),(R Z7157 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3774⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4302 u86 86),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1235,(R Z5702 u48 48),Z1235,Z1235⟩,⟨Z2240,(R (R Z6736 u68 68) u92 92),Z2240,Z2240⟩,⟨(R u126 Z3219 126),(R (R Z7346 u83 83) u104 104),(R u126 Z3219 126),(R u126 Z3219 126)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4680 u48 48),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1420 u12 12) u20 20),(R (R Z6003 u68 68) u104 104),(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨(R Z2502 u104 104),Z6900,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3375,(R Z7638 u92 92),Z3375,Z3375⟩⟩,⟨⟨Z688,Z5104,Z688,Z688⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6226 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2727 113),(R Z7038 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3620,(R Z7768 u34 34),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z5393 u48 48) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z6562 u34 34),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R Z2987 u62 62),(R (R Z7192 u34 34) u82 82),(R Z2987 u62 62),(R Z2987 u62 62)⟩,Z3848⟩⟩,⟨⟨⟨Z247,Z4432,Z247,Z247⟩,⟨Z1287,(R Z5747 u48 48),Z1287,Z1287⟩,⟨(R u76 Z2286 76),(R (R (R Z6772 u68 68) u83 83) u104 104),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u63 Z3239 63),(R (R Z7427 u92 92) u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z465,(R Z4789 u86 86),Z465,Z465⟩,⟨Z1494,(R Z6064 u34 34),Z1494,Z1494⟩,⟨(R u113 Z2530 113),(R Z6927 u83 83),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3460,(R (R Z7668 u92 92) u104 104),Z3460,Z3460⟩⟩,⟨⟨Z711,Z5146,Z711,Z711⟩,⟨Z1797,(R Z6322 u104 104),Z1797,Z1797⟩,⟨(R (R Z2779 u38 38) u62 62),(R Z7095 u92 92),(R (R Z2779 u38 38) u62 62),(R (R Z2779 u38 38) u62 62)⟩,⟨Z3689,Z7839,Z3689,Z3689⟩⟩,⟨⟨(R Z938 u20 20),(R Z5495 u48 48),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2036,(R Z6603 u104 104),Z2036,Z2036⟩,⟨(R u127 Z3050 127),(R Z7226 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3895⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29746 ok29746)
