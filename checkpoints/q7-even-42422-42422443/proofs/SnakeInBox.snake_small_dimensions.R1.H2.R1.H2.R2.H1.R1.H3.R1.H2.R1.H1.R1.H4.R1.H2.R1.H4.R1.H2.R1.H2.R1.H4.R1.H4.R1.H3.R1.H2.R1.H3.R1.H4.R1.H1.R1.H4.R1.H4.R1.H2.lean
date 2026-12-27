import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1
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
private def s35592 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963877532305375248) (lf 990910677223440434) (lf 57349)) (node (lf 864779649611399312) (lf 9297942723055982067736) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 12544308438262509879364) (lf 927847081992372288) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16980599027) (lf 3758407688) (lf 16980599027) (lf 16980599027))) (node (node (lf 9887580933094851559428) (lf 131954482479148) (lf 972888583474593862) (lf 9887580933094851559428)) (node (lf 1466517) (lf 6863008536317934354460) (lf 1466517) (lf 1466517)) (node (lf 139103053766813) (lf 12818251784) (lf 139103053766813) (lf 139103053766813)) (node (lf 8657969217) (lf 1099008059235991560) (lf 8657969217) (lf 8657969217))) (node (node (lf 83418980732527781374738436) (lf 1135017070347386952) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 614467) (lf 927843783054671916) (lf 614467) (lf 614467)) (node (lf 16040943787) (lf 122609103093798) (lf 16040943787) (lf 16040943787)) (node (lf 3359023) (lf 9003001976861882023948) (lf 3359023) (lf 3359023))) (node (node (lf 14698111115) (lf 783705505637187600) (lf 14698111115) (lf 14698111115)) (node (lf 1663173) (lf 981880382318870574) (lf 1663173) (lf 1663173)) (node (lf 66528306159701) (lf 1004418178912763974) (lf 66528306159701) (lf 66528306159701)) (node (lf 3490145) (lf 134148203675686) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1409359877) (lf 878307490654584856) (lf 118760543928376) (lf 1409359877)) (node (lf 90068884532266470469812234) (lf 7600923333064909127704) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 135804116164807) (lf 9150666030031676768320) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329366109) (lf 97860293378056) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5301985295) (lf 963877534318641198) (lf 990910679370924114) (lf 5301985295)) (node (lf 35737953558553) (lf 7600923335263932383260) (lf 35737953558553) (lf 35737953558553)) (node (lf 942187) (lf 105012756004876) (lf 942187) (lf 942187)) (node (lf 3293443) (lf 909804095509151756) (lf 3293443) (lf 3293443))) (node (node (lf 5838659603) (lf 1117010368419266646) (lf 5838659603) (lf 5838659603)) (node (lf 47834057990151) (lf 1117002666804314156) (lf 47834057990151) (lf 47834057990151)) (node (lf 1957999) (lf 945860936517435434) (lf 1957999) (lf 1957999)) (node (lf 3277113) (lf 801722104512135188) (lf 3277113) (lf 3277113))) (node (node (lf 121506840682645) (lf 9297996761853464100880) (lf 121506840682645) (lf 121506840682645)) (node (lf 15906611341) (lf 8043645207327418089526) (lf 15906611341) (lf 15906611341)) (node (lf 2023543) (lf 1062972121699680338) (lf 2023543) (lf 2023543)) (node (lf 3244397) (lf 129756868476966) (lf 3244397) (lf 3244397)))) (node (node (node (lf 40133315338247) (lf 878307490923020316) (lf 1062970465587003448) (lf 40133315338247)) (node (lf 25841409253391) (lf 1080947480969510936) (lf 25841409253391) (lf 25841409253391)) (node (lf 1794139) (lf 1117005965339295822) (lf 1794139) (lf 1794139)) (node (lf 1139548161054703836) (lf 6979780616) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1224996691971768328) (lf 1116999922186387510) (lf 1098999263142936668) (lf 1224996691971768328)) (node (lf 1126004372998078634) (lf 981870486714220572) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7852564549) (lf 1062972117002059788) (lf 7852564549) (lf 7852564549)) (node (lf 3440913) (lf 801717706465624076) (lf 3440913) (lf 3440913))) (node (node (lf 18143619751945) (lf 684626313834856464) (lf 18143619751945) (lf 18143619751945)) (node (lf 8486466154191170060422) (lf 1135026961187029036) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911023) (lf 1098983324385181746) (lf 16040911023) (lf 16040911023)) (node (lf 3293511) (lf 8707745989688981749780) (lf 3293511) (lf 3293511))) (node (node (lf 1319067) (lf 9150566924451595370512) (lf 1319067) (lf 1319067)) (node (lf 1695889) (lf 9150566945342316298294) (lf 1695889) (lf 1695889)) (node (lf 16577650871) (lf 129757338239080) (lf 16577650871) (lf 16577650871)) (node (lf 3449251) (lf 882798992432857130) (lf 3449251) (lf 3449251)))) (node (node (node (lf 5033517067) (lf 105557411594275) (lf 9002920942854914785348) (lf 5033517067)) (node (lf 131954281660560) (lf 927827290380140572) (lf 131954281660560) (lf 131954281660560)) (node (lf 9224371956933029675162) (lf 9298276037806919712880) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056415) (lf 111057654333448) (lf 2056415) (lf 2056415))) (node (node (lf 10403094675) (lf 927848738507571264) (lf 10403094675) (lf 10403094675)) (node (lf 532543) (lf 95663149137964) (lf 532543) (lf 532543)) (node (lf 108807751488355205487820872) (lf 118760074805268) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3408159) (lf 882782499758440460) (lf 3408159) (lf 3408159))) (node (node (lf 1269787) (lf 8855139796094808195088) (lf 1269787) (lf 1269787)) (node (lf 1663051) (lf 8855274920576303972398) (lf 1663051) (lf 1663051)) (node (lf 1990771) (lf 134153237332024) (lf 1990771) (lf 1990771)) (node (lf 3277139) (lf 1098997066267262996) (lf 3277139) (lf 3277139))) (node (node (lf 2214830105) (lf 819738698689380376) (lf 2214830105) (lf 2214830105)) (node (lf 133605092909203) (lf 963872580610719802) (lf 133605092909203) (lf 133605092909203)) (node (lf 140754200477940) (lf 76972793364488) (lf 140754200477940) (lf 140754200477940)) (node (lf 107214866432035) (lf 118759201636402) (lf 107214866432035) (lf 107214866432035))))) (node (node (node (node (lf 548869) (lf 1135014318145765392) (lf 9003001997752602951730) (lf 548869)) (node (lf 30239724199943) (lf 819738700702728216) (lf 30239724199943) (lf 30239724199943)) (node (lf 1761367) (lf 9150512907644345892928) (lf 1761367) (lf 1761367)) (node (lf 16846315739) (lf 129749620146184) (lf 16846315739) (lf 16846315739))) (node (node (lf 9887652997286160605188) (lf 138546787147820) (lf 118760544206918) (lf 9887652997286160605188)) (node (lf 16376021140) (lf 819740899725983772) (lf 16376021140) (lf 16376021140)) (node (lf 1827031) (lf 122608834625544) (lf 1827031) (lf 1827031)) (node (lf 17249050817) (lf 7305577262904345001996) (lf 17249050817) (lf 17249050817))) (node (node (lf 10182981046451145187332) (lf 981897981551394894) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1663171) (lf 1116994970222805036) (lf 1663171) (lf 1663171)) (node (lf 1941613) (lf 12818645030) (lf 1941613) (lf 1941613)) (node (lf 3522863) (lf 81367618863124) (lf 3522863) (lf 3522863))) (node (node (lf 1946378253) (lf 7084369458605781860368) (lf 1946378253) (lf 1946378253)) (node (lf 14832722117) (lf 9298122879135705120814) (lf 14832722117) (lf 14832722117)) (node (lf 66528306045013) (lf 1004418179181199434) (lf 66528306045013) (lf 66528306045013)) (node (lf 3195235) (lf 118760409694246) (lf 3195235) (lf 3195235)))) (node (node (node (lf 4630683653) (lf 107212584943640) (lf 1098987168514752568) (lf 4630683653)) (node (lf 129205167022219) (lf 9150449835259330035736) (lf 129205167022219) (lf 129205167022219)) (node (lf 9076798002144061571222) (lf 9150512912042392404040) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852675792889672658419804) (lf 945853783786012680) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 11745222795) (lf 1135002771930857507) (lf 990907373722501202) (lf 11745222795)) (node (lf 1405158271937331224) (lf 8855301932278463594524) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1925351) (lf 122604942196748) (lf 1925351) (lf 1925351)) (node (lf 3178761) (lf 76972793577484) (lf 3178761) (lf 3178761))) (node (node (lf 10268893319) (lf 1135026965952036954) (lf 10268893319) (lf 10268893319)) (node (lf 127007486189767) (lf 1117005965339246636) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584210991) (lf 105014769811498) (lf 7584210991) (lf 7584210991)) (node (lf 3473729) (lf 945837291111645204) (lf 3473729) (lf 3473729))) (node (node (lf 8117288054694580748428) (lf 8043645186436697161744) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 43435743043599) (lf 7896107283534492270646) (lf 43435743043599) (lf 43435743043599)) (node (lf 8121147447) (lf 120960776134748) (lf 8121147447) (lf 8121147447)) (node (lf 3375473) (lf 1099008059235991590) (lf 3375473) (lf 3375473)))) (node (node (node (lf 9739988966106397196292) (lf 963877533110681628) (lf 1099008059235991608) (lf 9739988966106397196292)) (node (lf 11745452175) (lf 8855401009271242670104) (lf 11745452175) (lf 11745452175)) (node (lf 51133398212635) (lf 9298276019115222040654) (lf 51133398212635) (lf 51133398212635)) (node (lf 1056879) (lf 945863679390810120) (lf 1056879) (lf 1056879))) (node (node (lf 1187981) (lf 927848738104918074) (lf 1187981) (lf 1187981)) (node (lf 4362559533) (lf 8043744272225569259548) (lf 4362559533) (lf 4362559533)) (node (lf 7047274535) (lf 122605478920212) (lf 7047274535) (lf 7047274535)) (node (lf 3178773) (lf 909804095509299212) (lf 3178773) (lf 3178773))) (node (node (lf 10330428900450345598996) (lf 9150269686876188377104) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 40136939708425) (lf 6863008546213539004462) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856946281) (lf 122608700391480) (lf 62129856946281) (lf 62129856946281)) (node (lf 3162443) (lf 891794097059708948) (lf 3162443) (lf 3162443))) (node (node (lf 1826977) (lf 9298275985030361579536) (lf 1826977) (lf 1826977)) (node (lf 131955221397648) (lf 9298276005921082507318) (lf 131955221397648) (lf 131955221397648)) (node (lf 66528440295481) (lf 1099008066416705644) (lf 66528440295481) (lf 66528440295481)) (node (lf 3219847) (lf 909820590197129258) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13624254603) (lf 109955995164716) (lf 8707809066472044118084) (lf 13624254603)) (node (lf 11289668611578869858322) (lf 1080949679992438812) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 6241869909) (lf 122610311200831) (lf 6241869909) (lf 6241869909)) (node (lf 2023615) (lf 115455700910088) (lf 2023615) (lf 2023615))) (node (node (lf 12013756563) (lf 981891934036115520) (lf 12013756563) (lf 12013756563)) (node (lf 1581247) (lf 1135002771930857516) (lf 1581247) (lf 1581247)) (node (lf 13282196226605860044872) (lf 122605479460884) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3522847) (lf 9002902897670079692812) (lf 3522847) (lf 3522847))) (node (node (lf 6107144219) (lf 819734300642869264) (lf 6107144219) (lf 6107144219)) (node (lf 12175256455500754599946) (lf 7600923345159537033262) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577896691) (lf 1004413780731969604) (lf 16577896691) (lf 16577896691)) (node (lf 3359063) (lf 1098959680724336660) (lf 3359063) (lf 3359063))) (node (node (lf 2214797329) (lf 927825091356885016) (lf 2214797329) (lf 2214797329)) (node (lf 1089990970752647314) (lf 9150566947541339553850) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 140754200461528) (lf 765693303332175880) (lf 140754200461528) (lf 140754200461528)) (node (lf 119859854393379) (lf 7453367409167124955186) (lf 119859854393379) (lf 119859854393379))))) (node (node (node (node (lf 1138823) (lf 83565836787736) (lf 891820483057057848) (lf 1138823)) (node (lf 10847144912193109418018) (lf 7084387477402337886232) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1540278906820018198) (lf 1080969471202066496) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 16846119099) (lf 882798990016725000) (lf 16846119099) (lf 16846119099))) (node (node (lf 85771571798154) (lf 837765192699297838) (lf 9003002008747719229510) (lf 85771571798154)) (node (lf 65424767508519) (lf 7084387479601361141788) (lf 65424767508519) (lf 65424767508519)) (node (lf 193522637176864) (lf 14967046152) (lf 193522637176864) (lf 193522637176864)) (node (lf 1157563659344281792) (lf 8117234002149041668108) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 10537345173) (lf 117653516222531) (lf 10537345173) (lf 10537345173)) (node (lf 11953868501719538221060) (lf 105558753935404) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13429734148749317144620) (lf 134153237332006) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3277107) (lf 990873288056291348) (lf 3277107) (lf 3277107))) (node (node (lf 51129237020685) (lf 7896026197850478526480) (lf 51129237020685) (lf 51129237020685)) (node (lf 1810629) (lf 9298276001523035996206) (lf 1810629) (lf 1810629)) (node (lf 13724918087124272316500) (lf 122609103339594) (lf 13724918087124272316500) (lf 13724918087124272316500)) (node (lf 3342691) (lf 118760543928358) (lf 3342691) (lf 3342691)))) (node (node (node (lf 2617319431) (lf 1116999920173121560) (lf 115455700910136) (lf 2617319431)) (node (lf 128655344099466) (lf 8855337958876459368472) (lf 128655344099466) (lf 128655344099466)) (node (lf 119311441666201) (lf 1135017065582329928) (lf 119311441666201) (lf 119311441666201)) (node (lf 141304224719085) (lf 1062947375842476040) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 13892968591) (lf 878304194132918326) (lf 9003074072938827055186) (lf 13892968591)) (node (lf 3959840811) (lf 8855337961075482624028) (lf 3959840811) (lf 3959840811)) (node (lf 1925315) (lf 1004413776973873164) (lf 1925315) (lf 1925315)) (node (lf 3293449) (lf 7231889365801174908940) (lf 3293449) (lf 3293449))) (node (node (lf 14429642899) (lf 5756068777307456864272) (lf 14429642899) (lf 14429642899)) (node (lf 127007083520135) (lf 131948912214060) (lf 127007083520135) (lf 127007083520135)) (node (lf 7449731119) (lf 882810542271004722) (lf 7449731119) (lf 7449731119)) (node (lf 3178821) (lf 1062930883168108564) (lf 3178821) (lf 3178821))) (node (node (lf 990879889489035404) (lf 900799095949033488) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1504262753983447054) (lf 927841584434233398) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 16712130803) (lf 129756869156972) (lf 16712130803) (lf 16712130803)) (node (lf 3539313) (lf 118758664765482) (lf 3539313) (lf 3539313)))) (node (node (node (lf 9740205143287027277830) (lf 1116978477548462108) (lf 8117459212916736180292) (lf 9740205143287027277830)) (node (lf 1581231) (lf 9150666008041444212760) (lf 1581231) (lf 1581231)) (node (lf 12765696388745191374922) (lf 1080983764853276756) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 14093889000144529899582) (lf 1098986069003108360) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 1812111379) (lf 1080971125435793466) (lf 1812111379) (lf 1812111379)) (node (lf 8389091373) (lf 9150666010240467468316) (lf 8389091373) (lf 8389091373)) (node (lf 16577781959) (lf 81368088772628) (lf 16577781959) (lf 16577781959)) (node (lf 3326229) (lf 76972793724940) (lf 3326229) (lf 3326229))) (node (node (lf 119307280507029) (lf 6715317483540607893520) (lf 119307280507029) (lf 119307280507029)) (node (lf 1477220814650114056) (lf 819750795330633774) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1657395039200723052) (lf 14496030776) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3342667) (lf 9002920916466635718676) (lf 3342667) (lf 3342667))) (node (node (lf 1826971) (lf 7084252369413516525592) (lf 1826971) (lf 1826971)) (node (lf 63228026200147) (lf 7896071256936496496698) (lf 63228026200147) (lf 63228026200147)) (node (lf 13872528070710259515496) (lf 801717702841434120) (lf 13872528070710259515496) (lf 13872528070710259515496)) (node (lf 3506557) (lf 1062968270724628522) (lf 3506557) (lf 3506557)))) (node (node (node (lf 13624500363) (lf 5637505059) (lf 1062968272469459012) (lf 13624500363)) (node (lf 92487031319406406267060242) (lf 6862972507520915324956) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 51133398294557) (lf 105013292728328) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105473) (lf 14496366600) (lf 2105473) (lf 2105473))) (node (node (lf 1220629) (lf 1135014321366990912) (lf 1220629) (lf 1220629)) (node (lf 1581121) (lf 927841584031383596) (lf 1581121) (lf 1581121)) (node (lf 7315742763) (lf 1099000914557960212) (lf 7315742763) (lf 7315742763)) (node (lf 3260711) (lf 945832894541742092) (lf 3260711) (lf 3260711))) (node (node (lf 85232590957988797898440714) (lf 79170474704912) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 14698537163) (lf 9298023799943902789678) (lf 14698537163) (lf 14698537163)) (node (lf 16577880275) (lf 990899676335603775) (lf 16577880275) (lf 16577880275)) (node (lf 3359067) (lf 1062947375842476070) (lf 3359067) (lf 3359067))) (node (node (lf 270353) (lf 1134990677302935576) (lf 270353) (lf 270353)) (node (lf 51132995624981) (lf 9298276008120105762874) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389615707) (lf 891794094777597960) (lf 8389615707) (lf 8389615707)) (node (lf 107212047745040) (lf 882803390479368242) (lf 107212047745040) (lf 107212047745040))))) (node (node (node (node (lf 1597579) (lf 783709902542848024) (lf 990899676335603768) (lf 1597579)) (node (lf 32438747504683) (lf 8855274908481676066840) (lf 32438747504683) (lf 32438747504683)) (node (lf 135804250415315) (lf 9298122889031309770816) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727732084829) (lf 118758664650760) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 3154255887) (lf 927848737299611694) (lf 8117513259410799607882) (lf 3154255887)) (node (lf 104465887019158) (lf 8855274910680699322396) (lf 104465887019158) (lf 104465887019158)) (node (lf 876645) (lf 129757338238984) (lf 876645) (lf 876645)) (node (lf 3219847) (lf 801717702841647116) (lf 3219847) (lf 3219847))) (node (node (lf 1677910023) (lf 136352529055828) (lf 1677910023) (lf 1677910023)) (node (lf 13423386818) (lf 1116998268757737516) (lf 13423386818) (lf 13423386818)) (node (lf 139104396091627) (lf 122606955462698) (lf 139104396091627) (lf 139104396091627)) (node (lf 3506487) (lf 972870987932844052) (lf 3506487) (lf 3506487))) (node (node (lf 86322065875085) (lf 7084387473004291375120) (lf 86322065875085) (lf 86322065875085)) (node (lf 1810573) (lf 9297996782744185028662) (lf 1810573) (lf 1810573)) (node (lf 16712114419) (lf 1004423677276291154) (lf 16712114419) (lf 16712114419)) (node (lf 3309929) (lf 945866977925742630) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13355835527) (lf 107212853051420) (lf 14496366648) (lf 13355835527)) (node (lf 59926403964941) (lf 7896134288639582126104) (lf 59926403964941) (lf 59926403964941)) (node (lf 119311374549144) (lf 9298276015816687157320) (lf 119311374549144) (lf 119311374549144)) (node (lf 9445872513900345131228) (lf 111055640920072) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10035172900632860393480) (lf 107214598209590) (lf 129756868477032) (lf 10035172900632860393480)) (node (lf 102816351084699) (lf 8855364982673246896156) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852597349) (lf 122610043158540) (lf 7852597349) (lf 7852597349)) (node (lf 3244301) (lf 801717703244398604) (lf 3244301) (lf 3244301))) (node (node (lf 7896026202252887867526) (lf 6862873421732043227152) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 127008023044231) (lf 1117010363385823276) (lf 127008023044231) (lf 127008023044231)) (node (lf 16175194287) (lf 105015306682418) (lf 16175194287) (lf 16175194287)) (node (lf 3293509) (lf 7748515297854340235284) (lf 3293509) (lf 3293509))) (node (node (lf 221199) (lf 981863889644453904) (lf 221199) (lf 221199)) (node (lf 13893165199) (lf 981884780365381686) (lf 13893165199) (lf 13893165199)) (node (lf 16577880279) (lf 122610311299164) (lf 16577880279) (lf 16577880279)) (node (lf 3342709) (lf 1098971775351849002) (lf 3342709) (lf 3342709)))) (node (node (node (lf 2885787659) (lf 107214061027372) (lf 972888583340376132) (lf 2885787659)) (node (lf 1581201) (lf 819740897712635932) (lf 1581201) (lf 1581201)) (node (lf 121510733439179) (lf 1135039055815114836) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105567) (lf 1098987168514752520) (lf 2105567) (lf 2105567))) (node (node (lf 3422773267) (lf 900825483422752832) (lf 3422773267) (lf 3422773267)) (node (lf 8389140509) (lf 837765192095219756) (lf 8389140509) (lf 8389140509)) (node (lf 66527500755017) (lf 1004410478975811604) (lf 66527500755017) (lf 66527500755017)) (node (lf 3244315) (lf 7453367388276404027404) (lf 3244315) (lf 3244315))) (node (node (lf 972865490711134356) (lf 7600761199080276983824) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 119310502125765) (lf 7084387489496965791790) (lf 119310502125765) (lf 119310502125765)) (node (lf 1974511) (lf 12818645048) (lf 1974511) (lf 1974511)) (node (lf 3490127) (lf 9002956945263654748180) (lf 3490127) (lf 3490127))) (node (node (lf 1564815) (lf 8855139800492854706200) (lf 1564815) (lf 1564815)) (node (lf 63228026183699) (lf 900822185693216826) (lf 63228026183699) (lf 63228026183699)) (node (lf 13872528070710125199416) (lf 909804095508938760) (lf 13872528070710125199416) (lf 13872528070710125199416)) (node (lf 3473791) (lf 9003001993354556440618) (lf 3473791) (lf 3473791)))) (node (node (node (lf 24740152582155) (lf 119852807774252) (lf 9003002007648207601732) (lf 24740152582155)) (node (lf 12550824083) (lf 783712102706954268) (lf 12550824083) (lf 12550824083)) (node (lf 68725718556701) (lf 105014769303560) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658034801) (lf 1062970465587003400) (lf 8658034801) (lf 8658034801))) (node (node (lf 46731190542357) (lf 1080973874818842696) (lf 46731190542357) (lf 46731190542357)) (node (lf 140750441922720) (lf 1116992771199516716) (lf 140750441922720) (lf 140750441922720)) (node (lf 16040960235) (lf 12818251814) (lf 16040960235) (lf 16040960235)) (node (lf 3195179) (lf 1062968268711362572) (lf 3195179) (lf 3195179))) (node (node (lf 14698127515) (lf 1116971880478507024) (lf 14698127515) (lf 14698127515)) (node (lf 14698504331) (lf 927837186387722286) (lf 14698504331) (lf 14698504331)) (node (lf 16309182643) (lf 1062972120760156228) (lf 16309182643) (lf 16309182643)) (node (lf 3375457) (lf 14495973414) (lf 3375457) (lf 3375457))) (node (node (lf 12953329821) (lf 7379481339386699038744) (lf 12953329821) (lf 12953329821)) (node (lf 64327672045637) (lf 8043681241621995257920) (lf 64327672045637) (lf 64327672045637)) (node (lf 8255266907) (lf 990873288056143880) (lf 8255266907) (lf 8255266907)) (node (lf 878307490117713936) (lf 891810589734125618) (lf 878307490117713936) (lf 878307490117713936)))))) (node (node (node (node (node (lf 90117) (lf 981891930814890000) (lf 118759202029618) (lf 90117)) (node (lf 319523) (lf 6863008534118911098904) (lf 319523) (lf 319523)) (node (lf 12544200348022960848916) (lf 7896134310629814681664) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16980599019) (lf 115454224154632) (lf 16980599019) (lf 16980599019))) (node (node (lf 9887652990688889487364) (lf 136347495268387) (lf 972892981521170502) (lf 9887652990688889487364)) (node (lf 2007219) (lf 7084369465202851627036) (lf 2007219) (lf 2007219)) (node (lf 16980353181) (lf 107764957872136) (lf 16980353181) (lf 16980353181)) (node (lf 1056833) (lf 666609713215078412) (lf 1056833) (lf 1056833))) (node (node (lf 10182981046451145187346) (lf 113255335444515) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 680003) (lf 102260219002924) (lf 680003) (lf 680003)) (node (lf 16846250155) (lf 122609640030246) (lf 16846250155) (lf 16846250155)) (node (lf 3440943) (lf 1062926485121990668) (lf 3440943) (lf 3440943))) (node (node (lf 14698373275) (lf 9150368766067990708240) (lf 14698373275) (lf 14698373275)) (node (lf 1810635) (lf 1080959575597416494) (lf 1810635) (lf 1810635)) (node (lf 68727329415253) (lf 122610043633734) (lf 68727329415253) (lf 68727329415253)) (node (lf 3514795) (lf 891820483057057830) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630585349) (lf 900827138058944536) (lf 990900775847247928) (lf 4630585349)) (node (lf 102816082649227) (lf 864774696976515096) (lf 102816082649227) (lf 102816082649227)) (node (lf 135804116066455) (lf 9298239982621621616704) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389566573) (lf 882803388063301640) (lf 8389566573) (lf 8389566573))) (node (node (lf 9731956875) (lf 981891932828155950) (lf 118761349513298) (lf 9731956875)) (node (lf 66524816023607) (lf 864776895999770652) (lf 66524816023607) (lf 66524816023607)) (node (lf 876579) (lf 122604942049292) (lf 876579) (lf 876579)) (node (lf 3318163) (lf 945832893064986636) (lf 3318163) (lf 3318163))) (node (node (lf 5838659591) (lf 1135024766928781398) (lf 5838659591) (lf 5838659591)) (node (lf 98531217785703672605851654) (lf 1135017065582231596) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584211051) (lf 1004418177033715754) (lf 7584211051) (lf 7584211051)) (node (lf 3326269) (lf 882786895388934164) (lf 3326269) (lf 3326269))) (node (node (lf 121506840682637) (lf 7379562399781945344016) (lf 121506840682637) (lf 121506840682637)) (node (lf 1062970471896088716) (lf 8855301946572114755638) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 8121147507) (lf 1098993765584617535) (lf 8121147507) (lf 8121147507)) (node (lf 3309933) (lf 1062970465587003430) (lf 3309933) (lf 3309933)))) (node (node (node (lf 13745036271621) (lf 900827138327379996) (lf 1098999263142838328) (lf 13745036271621)) (node (lf 11142328850567594852366) (lf 1116976278525345816) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51133398278219) (lf 1135020364117213262) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153060609204256988) (lf 129749620293640) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 9731956877) (lf 1135014320695902262) (lf 9003074078436385194076) (lf 9731956877)) (node (lf 1126004372998078618) (lf 1080949679992766492) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1892455) (lf 1098983321835044876) (lf 1892455) (lf 1892455)) (node (lf 3457297) (lf 9002812825677532119052) (lf 3457297) (lf 3457297))) (node (node (lf 31337759285257) (lf 7895891089861657165840) (lf 31337759285257) (lf 31337759285257)) (node (lf 8486466157489704943750) (lf 1117024657037197356) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040714415) (lf 1099000916571226162) (lf 16040714415) (lf 16040714415)) (node (lf 3342663) (lf 9002893894868871446548) (lf 3342663) (lf 3342663))) (node (node (lf 1319063) (lf 9298140877041540218896) (lf 1319063) (lf 1319063)) (node (lf 1974473) (lf 9298140897932261146678) (lf 1974473) (lf 1974473)) (node (lf 9150697582724241866934) (lf 134153237332072) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 3506553) (lf 8707746001783609655338) (lf 3506553) (lf 3506553)))) (node (node (node (lf 9597722763) (lf 105557613084716) (lf 972892981386952772) (lf 9597722763)) (node (lf 1466419) (lf 85767544471580) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029609626) (lf 122605479125012) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056383) (lf 1062960569982205960) (lf 2056383) (lf 2056383))) (node (node (lf 14161191059) (lf 105558753935395) (lf 14161191059) (lf 14161191059)) (node (lf 516155) (lf 963865983540641836) (lf 516155) (lf 516155)) (node (lf 13282196226605860044900) (lf 122610043224084) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3440927) (lf 8707745985290935238668) (lf 3440927) (lf 3440927))) (node (node (lf 1946378259) (lf 9150287701274697891856) (lf 1946378259) (lf 1946378259)) (node (lf 58829979639883) (lf 9150422825756193669166) (lf 58829979639883) (lf 58829979639883)) (node (lf 7852679251) (lf 134155384815672) (lf 7852679251) (lf 7852679251)) (node (lf 3293523) (lf 990873288862040084) (lf 3293523) (lf 3293523))) (node (node (lf 2214830097) (lf 837753097467297816) (lf 2214830097) (lf 2214830097)) (node (lf 1089990970954113218) (lf 1080966172667183162) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1153058410315284696) (lf 1062926485121237000) (lf 1153058410315284696) (lf 1153058410315284696)) (node (lf 107215269134371) (lf 1062947375842525234) (lf 107215269134371) (lf 107215269134371))))) (node (node (node (node (lf 155655) (lf 702645107102547992) (lf 1062947375842918450) (lf 155655)) (node (lf 56628003266567) (lf 8043600154838469885976) (lf 56628003266567) (lf 56628003266567)) (node (lf 65426781003847) (lf 9298086860234290741312) (lf 65426781003847) (lf 65426781003847)) (node (lf 16846315707) (lf 134148203528200) (lf 16846315707) (lf 16846315707))) (node (node (lf 9731940491) (lf 138551552344108) (lf 1062968272603676742) (lf 9731940491)) (node (lf 1499191) (lf 8855256896282189807644) (lf 1499191) (lf 1499191)) (node (lf 1827023) (lf 122609103093768) (lf 1827023) (lf 1827023)) (node (lf 17249018097) (lf 7453151215494289850380) (lf 17249018097) (lf 17249018097))) (node (node (lf 86321931657363) (lf 1080977173353726030) (lf 86321931657363) (lf 86321931657363)) (node (lf 1728707) (lf 1135009369000722476) (lf 1728707) (lf 1728707)) (node (lf 62129722662957) (lf 14966128678) (lf 62129722662957) (lf 62129722662957)) (node (lf 3162419) (lf 882786895388786708) (lf 3162419) (lf 3162419))) (node (node (lf 51129237069837) (lf 7379517363785671557136) (lf 51129237069837) (lf 51129237069837)) (node (lf 15906611403) (lf 9298140893534214635566) (lf 15906611403) (lf 15906611403)) (node (lf 112434676557187077582389332) (lf 118760813355082) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3228003) (lf 107759119400998) (lf 3228003) (lf 3228003)))) (node (node (node (lf 1105927) (lf 963877532842246168) (lf 118760812396600) (lf 1105927)) (node (lf 102266259726474) (lf 9298023787849274884120) (lf 102266259726474) (lf 102266259726474)) (node (lf 9076798002144061472918) (lf 981894675970031688) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139105067245805) (lf 118759201587208) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 13892706443) (lf 1135002771931029550) (lf 9003002015344788996178) (lf 13892706443)) (node (lf 1405189058732695606) (lf 9150449837458353291292) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1990887) (lf 882810539720867852) (lf 1990887) (lf 1990887)) (node (lf 3211529) (lf 1062926485121449996) (lf 3211529) (lf 3211529))) (node (node (lf 12282175639) (lf 1117024662070427760) (lf 12282175639) (lf 12282175639)) (node (lf 113812943986823) (lf 1135020364117164076) (lf 113812943986823) (lf 113812943986823)) (node (lf 7449960527) (lf 122606955855914) (lf 7449960527) (lf 7449960527)) (node (lf 3506497) (lf 118757188370452) (lf 3506497) (lf 3506497))) (node (node (lf 990879889489084564) (lf 8855301925681393827856) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 61028197556239) (lf 8855337975369133785142) (lf 61028197556239) (lf 61028197556239)) (node (lf 7986896983) (lf 122610312216668) (lf 7986896983) (lf 7986896983)) (node (lf 3457393) (lf 9002812842170206535722) (lf 3457393) (lf 3457393)))) (node (node (node (lf 79791760533807327459983364) (lf 981891931620196380) (lf 7453376426261984362564) (lf 79791760533807327459983364)) (node (lf 16040452267) (lf 8855419023669752184856) (lf 16040452267) (lf 16040452267)) (node (lf 67626072694859) (lf 981902372551442516) (lf 67626072694859) (lf 67626072694859)) (node (lf 1007735) (lf 118760409694216) (lf 1007735) (lf 1007735))) (node (node (lf 1319057) (lf 107214866645050) (lf 1319057) (lf 1319057)) (node (lf 4362559517) (lf 8855419025868775440412) (lf 4362559517) (lf 4362559517)) (node (lf 7449927719) (lf 860280997248581652) (lf 7449927719) (lf 7449927719)) (node (lf 3195157) (lf 945832893065134092) (lf 3195157) (lf 3195157))) (node (node (lf 10330428896601853558792) (lf 9297843639466133225488) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 57729259986953) (lf 7084369475098456277038) (lf 57729259986953) (lf 57729259986953)) (node (lf 70926084186217) (lf 122609103093816) (lf 70926084186217) (lf 70926084186217)) (node (lf 3195211) (lf 8707754996888236507156) (lf 3195211) (lf 3195211))) (node (node (lf 1269911) (lf 702645107706527768) (lf 1269911) (lf 1269911)) (node (lf 1728595) (lf 7379562422871689527354) (lf 1728595) (lf 1728595)) (node (lf 70926621122665) (lf 666609712007053320) (lf 70926621122665) (lf 70926621122665)) (node (lf 3244411) (lf 8117513241818613563434) (lf 3244411) (lf 3244411)))) (node (node (node (lf 11476787339) (lf 109964249595948) (lf 9002956971651933814852) (lf 11476787339)) (node (lf 11289920815357227327522) (lf 1116978477548273692) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 8389369947) (lf 14966128703) (lf 8389369947) (lf 8389369947)) (node (lf 1958111) (lf 1062964968028782600) (lf 1958111) (lf 1958111))) (node (node (lf 14161240211) (lf 1080969471201927232) (lf 14161240211) (lf 14161240211)) (node (lf 1564859) (lf 837769590141796396) (lf 1564859) (lf 1564859)) (node (lf 13282196226605860028488) (lf 1062954525352886292) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3162407) (lf 909804097522712588) (lf 3162407) (lf 3162407))) (node (node (lf 3959644179) (lf 837748699420786704) (lf 3959644179) (lf 3959644179)) (node (lf 12175328513094792527882) (lf 864786791604420654) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846332147) (lf 945863686705791044) (lf 16846332147) (lf 16846332147)) (node (lf 3408215) (lf 93462246801446) (lf 3408215) (lf 3408215))) (node (node (lf 4362346521) (lf 83568521216024) (lf 4362346521) (lf 4362346521)) (node (lf 8929206034056095482002) (lf 9298140900131284402234) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2056315) (lf 801722100888010760) (lf 2056315) (lf 2056315)) (node (lf 136352529055779) (lf 7748515314347014651954) (lf 136352529055779) (lf 136352529055779))))) (node (node (node (node (lf 1204359) (lf 83567380365336) (lf 909834881834975288) (lf 1204359)) (node (lf 10847144907794593103878) (lf 7600896311467144855576) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1540295949585891350) (lf 1116998268757901376) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 9298289549712696230074) (lf 891806189405683720) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1171471) (lf 878304193596047406) (lf 1062958370959196230) (lf 1171471)) (node (lf 93696104730989123407855638) (lf 7379535384781250838556) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 193522637176864) (lf 122610311200776) (lf 193522637176864) (lf 193522637176864)) (node (lf 3162371) (lf 666609717644263436) (lf 3162371) (lf 3162371))) (node (node (lf 85772108734610) (lf 117660831105108) (lf 85772108734610) (lf 85772108734610)) (node (lf 11953940559313576148996) (lf 963875879145439276) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13429788193594314407980) (lf 134155384815654) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3326259) (lf 1062930883167961108) (lf 3326259) (lf 3326259))) (node (node (lf 6241361941) (lf 8855256889685120040976) (lf 6241361941) (lf 6241361941)) (node (lf 1941701) (lf 7084387493895012302902) (lf 1941701) (lf 1941701)) (node (lf 13724936101522781798484) (lf 1099000918181838922) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 3178857) (lf 990900775847247910) (lf 3178857) (lf 3178857)))) (node (node (node (lf 4764803079) (lf 1135014318682636312) (lf 1062964968028782648) (lf 4764803079)) (node (lf 1053944579064422538) (lf 9150485864056349065240) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 136903762043033) (lf 9150566955237920948296) (lf 136903762043033) (lf 136903762043033)) (node (lf 141304224719069) (lf 1098976173398310920) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1187857) (lf 878307492667850806) (lf 120960775422044) (lf 1187857)) (node (lf 8254873643) (lf 9150485866255372320796) (lf 8254873643) (lf 8254873643)) (node (lf 1990851) (lf 945860934504169484) (lf 1990851) (lf 1990851)) (node (lf 3326217) (lf 972870987395973132) (lf 3326217) (lf 3326217))) (node (node (lf 12282159239) (lf 684626311150501904) (lf 12282159239) (lf 12282159239)) (node (lf 127008023109831) (lf 136347495596076) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194347) (lf 1004413779524010034) (lf 16175194347) (lf 16175194347)) (node (lf 3195205) (lf 1098959680723943444) (lf 3195205) (lf 3195205))) (node (node (lf 270359) (lf 9150485859658302554128) (lf 270359) (lf 270359)) (node (lf 13893198023) (lf 9150512902146787754038) (lf 13893198023) (lf 13893198023)) (node (lf 16712130791) (lf 129757339123820) (lf 16712130791) (lf 16712130791)) (node (lf 3178869) (lf 990885382684344362) (lf 3178869) (lf 3178869)))) (node (node (node (lf 9740205143287027277828) (lf 1116999920441557020) (lf 8707755023276515573828) (lf 9740205143287027277828)) (node (lf 1433745) (lf 9298239960631389061144) (lf 1433745) (lf 1433745)) (node (lf 12765561280206010400794) (lf 1117012562409111636) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 2105595) (lf 118760543928328) (lf 2105595) (lf 2105595))) (node (node (lf 3422724115) (lf 1116999922454822970) (lf 3422724115) (lf 3422724115)) (node (lf 8389091357) (lf 9298239962830412316700) (lf 8389091357) (lf 8389091357)) (node (lf 135255904018630) (lf 105013293023252) (lf 135255904018630) (lf 135255904018630)) (node (lf 3424537) (lf 1062926485121597452) (lf 3424537) (lf 3424537))) (node (node (lf 119307817394325) (lf 6862891436130552741904) (lf 119307817394325) (lf 119307817394325)) (node (lf 1477237857281687560) (lf 8855256906177794457646) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 1657395039200723048) (lf 14497079352) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3359055) (lf 972892978165727252) (lf 3359055) (lf 3359055))) (node (node (lf 1237135) (lf 7379400274593406222360) (lf 1237135) (lf 1237135)) (node (lf 63228026216531) (lf 8855301948771138011194) (lf 63228026216531) (lf 63228026216531)) (node (lf 13872528070710259515448) (lf 76969572139016) (lf 13872528070710259515448) (lf 13872528070710259515448)) (node (lf 3359103) (lf 1098997067743658026) (lf 3359103) (lf 3359103)))) (node (node (node (lf 7453250302387237781643) (lf 5637693484) (lf 1098997069488488516) (lf 7453250302387237781643)) (node (lf 12550856883) (lf 7084333436405832597532) (lf 12550856883) (lf 12550856883)) (node (lf 8389369941) (lf 122605478772744) (lf 8389369941) (lf 8389369941)) (node (lf 8658067577) (lf 129756868476936) (lf 8658067577) (lf 8658067577))) (node (node (lf 15944596496403) (lf 927851487487967304) (lf 15944596496403) (lf 15944596496403)) (node (lf 4362543137) (lf 100061195714604) (lf 4362543137) (lf 4362543137)) (node (lf 7449960523) (lf 105014769303590) (lf 7449960523) (lf 7449960523)) (node (lf 3309863) (lf 9002956940865608237068) (lf 3309863) (lf 3309863))) (node (node (lf 10537361555) (lf 963849490866208784) (lf 10537361555) (lf 10537361555)) (node (lf 15772278987) (lf 900815588623450158) (lf 15772278987) (lf 15772278987)) (node (lf 16577880243) (lf 1004423676336767044) (lf 16577880243) (lf 16577880243)) (node (lf 3391835) (lf 1098976173398310950) (lf 3391835) (lf 3391835))) (node (node (lf 532513) (lf 6715398552731947221016) (lf 532513) (lf 532513)) (node (lf 64327135158341) (lf 7600959383852160712768) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389615675) (lf 909808493555515400) (lf 8389615675) (lf 8389615675)) (node (lf 878297594512916496) (lf 8707746006181656166450) (lf 878297594512916496) (lf 878297594512916496))))) (node (node (node (node (lf 1597587) (lf 878297595049787416) (lf 107759119401016) (lf 1597587)) (node (lf 32438747488267) (lf 9150422813661565763608) (lf 32438747488267) (lf 32438747488267)) (node (lf 119311441748119) (lf 8855419045659984740416) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727732019293) (lf 990885382684229640) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 5301739535) (lf 95663149137955) (lf 118760812642378) (lf 5301739535)) (node (lf 135252682399922) (lf 9150422815860589019164) (lf 135252682399922) (lf 135252682399922)) (node (lf 942181) (lf 134153237331976) (lf 942181) (lf 942181)) (node (lf 3227907) (lf 76969572352012) (lf 3227907) (lf 3227907))) (node (node (lf 3691192343) (lf 138551552344148) (lf 3691192343) (lf 3691192343)) (node (lf 1630279) (lf 1135012667535654956) (lf 1630279) (lf 1630279)) (node (lf 16980484331) (lf 882810541734133802) (lf 16980484331) (lf 16980484331)) (node (lf 3522871) (lf 8117333085738890510356) (lf 3522871) (lf 3522871))) (node (node (lf 121506572230805) (lf 837748701165731856) (lf 121506572230805) (lf 121506572230805)) (node (lf 1941645) (lf 7379562420672666271798) (lf 1941645) (lf 1941645)) (node (lf 16980549875) (lf 115461539561554) (lf 16980549875) (lf 16980549875)) (node (lf 3342697) (lf 1062964968028782630) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13355901063) (lf 878297595318222876) (lf 129756868476984) (lf 13355901063)) (node (lf 7315234829) (lf 9150512885654113337368) (lf 7315234829) (lf 7315234829)) (node (lf 136354006220952) (lf 963883575726997582) (lf 136354006220952) (lf 136354006220952)) (node (lf 1153060609606975724) (lf 115454224302088) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1224988445433233416) (lf 963877534855512118) (lf 134154915053672) (lf 1224988445433233416)) (node (lf 138001260109995) (lf 9150512887853136592924) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047258181) (lf 1004423672578670604) (lf 7047258181) (lf 7047258181)) (node (lf 3293453) (lf 7231925394598193938444) (lf 3293453) (lf 3293453))) (node (node (lf 1253401) (lf 7084234350616960499728) (lf 1253401) (lf 1253401)) (node (lf 8486466157489772093634) (lf 1135024762163740716) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040943823) (lf 122607492726834) (lf 16040943823) (lf 16040943823)) (node (lf 3342661) (lf 972885281584218132) (lf 3342661) (lf 3342661))) (node (node (lf 188431) (lf 1080943082922999824) (lf 188431) (lf 188431)) (node (lf 8781650092016033906830) (lf 1080963973643927606) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880247) (lf 1062972122370768988) (lf 16577880247) (lf 16577880247)) (node (lf 3252619) (lf 7305793452179133595690) (lf 3252619) (lf 3252619)))) (node (node (node (lf 5033271307) (lf 100060054863916) (lf 8117477227315245695044) (lf 5033271307)) (node (lf 1974465) (lf 837755296490553372) (lf 1974465) (lf 1974465)) (node (lf 138003542139091) (lf 1135043453861691476) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105535) (lf 945866977925742600) (lf 2105535) (lf 2105535))) (node (node (lf 5570256915) (lf 900827140743299136) (lf 5570256915) (lf 5570256915)) (node (lf 8388976669) (lf 864786790262095916) (lf 8388976669) (lf 8388976669)) (node (lf 66528037642341) (lf 1004413777510744084) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391773) (lf 7748515293456293724172) (lf 3391773) (lf 3391773))) (node (node (lf 118757524684948) (lf 702640712344371216) (lf 118757524684948) (lf 118757524684948)) (node (lf 14564270279) (lf 7379535394676855488558) (lf 14564270279) (lf 14564270279)) (node (lf 17248952557) (lf 14966128696) (lf 17248952557) (lf 17248952557)) (node (lf 3539279) (lf 990910675210174484) (lf 3539279) (lf 3539279))) (node (node (lf 1826959) (lf 9150287705672744402968) (lf 1826959) (lf 1826959)) (node (lf 102158438002440724053245970) (lf 8855337977568157040698) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 136905775554777) (lf 945832893064773640) (lf 136905775554777) (lf 136905775554777)) (node (lf 3506559) (lf 1062942977796407338) (lf 3506559) (lf 3506559)))) (node (node (node (lf 15944059559941) (lf 119859854393388) (lf 1062957271447568452) (lf 15944059559941)) (node (lf 16308986035) (lf 8855220867485170778140) (lf 16308986035) (lf 16308986035)) (node (lf 12839492372788973043740) (lf 105015306240008) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1056889) (lf 1098999263142838280) (lf 1056889) (lf 1056889))) (node (node (lf 46730922074117) (lf 1117002666804314147) (lf 46730922074117) (lf 46730922074117)) (node (lf 1597507) (lf 1135007169977434156) (lf 1597507) (lf 1597507)) (node (lf 16846266603) (lf 14965735462) (lf 16846266603) (lf 16846266603)) (node (lf 3244331) (lf 1098997065730392076) (lf 3244331) (lf 3244331))) (node (node (lf 12550627475) (lf 1134986279256424464) (lf 12550627475) (lf 12550627475)) (node (lf 15772246155) (lf 9150512897748741242926) (lf 15772246155) (lf 15772246155)) (node (lf 9224480056519836713138) (lf 1098986074036666436) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3408225) (lf 120952453529638) (lf 3408225) (lf 3408225))) (node (node (lf 10805780625) (lf 783709903683698712) (lf 10805780625) (lf 10805780625)) (node (lf 51132995510293) (lf 8855337980866691924032) (lf 51132995510293) (lf 51132995510293)) (node (lf 8255266875) (lf 81370839941128) (lf 8255266875) (lf 8255266875)) (node (lf 900827137522073616) (lf 8707755013380910923826) (lf 900827137522073616) (lf 900827137522073616)))))) (node (node (node (node (node (lf 155653) (lf 1080971122617221136) (lf 1062968271261499442) (lf 155653)) (node (lf 352291) (lf 7379517368183718068248) (lf 352291) (lf 352291)) (node (lf 12544308438262509879316) (lf 8043708263219759530048) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16980599003) (lf 14495825928) (lf 16980599003) (lf 16980599003))) (node (node (lf 9887652997286160605194) (lf 136352529055788) (lf 8117513257211776352326) (lf 9887652997286160605194)) (node (lf 16443138197) (lf 7379517370382741323804) (lf 16443138197) (lf 16443138197)) (node (lf 138553297944732) (lf 122608700391432) (lf 138553297944732) (lf 138553297944732)) (node (lf 17249050873) (lf 666609714423037964) (lf 17249050873) (lf 17249050873))) (node (node (lf 10182981044251920580612) (lf 113262784577614) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1614019) (lf 963872580610506796) (lf 1614019) (lf 1614019)) (node (lf 15772246187) (lf 14967046182) (lf 15772246187) (lf 15772246187)) (node (lf 3457327) (lf 1098955282677825548) (lf 3457327) (lf 3457327))) (node (node (lf 8043618171440365453450) (lf 9297942718657935556624) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1941707) (lf 1116988373153251374) (lf 1941707) (lf 1941707)) (node (lf 68727597867109) (lf 122608834904134) (lf 68727597867109) (lf 68727597867109)) (node (lf 3539297) (lf 909834881834975270) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1409392645) (lf 927848735823216664) (lf 108858631045176) (lf 1409392645)) (node (lf 129205167055019) (lf 8043645190834743672856) (lf 129205167055019) (lf 129205167055019)) (node (lf 9076798002144061571270) (lf 9298276011418640646208) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389566557) (lf 891810587452260360) (lf 8389566557) (lf 8389566557))) (node (node (lf 9731956871) (lf 1080971124630487086) (lf 1062968273408983122) (lf 9731956871)) (node (lf 66524279136281) (lf 7896071240443822080028) (lf 66524279136281) (lf 66524279136281)) (node (lf 942115) (lf 1004400582834143244) (lf 942115) (lf 942115)) (node (lf 3326211) (lf 118756651352076) (lf 3326211) (lf 3326211))) (node (node (lf 5838921751) (lf 1080983770423492698) (lf 5838921751) (lf 5838921751)) (node (lf 98531217821732469624815622) (lf 113255335444524) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584211047) (lf 118760074985514) (lf 7584211047) (lf 7584211047)) (node (lf 3350935) (lf 891794094777892884) (lf 3350935) (lf 3350935))) (node (node (lf 121506572181645) (lf 7600923328666862616592) (lf 121506572181645) (lf 121506572181645)) (node (lf 1695823) (lf 9298023804341949300790) (lf 1695823) (lf 1695823)) (node (lf 8121147495) (lf 1098993770618060882) (lf 8121147495) (lf 8121147495)) (node (lf 3342701) (lf 1098999263142838310) (lf 3342701) (lf 3342701)))) (node (node (node (lf 40133315338245) (lf 927848736091652124) (lf 129749620686904) (lf 40133315338245)) (node (lf 11142328850567594819598) (lf 1134990677303263256) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51133398278171) (lf 9298140911126400680014) (lf 51133398278171) (lf 51133398278171)) (node (lf 1056891) (lf 134148203675656) (lf 1056891) (lf 1056891))) (node (node (lf 1187983) (lf 878307492936286266) (lf 1099008059235991656) (lf 1187983)) (node (lf 1126004372998013082) (lf 1116978477548601372) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7986815079) (lf 1099000914021089292) (lf 7986815079) (lf 7986815079)) (node (lf 3490065) (lf 882782497342423052) (lf 3490065) (lf 3490065))) (node (node (lf 31338296188937) (lf 8043465042451602014224) (lf 31338296188937) (lf 31338296188937)) (node (lf 1646665) (lf 1135039055815114796) (lf 1646665) (lf 1646665)) (node (lf 8855513644349823500462) (lf 107756703440952) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3424585) (lf 7453376399873705295892) (lf 3424585) (lf 3424585))) (node (node (lf 1319055) (lf 9150666003643397701648) (lf 1319055) (lf 1319055)) (node (lf 1646737) (lf 9150666024534118629430) (lf 1646737) (lf 1646737)) (node (lf 2039929) (lf 134155384815720) (lf 2039929) (lf 2039929)) (node (lf 3539321) (lf 891806191687614506) (lf 3539321) (lf 3539321)))) (node (node (node (lf 10403029131) (lf 107215269134380) (lf 8117513256112264724548) (lf 10403029131)) (node (lf 32439284424723) (lf 963856087935975452) (lf 32439284424723) (lf 32439284424723)) (node (lf 9224371956382669815962) (lf 122609103093823) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023663) (lf 118761349333000) (lf 2023663) (lf 2023663))) (node (node (lf 12013723795) (lf 107215269298240) (lf 12013723795) (lf 12013723795)) (node (lf 516151) (lf 1080959575597105196) (lf 516151) (lf 516151)) (node (lf 13282160193960349040712) (lf 1004423673115541524) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3473695) (lf 9002893890470824935436) (lf 3473695) (lf 3473695))) (node (node (lf 1946378251) (lf 9297861653864642740240) (lf 1946378251) (lf 1946378251)) (node (lf 50033081278475) (lf 9297996778346138517550) (lf 50033081278475) (lf 50033081278475)) (node (lf 7852679219) (lf 891820491177246788) (lf 7852679219) (lf 7852679219)) (node (lf 3391829) (lf 9003001981259928535060) (lf 3391829) (lf 3391829))) (node (node (lf 4362346525) (lf 864774695634173976) (lf 4362346525) (lf 4362346525)) (node (lf 981902380672499858) (lf 1116994970223018042) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 136905708437720) (lf 1098955282677071880) (lf 136905708437720) (lf 136905708437720)) (node (lf 13086916643) (lf 1098976173398360114) (lf 13086916643) (lf 13086916643))))) (node (node (node (node (lf 155659) (lf 702645109250031640) (lf 1098976173398753330) (lf 155659)) (node (lf 56628540137479) (lf 8855256894083166552088) (lf 56628540137479) (lf 56628540137479)) (node (lf 47834326425623) (lf 963875879145603136) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846250203) (lf 801734195516096520) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537246859) (lf 878301994572759086) (lf 1098997069622706246) (lf 10537246859)) (node (lf 31339772796967) (lf 9150404801462079504412) (lf 31339772796967) (lf 31339772796967)) (node (lf 23623368796) (lf 122609640030216) (lf 23623368796) (lf 23623368796)) (node (lf 17249018049) (lf 7748299120674179547148) (lf 17249018049) (lf 17249018049))) (node (node (lf 10268876947) (lf 1117005970372755534) (lf 10268876947) (lf 10268876947)) (node (lf 1613893) (lf 900825483422728236) (lf 1613893) (lf 1613893)) (node (lf 68727060930605) (lf 129755190755366) (lf 68727060930605) (lf 68727060930605)) (node (lf 3195187) (lf 909808493555662868) (lf 3195187) (lf 3195187))) (node (node (lf 51129505521677) (lf 7600878292670588829712) (lf 51129505521677) (lf 51129505521677)) (node (lf 14832722061) (lf 9150666020136072118318) (lf 14832722061) (lf 14832722061)) (node (lf 13724936103172250681444) (lf 122610043666506) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3260771) (lf 1062957271447273510) (lf 3260771) (lf 3260771)))) (node (node (node (lf 1006706695) (lf 981891931351760920) (lf 118761349333048) (lf 1006706695)) (node (lf 128655344124075) (lf 900803493995544600) (lf 128655344124075) (lf 128655344124075)) (node (lf 9076798001593970114710) (lf 1080973869248577608) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067245789) (lf 990889780730806280) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 11745222791) (lf 1135014320159031342) (lf 1062964968028962898) (lf 11745222791)) (node (lf 1405189058262908952) (lf 9298023790048298139676) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1892547) (lf 1004410478438940684) (lf 1892547) (lf 1892547)) (node (lf 3227913) (lf 1098955282677284876) (lf 3227913) (lf 3227913))) (node (node (lf 14429659287) (lf 1135039060579942512) (lf 14429659287) (lf 14429659287)) (node (lf 127008023060679) (lf 117653516222508) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449960495) (lf 1099000916034355242) (lf 7449960495) (lf 7449960495)) (node (lf 3522881) (lf 990873288056438804) (lf 3522881) (lf 3522881))) (node (node (lf 990879889489084556) (lf 9150449830861283524624) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1504245711217672206) (lf 9150485880549023481910) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 7986896951) (lf 14497079400) (lf 7986896951) (lf 7986896951)) (node (lf 3482023) (lf 882798990016839722) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9740205138888510980100) (lf 1080971123422527516) (lf 7748524331441874059332) (lf 9740205138888510980100)) (node (lf 16040452239) (lf 9150566928849641881624) (lf 16040452239) (lf 16040452239)) (node (lf 50033349713947) (lf 1080981565829988436) (lf 50033349713947) (lf 50033349713947)) (node (lf 1007727) (lf 990899676335603720) (lf 1007727) (lf 1007727))) (node (node (lf 1204243) (lf 963877535123947578) (lf 1204243) (lf 1204243)) (node (lf 8389140539) (lf 9150566931048665137180) (lf 8389140539) (lf 8389140539)) (node (lf 6912794663) (lf 1004396185324437524) (lf 6912794663) (lf 6912794663)) (node (lf 3277077) (lf 118756651499532) (lf 3277077) (lf 3277077))) (node (node (lf 10330428900450345598984) (lf 702640709660016656) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 57729259970569) (lf 7379517380278345973806) (lf 57729259970569) (lf 57729259970569)) (node (lf 13577380161132323242088) (lf 115461539381304) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3244363) (lf 9002902902068126203924) (lf 3244363) (lf 3244363))) (node (node (lf 1269903) (lf 6420169582758764707864) (lf 1269903) (lf 1269903)) (node (lf 50033618231379) (lf 7600923351756606799930) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528306077753) (lf 76968364179464) (lf 66528306077753) (lf 66528306077753)) (node (lf 3391869) (lf 990910676686569514) (lf 3391869) (lf 3391869)))) (node (node (node (lf 11476885643) (lf 113254932701228) (lf 990910678431400004) (lf 11476885643)) (node (lf 11289920813158002606098) (lf 1134992876326191132) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 6241869853) (lf 105012755791880) (lf 6241869853) (lf 6241869853)) (node (lf 1958079) (lf 1098993765584617480) (lf 1958079) (lf 1958079))) (node (node (lf 14161436819) (lf 1080971125838446656) (lf 14161436819) (lf 14161436819)) (node (lf 1564855) (lf 864791188308672556) (lf 1564855) (lf 1564855)) (node (lf 1925227) (lf 1062972117538930708) (lf 1925227) (lf 1925227)) (node (lf 3211559) (lf 9002920912068589207564) (lf 3211559) (lf 3211559))) (node (node (lf 6107127827) (lf 864770297587662864) (lf 6107127827) (lf 6107127827)) (node (lf 12175328519691862294538) (lf 8855301942174068244526) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16443662547) (lf 1004418178778546244) (lf 16443662547) (lf 16443662547)) (node (lf 3424599) (lf 891806189405683750) (lf 3424599) (lf 3424599))) (node (node (lf 270361) (lf 1080947480969183256) (lf 270361) (lf 270361)) (node (lf 51132995625029) (lf 9150666026733141884986) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389615731) (lf 81367618715656) (lf 8389615731) (lf 8389615731)) (node (lf 878285499884830736) (lf 972885283597484082) (lf 878285499884830736) (lf 878285499884830736))))) (node (node (node (node (lf 1597575) (lf 107212584615960) (lf 945863679390810168) (lf 1597575)) (node (lf 10847144912192639614982) (lf 837753099212242968) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1540295949585793046) (lf 1135012667535818816) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 2072701) (lf 909820588183601160) (lf 2072701) (lf 2072701))) (node (node (lf 1140973579) (lf 878307492130979886) (lf 1098987168515031110) (lf 1140973579)) (node (lf 93696104730989123407757334) (lf 7600896313666168111132) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 23623368736) (lf 14966128648) (lf 23623368736) (lf 23623368736)) (node (lf 3187075) (lf 8707529812508821061644) (lf 3187075) (lf 3187075))) (node (node (lf 1237015) (lf 119859854393428) (lf 1237015) (lf 1237015)) (node (lf 97926681115941660810297348) (lf 981890277923356716) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13429788191944845590572) (lf 93462716678186) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3359031) (lf 1098959680723795988) (lf 3359031) (lf 3359031))) (node (node (lf 6241361933) (lf 9150404794865009737744) (lf 6241361933) (lf 6241361933)) (node (lf 1613965) (lf 8855274924974350483510) (lf 1613965) (lf 1613965)) (node (lf 13724936103172250566740) (lf 118761350226002) (lf 13724936103172250566740) (lf 13724936103172250566740)) (node (lf 3211625) (lf 108858631045158) (lf 3211625) (lf 3211625)))) (node (node (node (lf 4764917767) (lf 85764860043292) (lf 1098993765584617528) (lf 4764917767)) (node (lf 3020251149) (lf 9298059816646293913624) (lf 3020251149) (lf 3020251149)) (node (lf 136903761928345) (lf 9150666034429723279432) (lf 136903761928345) (lf 136903761928345)) (node (lf 141304224653533) (lf 107756703383560) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 9346855575561) (lf 900827140072210486) (lf 1062970472834891868) (lf 9346855575561)) (node (lf 32439015923739) (lf 9298059818845317169180) (lf 32439015923739) (lf 32439015923739)) (node (lf 133056612319426) (lf 1004418175020449804) (lf 133056612319426) (lf 133056612319426)) (node (lf 3178765) (lf 765688909446594572) (lf 3178765) (lf 3178765))) (node (node (lf 14429642887) (lf 6420151563962208682000) (lf 14429642887) (lf 14429642887)) (node (lf 118211393151111) (lf 138546787287084) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175194343) (lf 118760075051058) (lf 16175194343) (lf 16175194343)) (node (lf 3227973) (lf 7305793440084505690132) (lf 3227973) (lf 3227973))) (node (node (lf 270351) (lf 9298059812248247402512) (lf 270351) (lf 270351)) (node (lf 13893197967) (lf 9298086854736732602422) (lf 13893197967) (lf 13893197967)) (node (lf 16712130775) (lf 134154915668084) (lf 16712130775) (lf 16712130775)) (node (lf 3277173) (lf 93465468141610) (lf 3277173) (lf 3277173)))) (node (node (node (lf 1138699) (lf 1135014318951071772) (lf 9002902928456405270596) (lf 1138699)) (node (lf 1974447) (lf 9298275989428408090648) (lf 1974447) (lf 1974447)) (node (lf 12765696388745191374874) (lf 1135026961187029076) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2105591) (lf 990900775847247880) (lf 2105591) (lf 2105591))) (node (node (lf 5570207763) (lf 1135014320964337722) (lf 5570207763) (lf 5570207763)) (node (lf 4362444829) (lf 9298275991627431346204) (lf 4362444829) (lf 4362444829)) (node (lf 66528037642343) (lf 122605479067668) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490073) (lf 1098955282677432332) (lf 3490073) (lf 3490073))) (node (node (lf 87971199107220) (lf 7084252365015470014480) (lf 87971199107220) (lf 87971199107220)) (node (lf 1477237857281671176) (lf 9150404811357684154414) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 1657395039200706664) (lf 14967046200) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3440975) (lf 8117513229723985657876) (lf 3440975) (lf 3440975))) (node (node (lf 1564823) (lf 702645110390882328) (lf 1564823) (lf 1564823)) (node (lf 50033618214931) (lf 9150449853951027707962) (lf 50033618214931) (lf 50033618214931)) (node (lf 13872496543863466164280) (lf 882782497342062600) (lf 13872496543863466164280) (lf 13872496543863466164280)) (node (lf 3383707) (lf 990885383489945642) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1155085) (lf 13086916652) (lf 990899677141106756) (lf 1155085)) (node (lf 12282388627) (lf 7379481341585722294300) (lf 12282388627) (lf 12282388627)) (node (lf 6241820701) (lf 12818104328) (lf 6241820701) (lf 6241820701)) (node (lf 8658067569) (lf 134154915053576) (lf 8658067569) (lf 8658067569))) (node (node (lf 46730922074131) (lf 109964249694280) (lf 46730922074131) (lf 46730922074131)) (node (lf 8657575993) (lf 963870381587218476) (lf 8657575993) (lf 8657575993)) (node (lf 8255266891) (lf 105015306240038) (lf 8255266891) (lf 8255266891)) (node (lf 3326247) (lf 990910674673303564) (lf 3326247) (lf 3326247))) (node (node (lf 10537361547) (lf 981863889644126224) (lf 10537361547) (lf 10537361547)) (node (lf 13893197963) (lf 9150485876150976970798) (lf 13893197963) (lf 13893197963)) (node (lf 16846315731) (lf 107764958167108) (lf 16846315731) (lf 16846315731)) (node (lf 3244381) (lf 107756703383590) (lf 3244381) (lf 3244381))) (node (node (lf 10805813401) (lf 6862972505321892069400) (lf 10805813401) (lf 10805813401)) (node (lf 46734814781461) (lf 900825484228100160) (lf 46734814781461) (lf 46734814781461)) (node (lf 8255332443) (lf 945837291111350280) (lf 8255332443) (lf 8255332443)) (node (lf 878301992559493136) (lf 9002893911361545863218) (lf 878301992559493136) (lf 878301992559493136))))) (node (node (node (node (lf 106662426919046) (lf 878301993096364056) (lf 1062957271447273528) (lf 106662426919046)) (node (lf 58827831894059) (lf 9297996766251510611992) (lf 58827831894059) (lf 58827831894059)) (node (lf 135804250415303) (lf 9150566950839874437184) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389615725) (lf 93465468026888) (lf 8389615725) (lf 8389615725))) (node (node (lf 3154239499) (lf 95663149309998) (lf 990902975675990090) (lf 3154239499)) (node (lf 1107989974220161174) (lf 9297996768450533867548) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 876647) (lf 860268902083624972) (lf 876647) (lf 876647)) (node (lf 3260675) (lf 882782497342275596) (lf 3260675) (lf 3260675))) (node (node (lf 5838675991) (lf 981902379597906006) (lf 5838675991) (lf 5838675991)) (node (lf 47834058006599) (lf 109956800512044) (lf 47834058006599) (lf 47834058006599)) (node (lf 16980517101) (lf 1004410480452206634) (lf 16980517101) (lf 16980517101)) (node (lf 3178809) (lf 7231925398996240449556) (lf 3178809) (lf 3178809))) (node (node (lf 121506572230797) (lf 8855274904083629555728) (lf 121506572230797) (lf 121506572230797)) (node (lf 15906611397) (lf 7600923349557583544374) (lf 15906611397) (lf 15906611397)) (node (lf 16980582645) (lf 122609640210514) (lf 16980582645) (lf 16980582645)) (node (lf 3178861) (lf 1098993765584617510) (lf 3178861) (lf 3178861)))) (node (node (node (lf 108861718642823) (lf 878301993364799516) (lf 134154915053624) (lf 108861718642823)) (node (lf 1351139264859291660) (lf 9298086838244058185752) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 1117012018962432152) (lf 981897974504915022) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1153060609606975708) (lf 14495973384) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1224996691971784716) (lf 981891933365026870) (lf 1099008065946943596) (lf 1224996691971784716)) (node (lf 138001260044443) (lf 9298086840443081441308) (lf 138001260044443) (lf 138001260044443)) (node (lf 7852630117) (lf 105012756545548) (lf 7852630117) (lf 7852630117)) (node (lf 3326221) (lf 7305712370893166362636) (lf 3326221) (lf 3326221))) (node (node (lf 13745439023113) (lf 7379382255796850196496) (lf 13745439023113) (lf 13745439023113)) (node (lf 7896134315035445444742) (lf 1080983764853276716) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040943791) (lf 1062954527366152242) (lf 16040943791) (lf 16040943791)) (node (lf 3162439) (lf 8117450179329202356244) (lf 3162439) (lf 3162439))) (node (node (lf 516119) (lf 1116971880478834704) (lf 516119) (lf 516119)) (node (lf 1695945) (lf 1116992771199762486) (lf 1695945) (lf 1695945)) (node (lf 16577781975) (lf 1099000919389798492) (lf 16577781975) (lf 16577781975)) (node (lf 3375481) (lf 972885283060613162) (lf 3375481) (lf 3375481)))) (node (node (node (lf 2885902347) (lf 107214597963820) (lf 909834883848290372) (lf 2885902347)) (node (lf 1974417) (lf 864776894657429532) (lf 1974417) (lf 1974417)) (node (lf 9224371956933029675210) (lf 9298140915524447191126) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056439) (lf 118760812396552) (lf 2056439) (lf 2056439))) (node (node (lf 5570453523) (lf 927847081589604387) (lf 5570453523) (lf 5570453523)) (node (lf 1423205655862673436) (lf 900815587817930796) (lf 1423205655862673436) (lf 1423205655862673436)) (node (lf 62129454227529) (lf 945860935041040404) (lf 62129454227529) (lf 62129454227529)) (node (lf 3522845) (lf 972885281047347212) (lf 3522845) (lf 3522845))) (node (node (lf 118757994471574) (lf 7895909104260166680592) (lf 118757994471574) (lf 118757994471574)) (node (lf 14564270277) (lf 7600896323561772761134) (lf 14564270277) (lf 14564270277)) (node (lf 1974509) (lf 129755190755384) (lf 1974509) (lf 1974509)) (node (lf 3162451) (lf 118757188763668) (lf 3162451) (lf 3162451))) (node (node (lf 8191210140627507527822) (lf 9297861658262689251352) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 102158438020455122562727954) (lf 9298059835337991585850) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 141303956283609) (lf 118756651139080) (lf 141303956283609) (lf 141303956283609)) (node (lf 3539327) (lf 9003074050948594499626) (lf 3539327) (lf 3539327)))) (node (node (node (lf 24740152582149) (lf 131948911886371) (lf 1098986069003403332) (lf 24740152582149)) (node (lf 133603213598867) (lf 9150368772665060474908) (lf 133603213598867) (lf 133603213598867)) (node (lf 16980353243) (lf 122607492284424) (lf 16980353243) (lf 16980353243)) (node (lf 8658034753) (lf 129749620686856) (lf 8658034753) (lf 8658034753))) (node (node (lf 46731190509573) (lf 1117002666804314179) (lf 46731190509573) (lf 46731190509573)) (node (lf 565315) (lf 864793387331960876) (lf 565315) (lf 565315)) (node (lf 15906726091) (lf 122608700391462) (lf 15906726091) (lf 15906726091)) (node (lf 3309867) (lf 990868890815528972) (lf 3309867) (lf 3309867))) (node (node (lf 14698111123) (lf 6715398548333900709904) (lf 14698111123) (lf 14698111123)) (node (lf 129207314800843) (lf 9298086850338686091310) (lf 129207314800843) (lf 129207314800843)) (node (lf 2007157) (lf 1099000917779185732) (lf 2007157) (lf 2007157)) (node (lf 3440993) (lf 6979780646) (lf 3440993) (lf 3440993))) (node (node (lf 12953329817) (lf 8855220865286147522584) (lf 12953329817) (lf 12953329817)) (node (lf 64327672045589) (lf 9150485886046581620800) (lf 64327672045589) (lf 64327672045589)) (node (lf 8255135803) (lf 1062930883167813640) (lf 8255135803) (lf 8255135803)) (node (lf 927848735286345744) (lf 8117513246216660074546) (lf 927848735286345744) (lf 927848735286345744)))))) (node (node (node (node (node (lf 286725) (lf 1116999919636250640) (lf 8707854092572713254962) (lf 286725)) (node (lf 417827) (lf 7600878297068635340824) (lf 417827) (lf 417827)) (node (lf 12544308438262509764628) (lf 8855365002464456196160) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16980598971) (lf 120952453382152) (lf 16980598971) (lf 16980598971))) (node (node (lf 9887652997285959254020) (lf 138546786959395) (lf 990910678565617734) (lf 9887652997285959254020)) (node (lf 2007189) (lf 7600878299267658596380) (lf 2007189) (lf 2007189)) (node (lf 1827035) (lf 108864469516296) (lf 1827035) (lf 1827035)) (node (lf 17249050865) (lf 7231790286609372577804) (lf 17249050865) (lf 17249050865))) (node (node (lf 10182981046450943836164) (lf 963883583041880142) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1630403) (lf 1080966172666970156) (lf 1630403) (lf 1630403)) (node (lf 9224444023324234301610) (lf 122610311200806) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506479) (lf 9003074034455920082956) (lf 3506479) (lf 3506479))) (node (node (lf 1286173) (lf 6863008529720864587792) (lf 1286173) (lf 1286173)) (node (lf 1663117) (lf 1135002771931168814) (lf 1663117) (lf 1663117)) (node (lf 68727597867093) (lf 1062972120894373958) (lf 68727597867093) (lf 68727597867093)) (node (lf 3162467) (lf 945863679390810150) (lf 3162467) (lf 3162467)))) (node (node (node (lf 4630618117) (lf 83568521142296) (lf 1062958370958917688) (lf 4630618117)) (node (lf 129204361715851) (lf 8855301930079440338968) (lf 129204361715851) (lf 129204361715851)) (node (lf 8191327264458147414166) (lf 8043708267617806041160) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389501021) (lf 909824986230177800) (lf 8389501021) (lf 8389501021))) (node (node (lf 13892722831) (lf 1116999921649516590) (lf 1098997070428012626) (lf 13892722831)) (node (lf 66524816023577) (lf 8043645193033766928412) (lf 66524816023577) (lf 66524816023577)) (node (lf 106994141370981130044981282) (lf 105012756152332) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3350935) (lf 990868890009780236) (lf 3350935) (lf 3350935))) (node (node (lf 10268893331) (lf 1117012567442522202) (lf 10268893331) (lf 10268893331)) (node (lf 118211393167559) (lf 1080977167783411756) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584211023) (lf 1004423674591936554) (lf 7584211023) (lf 7584211023)) (node (lf 3440961) (lf 909808493555810324) (lf 3440961) (lf 3440961))) (node (node (lf 720662262378037388) (lf 864770298930003984) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 61028197556295) (lf 900819986669961270) (lf 61028197556295) (lf 61028197556295)) (node (lf 8121147479) (lf 1099000918718709842) (lf 8121147479) (lf 8121147479)) (node (lf 3285391) (lf 129749620686886) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40133852274697) (lf 107212853379100) (lf 134148204068920) (lf 40133852274697)) (node (lf 91277957943849737030778894) (lf 8043744270026546003992) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 67626206978123) (lf 9298239990318203011150) (lf 67626206978123) (lf 67626206978123)) (node (lf 1056887) (lf 891820483057057800) (lf 1056887) (lf 1056887))) (node (node (lf 10805715085) (lf 900827140340645946) (lf 10805715085) (lf 10805715085)) (node (lf 9224227823600260169882) (lf 1134992876326518812) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047274567) (lf 105013292875796) (lf 7047274567) (lf 7047274567)) (node (lf 3522833) (lf 891789696731381772) (lf 3522833) (lf 3522833))) (node (node (lf 10330320810210796666888) (lf 8855121781696298680336) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 57729259987013) (lf 1135043453861691436) (lf 57729259987013) (lf 57729259987013)) (node (lf 1974385) (lf 107764957872184) (lf 1974385) (lf 1974385)) (node (lf 3457353) (lf 8117459186528457113620) (lf 3457353) (lf 3457353))) (node (node (lf 1564833) (lf 9298239956233342550032) (lf 1564833) (lf 1564833)) (node (lf 1974417) (lf 9298239977124063477814) (lf 1974417) (lf 1974417)) (node (lf 66528440393833) (lf 1099008064269221996) (lf 66528440393833) (lf 66528440393833)) (node (lf 3187075) (lf 8707755008982864412714) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11476770955) (lf 109955994976291) (lf 945863680867319876) (lf 11476770955)) (node (lf 63225878437907) (lf 981870486713892892) (lf 63225878437907) (lf 63225878437907)) (node (lf 1810525) (lf 122609640030271) (lf 1810525) (lf 1810525)) (node (lf 2023647) (lf 990907372917112840) (lf 2023647) (lf 2023647))) (node (node (lf 14161207443) (lf 963877535526600768) (lf 14161207443) (lf 14161207443)) (node (lf 516143) (lf 1116988373152940076) (lf 516143) (lf 516143)) (node (lf 13282196222757368004680) (lf 105013293416468) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3490079) (lf 891789699013197836) (lf 3490079) (lf 3490079))) (node (node (lf 3959660571) (lf 783705503087034384) (lf 3959660571) (lf 3959660571)) (node (lf 12175328519692063694914) (lf 7379562416274619760686) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7718199347) (lf 909834889686761540) (lf 7718199347) (lf 7718199347)) (node (lf 3424597) (lf 1062930883168501780) (lf 3424597) (lf 3424597))) (node (node (lf 270365) (lf 900803493190008856) (lf 270365) (lf 270365)) (node (lf 1089988771729391762) (lf 1135009369000935482) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 140754200477912) (lf 81366410756104) (lf 140754200477912) (lf 140754200477912)) (node (lf 117660831105059) (lf 7305793456577180106802) (lf 117660831105059) (lf 117660831105059))))) (node (node (node (node (lf 77978150488493595035746308) (lf 878287699444989976) (lf 9003074055346641010738) (lf 77978150488493595035746308)) (node (lf 10846928735012479320070) (lf 9297978751853001097240) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1540295949585891398) (lf 981890277923520576) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 16846250171) (lf 93462246801416) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537279629) (lf 837765192095219747) (lf 990900776652734534) (lf 10537279629)) (node (lf 31339772698647) (lf 9297978754052024352796) (lf 31339772698647) (lf 31339772698647)) (node (lf 23623073824) (lf 14497079304) (lf 23623073824) (lf 23623073824)) (node (lf 17248952513) (lf 972858892767887372) (lf 17248952513) (lf 17248952513))) (node (node (lf 10537312403) (lf 1135020368882270286) (lf 10537312403) (lf 10537312403)) (node (lf 11953940565910847266882) (lf 927847081589604396) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 13429788193594314408036) (lf 129757338239014) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3227955) (lf 945837291111497748) (lf 3227955) (lf 3227955))) (node (node (lf 1946329101) (lf 819734302656217104) (lf 1946329101) (lf 1946329101)) (node (lf 15906463885) (lf 9298239972726016966702) (lf 15906463885) (lf 15906463885)) (node (lf 13724936103172250681428) (lf 1004423676739420234) (lf 13724936103172250681428) (lf 13724936103172250681428)) (node (lf 3309923) (lf 1098986069003108390) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1543577607) (lf 1080971123154092056) (lf 990907372917112888) (lf 1543577607)) (node (lf 128654538793098) (lf 7896107267041817853976) (lf 128654538793098) (lf 128654538793098)) (node (lf 136903762043081) (lf 1117002666804412488) (lf 136903762043081) (lf 136903762043081)) (node (lf 139105067180253) (lf 97863514603528) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 13892706439) (lf 837769590745808950) (lf 1098993765584797778) (lf 13892706439)) (node (lf 1531963) (lf 900805693018800156) (lf 1531963) (lf 1531963)) (node (lf 1990891) (lf 1004411577950584844) (lf 1990891) (lf 1990891)) (node (lf 3260681) (lf 765688906225369100) (lf 3260681) (lf 3260681))) (node (node (lf 12282159251) (lf 1135043458626453624) (lf 12282159251) (lf 12282159251)) (node (lf 118210990497927) (lf 119852807913516) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449927759) (lf 122607492333618) (lf 7449927759) (lf 7449927759)) (node (lf 3547567) (lf 81370840236052) (lf 3547567) (lf 3547567))) (node (node (lf 990878240020267148) (lf 9298023783451228373008) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1504262753983479822) (lf 9298059833138968330294) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 7986667575) (lf 14967046248) (lf 7986667575) (lf 7986667575)) (node (lf 3506545) (lf 909820588183715882) (lf 3506545) (lf 3506545)))) (node (node (node (lf 9740205143286557491204) (lf 1116978477548199964) (lf 972886384317087812) (lf 9740205143286557491204)) (node (lf 1071961176664260750) (lf 9298140881439586730008) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 67626072629275) (lf 1135024762163740756) (lf 67626072629275) (lf 67626072629275)) (node (lf 974959) (lf 1062957271447273480) (lf 974959) (lf 974959))) (node (node (lf 1543675923) (lf 981891933633462330) (lf 1543675923) (lf 1543675923)) (node (lf 3959791645) (lf 9298140883638609985564) (lf 3959791645) (lf 3959791645)) (node (lf 16040911047) (lf 1004400583371014164) (lf 16040911047) (lf 16040911047)) (node (lf 3293461) (lf 990868890009927692) (lf 3293461) (lf 3293461))) (node (node (lf 10330428900450345582600) (lf 6420169578360718196752) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1477237857281687620) (lf 7600878309163263246382) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 1657386792662171752) (lf 122609640030264) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3293515) (lf 972888580119150612) (lf 3293515) (lf 3293515))) (node (node (lf 1564827) (lf 6715317487938654404632) (lf 1564827) (lf 1564827)) (node (lf 47834460741651) (lf 864793388674187322) (lf 47834460741651) (lf 47834460741651)) (node (lf 70926621024313) (lf 765688905285599240) (lf 70926621024313) (lf 70926621024313)) (node (lf 3416479) (lf 118758665158698) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13624369291) (lf 113262784528428) (lf 118760409989188) (lf 13624369291)) (node (lf 11289920815357025861650) (lf 6715398554930970476572) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 68725718605909) (lf 122604941836296) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445859000902036996286) (lf 120960775323656) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 7748434236364146507923) (lf 1116999922857476160) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564847) (lf 900819985864507436) (lf 1564847) (lf 1564847)) (node (lf 7315742795) (lf 1098983322371915796) (lf 7315742795) (lf 7315742795)) (node (lf 3227943) (lf 8117513225325939146764) (lf 3227943) (lf 3227943))) (node (node (lf 6107389979) (lf 900799095143497744) (lf 6107389979) (lf 6107389979)) (node (lf 99740291233317385788735498) (lf 9150449847353957941294) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16443662515) (lf 122610043617348) (lf 16443662515) (lf 16443662515)) (node (lf 3490135) (lf 882803388063301670) (lf 3490135) (lf 3490135))) (node (node (lf 4362346513) (lf 1116976278525018136) (lf 4362346513) (lf 4362346513)) (node (lf 64327672045651) (lf 9298239979323086733370) (lf 64327672045651) (lf 64327672045651)) (node (lf 8389615723) (lf 882786895388639240) (lf 8389615723) (lf 8389615723)) (node (lf 878287698908119056) (lf 8117450195821876772914) (lf 878287698908119056) (lf 878287698908119056))))) (node (node (node (node (lf 1204363) (lf 783709901133471768) (lf 118760409694264) (lf 1204363)) (node (lf 1400875) (lf 8043618169236979400728) (lf 1400875) (lf 1400875)) (node (lf 119311441748167) (lf 8855401031261475225664) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727732084845) (lf 945849385739436040) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1140973575) (lf 900827139535339566) (lf 9003074066341757288518) (lf 1140973575)) (node (lf 93696104730988573316399126) (lf 837755298235498524) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 843877) (lf 129755190755336) (lf 843877) (lf 843877)) (node (lf 3195139) (lf 9002677717688710758412) (lf 3195139) (lf 3195139))) (node (node (lf 1677910035) (lf 131954482479188) (lf 1677910035) (lf 1677910035)) (node (lf 11953940565910645915652) (lf 1080969471201902636) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13429788193594314358828) (lf 105014769418282) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3424567) (lf 765693304271880212) (lf 3424567) (lf 3424567))) (node (node (lf 85837127537679366701088780) (lf 9297978747454954586128) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1941725) (lf 9150422830154240180278) (lf 1941725) (lf 1941725)) (node (lf 139104933028083) (lf 122610043732050) (lf 139104933028083) (lf 139104933028083)) (node (lf 3260777) (lf 1062958370958917670) (lf 3260777) (lf 3260777)))) (node (node (node (lf 4765048839) (lf 85766403620892) (lf 120960775323704) (lf 4765048839)) (node (lf 7315234859) (lf 927825091759816728) (lf 7315234859) (lf 7315234859)) (node (lf 136354006221000) (lf 9298239987019668127816) (lf 136354006221000) (lf 136354006221000)) (node (lf 139104664527069) (lf 108856349229064) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 18143082815497) (lf 927848737836482614) (lf 1098999269853921372) (lf 18143082815497)) (node (lf 67623924883483) (lf 7896134290838605381660) (lf 67623924883483) (lf 67623924883483)) (node (lf 7315726437) (lf 118760074739724) (lf 7315726437) (lf 7315726437)) (node (lf 3195149) (lf 9002776796880513089548) (lf 3195149) (lf 3195149))) (node (node (lf 14429905047) (lf 6715299469142098378768) (lf 14429905047) (lf 14429905047)) (node (lf 127007486173319) (lf 1080981565829988396) (lf 127007486173319) (lf 127007486173319)) (node (lf 16175194319) (lf 1004423675128807474) (lf 16175194319) (lf 16175194319)) (node (lf 3260741) (lf 7453367392674450538516) (lf 3260741) (lf 3260741))) (node (node (lf 221207) (lf 9150512881256066826256) (lf 221207) (lf 221207)) (node (lf 16040714439) (lf 963870381587464246) (lf 16040714439) (lf 16040714439)) (node (lf 16712130743) (lf 134155385634932) (lf 16712130743) (lf 16712130743)) (node (lf 3309941) (lf 1062942977796014122) (lf 3309941) (lf 3309941)))) (node (node (node (lf 1812045835) (lf 95660598984739) (lf 7748542345840383574084) (lf 1812045835)) (node (lf 16174817455) (lf 783712100156801052) (lf 16174817455) (lf 16174817455)) (node (lf 12765696388745191309338) (lf 1117024657037197396) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2105583) (lf 1062958370958917640) (lf 2105583) (lf 2105583))) (node (node (lf 5570224147) (lf 900825483422728227) (lf 5570224147) (lf 5570224147)) (node (lf 8389140525) (lf 819750793317302316) (lf 8389140525) (lf 8389140525)) (node (lf 62129454243913) (lf 882810540257738772) (lf 62129454243913) (lf 62129454243913)) (node (lf 3522841) (lf 7305793435686459179020) (lf 3522841) (lf 3522841))) (node (node (lf 972865490711134356) (lf 7379400270195359711248) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 13490512069) (lf 9297978763947629002798) (lf 13490512069) (lf 13490512069)) (node (lf 16175194349) (lf 122610311200824) (lf 16175194349) (lf 16175194349)) (node (lf 3457359) (lf 945837292588253204) (lf 3457359) (lf 3457359))) (node (node (lf 1826967) (lf 8043483061248158040088) (lf 1826967) (lf 1826967)) (node (lf 63227757748243) (lf 9298023806540972556346) (lf 63227757748243) (lf 63227757748243)) (node (lf 13872528070710259417144) (lf 891789696731021320) (lf 13872528070710259417144) (lf 13872528070710259417144)) (node (lf 3408255) (lf 8707854088174666743850) (lf 3408255) (lf 3408255)))) (node (node (node (lf 15944059559947) (lf 117660831105068) (lf 8707854102468317904964) (lf 15944059559947)) (node (lf 16308953267) (lf 7600842270470639566876) (lf 16308953267) (lf 16308953267)) (node (lf 8389369885) (lf 14965587976) (lf 8389369885) (lf 8389369885)) (node (lf 1056893) (lf 120953259130888) (lf 1056893) (lf 1056893))) (node (node (lf 46731190509587) (lf 981894683016511560) (lf 46731190509587) (lf 46731190509587)) (node (lf 11806492703664705568800) (lf 1080963973643681836) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7181262891) (lf 122607492284454) (lf 7181262891) (lf 7181262891)) (node (lf 3162411) (lf 118756651892748) (lf 3162411) (lf 3162411))) (node (node (lf 12550643867) (lf 1080943082922672144) (lf 12550643867) (lf 12550643867)) (node (lf 15772377291) (lf 9298059828740921819182) (lf 15772377291) (lf 15772377291)) (node (lf 16846315699) (lf 122608700686404) (lf 16846315699) (lf 16846315699)) (node (lf 3318163) (lf 108856349229094) (lf 3318163) (lf 3318163))) (node (node (lf 10805813393) (lf 7084333434206809341976) (lf 10805813393) (lf 10805813393)) (node (lf 64327135158293) (lf 7896107289032050409536) (lf 64327135158293) (lf 64327135158293)) (node (lf 8255332411) (lf 118757188075528) (lf 8255332411) (lf 8255332411)) (node (lf 878304191582781456) (lf 7748524321546269409330) (lf 878304191582781456) (lf 878304191582781456))))) (node (node (node (node (lf 872488965) (lf 878304192119652376) (lf 1098986069003108408) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 7379562404179991855128) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311441649815) (lf 9298140903429819285568) (lf 119311441649815) (lf 119311441649815)) (node (lf 70926889558125) (lf 1062942977795899400) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 5301723143) (lf 107214061338670) (lf 1062960569982451786) (lf 5301723143)) (node (lf 135252682399894) (lf 7379562406379015110684) (lf 135252682399894) (lf 135252682399894)) (node (lf 942183) (lf 1004384090159480844) (lf 942183) (lf 942183)) (node (lf 3285391) (lf 891789696731234316) (lf 3285391) (lf 3285391))) (node (node (lf 3691175955) (lf 1080981571400237142) (lf 3691175955) (lf 3691175955)) (node (lf 56630687948871) (lf 1080973869248479276) (lf 56630687948871) (lf 56630687948871)) (node (lf 138554573168874) (lf 1004411579963850794) (lf 138554573168874) (lf 138554573168874)) (node (lf 3211577) (lf 8117369114535909539860) (lf 3211577) (lf 3211577))) (node (node (lf 88521223348365) (lf 9150422809263519252496) (lf 88521223348365) (lf 88521223348365)) (node (lf 14832672909) (lf 864791189650931766) (lf 14832672909) (lf 14832672909)) (node (lf 138555110105330) (lf 1062964973599031378) (lf 138555110105330) (lf 138555110105330)) (node (lf 3195245) (lf 120960775323686) (lf 3195245) (lf 3195245)))) (node (node (node (lf 13745036271623) (lf 878304192388087836) (lf 120953259130936) (lf 13745036271623)) (node (lf 1433647) (lf 981868287690965016) (lf 1433647) (lf 1433647)) (node (lf 136354006106264) (lf 1080977167783460942) (lf 136354006106264) (lf 136354006106264)) (node (lf 1153060609606910172) (lf 120952453529608) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1224996691971784712) (lf 1080971125167358006) (lf 1062970465587101788) (lf 1224996691971784712)) (node (lf 855786745484361882) (lf 963856087936303132) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7315693637) (lf 122604942589964) (lf 7315693637) (lf 7315693637)) (node (lf 3375377) (lf 972875385442549772) (lf 3375377) (lf 3375377))) (node (node (lf 31337759301641) (lf 7600743184681767469072) (lf 31337759301641) (lf 31337759301641)) (node (lf 8486430125394151096454) (lf 1117012562409111596) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911055) (lf 1062972119552196658) (lf 16040911055) (lf 16040911055)) (node (lf 3211591) (lf 882786897804951572) (lf 3211591) (lf 3211591))) (node (node (lf 10551816850932691550222) (lf 1134986279256752144) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1974479) (lf 1135007169977679926) (lf 1974479) (lf 1974479)) (node (lf 16577781943) (lf 129755190755432) (lf 16577781943) (lf 16577781943)) (node (lf 3424633) (lf 8117450191423830261802) (lf 3424633) (lf 3424633)))) (node (node (node (lf 5033385995) (lf 107214866432044) (lf 8707773037675025088580) (lf 5033385995)) (node (lf 16174817425) (lf 900805692213264412) (lf 16174817425) (lf 16174817425)) (node (lf 8191345281055680184474) (lf 9298276025712291807322) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056431) (lf 990902974870536200) (lf 2056431) (lf 2056431))) (node (node (lf 10134659219) (lf 927847081589628992) (lf 10134659219) (lf 10134659219)) (node (lf 1564735) (lf 927837185984806956) (lf 1564735) (lf 1564735)) (node (lf 66528037642313) (lf 1004418175557320724) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359007) (lf 8117450174931155845132) (lf 3359007) (lf 3359007))) (node (node (lf 118757994471572) (lf 8043483056850111528976) (lf 118757994471572) (lf 118757994471572)) (node (lf 118760746303684) (lf 837765193840148526) (lf 118760746303684) (lf 118760746303684)) (node (lf 2105585) (lf 129757338239032) (lf 2105585) (lf 2105585)) (node (lf 3227987) (lf 1062968269248233492) (lf 3227987) (lf 3227987))) (node (node (lf 1318945) (lf 783709901133545496) (lf 1318945) (lf 1318945)) (node (lf 133605361377491) (lf 9298086856935755857978) (lf 133605361377491) (lf 133605361377491)) (node (lf 1153058410315284696) (lf 990868890009567240) (lf 1153058410315284696) (lf 1153058410315284696)) (node (lf 107214597963811) (lf 945853783786061874) (lf 107214597963811) (lf 107214597963811)))) (node (node (node (lf 24740957921293) (lf 131948912074796) (lf 9003074065242245660740) (lf 24740957921293)) (node (lf 1089973376620322962) (lf 9297942725255005323292) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 14832853149) (lf 4228317192) (lf 14832853149) (lf 14832853149)) (node (lf 1056881) (lf 134148204068872) (lf 1056881) (lf 1056881))) (node (node (lf 10182728842672787832836) (lf 1117002671837872200) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 581699) (lf 900822184887795756) (lf 581699) (lf 581699)) (node (lf 15906726059) (lf 122608834625574) (lf 15906726059) (lf 15906726059)) (node (lf 3391789) (lf 8707854071681992327180) (lf 3391789) (lf 3391789))) (node (node (lf 12550627467) (lf 6862972500923845558288) (lf 12550627467) (lf 12550627467)) (node (lf 8634058124478159274122) (lf 963865983540953134) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727597867123) (lf 1004413780866187334) (lf 68727597867123) (lf 68727597867123)) (node (lf 3473761) (lf 129749620293670) (lf 3473761) (lf 3473761))) (node (node (lf 12953329809) (lf 9150368770466037219352) (lf 12953329809) (lf 12953329809)) (node (lf 64327135043605) (lf 9298059838636526469184) (lf 64327135043605) (lf 64327135043605)) (node (lf 114248065300118170422165562) (lf 1098959680723648520) (lf 114248065300118170422165562) (lf 114248065300118170422165562)) (node (lf 107212048072720) (lf 945853785262669874) (lf 107212048072720) (lf 107212048072720)))))))
set_option maxRecDepth 524288 in
private def p35592 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x122421b51afa0de3d741fd90b2a35b14d429984b4a3570bb40958298a353079c23a91a78cf612442e891a58efa1efe3e087bea347079c23a8490a34346840c981951b9546866fc818f1bbd467e7b2907907ea42aa8cec2fd005204148a3831487cf15e41f3519ba2f62aac54d82c914d5466624485bd065a10aa8cbcf151f3a0fd47c743e781da0f9a8caca2914360b244f7519382d20f3422951918612141425a517ba2f6463e58c82cb16110b0e17582c2a31b07040e5815482630fa41f18131086210aa8c5c18f1b9946260e481d702a9461e8be81f5039606aa8c2c0e307d1460e244843aa30309fc00e822302fe0b128bfc48709120f8a136c20704d945f60fa8154a2f70b3c16a8bd4a2f32b145f282cb182545de18580e307cd45d630382c29ccb39bc1f88e64a2e71a2417c517186160f9a8b7c4c70066139c02787990d631ddc3584e8b85d207f417c47019d161c028b6c099048945ae0fb848322cd0b1617582c4a2d30bac30382c4a2cf05dc0d651658a0a01c41185163a2aa45728b0c4bb09cd457e2a0853d09690c4617e8310a2bb081402c8220a1134224837834b209d42261a683492111456e4ed894900fe27ba8accecd02863a3a8abc34d09760c528aad1110d69454e32e86530bcd4546013914a82af07040e58156a29f0bac2b5856f0581453610280610441452e25f83168e731ddc39c51498382072c0ae46cf8eee1b3a8a3c73b0da31c9436846fb9cce39ec1f98e4c8d871a2431f45ad83e219fc29482e701320abc3bc877f0faa1eb436f87010fa61b0c3d59145048a02f405f85510aa6085c264803100b2007c27884b704421bf437d87770f761a843c586ef001e129c10a811f0b5a06fc32881610bd60b128a2c52905ce026412151438a5214342a844938cfe124a8a0c4bd0c46145289fc15f0d9144f630186850cdd1c2e183848b09120d0a0afc7c70e15056e0ad81c302bd44ee07683ea85270b9414951398d561cca890c2e1224144de0118312a26b1f5438051338926065c3bd86db8f9e1b6a898c1fd225f04b40ae512d8cfe149c1d8855322573a2c3a946038c06180425a5129837202f2893c605090218fa892c5290aa5448e39587818f061e02890c1f305ed447e004801ca23b04ac0fe815ca2370bac30785330cdd06c624382eb0c2219ba0d7c1af038206c287fc4a721fe145288cc3ff01a6041a88bc4cd006e0c92355c7c90d5517a6303866e8bcb17a432a85e4a22b0e0480b510b870e3b32883c6210a29441639e8730a1ff1e743e38786a1f7061c08350f983ea0562879c3130a2a43c639a87a18f761e82875c6230b251a7e34f87b50b253fc62e0813705391d263a487c70e613e16260802907fe0c5a776c3f701aa041a74ac1e7037e124436f87d50ef11b363d386cc8e97021c37ac7490f8e1ad2376c5d70dd71b543c187c28a2f1814230451380ce024224cc5170932144a351c4ef0a290c6630782c08013038406f81dc800f026c02180450132002418c83950046008400386a307363d02351c023050e0a041cd907f203a3fcc7c685cd21d51a662738695a20e1baa003c02300423cfc0038eec863343e48798393003e008474a82871d561a8c78340098132011404d80090631190e24585430775190632086530c85002637a83950046008400480030d2a0e1c79b84ef06d61d2c34c86ed222e3c2a7b7c12b02a91a560118281050e002400186951f1e0e1c88b910b20c11a5625b800900061a547ba8f6f0c4617341c3856521e23e1234ac4b70012000c26491170dd61bb434a86990f261d2c27385cd070e441480946f58dea0e5401180211e7e008c776c28720f91bd61ca8eec8d4f1a9c37a47418eee1d02776c02300423cfc003c2812036001c00280011fe243fc7c543198132011404d831922311bde87d86f69d171f543d44319803e0084004800321e60c64776828707023a2c88a8e829ddb002400183811d5a3bb488ad117221713bc1b58ea18dda1f243a54319860a007c750911506313a8614086a3096e00240018e9b1d320e042e686230aca3a84878c58d09de43c2881c7c70e911a8e26491170dd61bcc34a86a30f261d048859102a233010c87cc023003e43e4879473d8d2a1cf288bc007000213241095115803e00841ae8e8ea2271cf4883c7c70f2543e687c8e9ca1e743cc88351118f8e1bda887c73f0e95443609681dc8ec31a7c3b0510b80120004884c4c706451e5634c8794a20f007c75447118d3e1c4239fc6990e7d4416277836aa2070c1425c84e70b9a3b1c1ab8318a1f3008c00f80211d0e3b1487c828721d617347725101860a0c62879c01f0042001c002800121e63a4c1438ed11e0a43fe1468565041e09b437687c90e1943f628a874921f71f1c3ce50f99d0e0a0475d50f78cea154a87ac7c90dd943ce76082811d2543c63db836b0e9f1a8c3a746f98dda1f2437c50ef8cf2174a876c30506b60c62875c00700020a3415690e7041d43a63e386eaa1cf1bac3e3871c8e1f1c3c872c7bb0df5438e26484e6a1c3030486fc77f21bb1eb436150db826204d400e50d9826604bc00e50d78252049c00e50d58c0a05e423050d3813202fa868c341077a0d0a867c1c3039606b2866c6590cae0c1c18483baa19707140e681aca1930fe41f690349ca70d1c1a68e52a18f196c32981770585) (ReplayFast.packedGroup 6 0x1bf293bc4e724eb1e54399527382c61a4a938c6d30e4e0bda937c4d1068148063029200a48b079c07c92452345482e117822b0a0a482a936c76d0ef949ae3038217058949a607c8196a4cf1dcc3bd5265879a1142931c09b01791da63b4877909291c063808550a4c305cc0ba801ca4bf046c0a6525d82f206b27c3cf87035615b48bb46e3a1ba1b8a92dc7a90aa149660bb9168a4af07c424a5255a44602f2922d1db029d1c2692984948d8f14a404c875b0ea61b1c38487a92489494e29480990ef21dfc89a90dd0f5649168a292450179494632a865d0c7d493e28a924d8d7a1e92925c5b90cdd492629883ae8ae715cc33752478a62090a922c2390aa1490e30782c4a383470405e5241813202f291fc677092148f627f822ca21b122488647478e8e1dfa91dc10b003948e6392878ca46f1db420a5235808e02fa919c7950d6d48c6302922f82f248028f3d1e70aa148b60f88047245712548ed814ca4531e543cf522180fe4882913c6d30d81489602380c12447437c24a52218132086405e9145243f44d435f521d83a6055290dd0d9053d486605083b0a42f14343d852158c221192909c0f90291484618e920f8b5e049420a520d82560a728f7c52723dd09f6305817b04fa0b1a905c18308c51b8636d86e0a41304ac14f520782f2118a902c527075d480e2f88456a4030dc423151f3a3e60eba8ffc37500e547f689a8242a3f70dc42aac1830c22118a2a7c5550c92153a8fcc21904851b16362872aa3ef1cac8fac781092947ce1b083a2a3e31e0438351ef81360eba8f6d0dd017d47ae3d58552a3d3149c18e83b0a3cf477c24a51e58daa1caa8f1c1690be246e28f0c49123bf1e043d751c18ea61afa8dfc531048946d63ae91dea36717c422a516f83a605728b6c49322af437c05f514b8626450e39c86e4a26f1e2c3bc51338d4a1de288cc6a10dc943868708492a21306fc3c647b1817a154436387b0a20f0c9c21550f3813602fa868c67708ee12422d6c2eb0b591f760f191b482630c2c09847db85fa43ca3ecc5a7237d1b7623a86dc8faf0d2c8b747d583ce44ca3e9c67b09211f3e33a91428f9b12f488347cb890e47023e4c2ef23651f1e01191568f830b9c8b647bb85fa452a3d6c2fd226d1e0e17f91088eef00a488c4269840e09a217bc2e105ed090e173824284430814110421f840a087a1b7c30106dd1d660f790d2864b0bfc192429585ca0a5210ac2030429084610182108427080c109420f8406083a122c2e704890dae180836a852f0b9414b424785ce091a138c20704e109be103826e84d7081c135472f860e4342189c2fd06250c3e17e830e862f0bf418b43db86060f6a191c2ff06451b7e39786de8e5b1cbc396471b8e5e1c6a384c72f0e111b5e39786d68d8f1cbc36341bf8f0606fa392c7830eb11b163c186c48dab1e0c36a400f8e4a003a391c7250e451af639286bc8d671c9435947138e4a1c4a350c7770d411aee3bb86ba8ec71ddc3b147ab8f5a1eaa3abc7ad0ead1d1e3d687468e0b1eb438247678f821d9a3b6c7c10ed91d163e087448f6b1f3c3e647738f9e1dca3b2c7cf0ec91bfe3e786fe8f171f543c546a58faa1a923b8c7d50ee11da63ea87688ea71f543a947158faa1c523d3c7a70f691c863d387208bff1eec2ff41718f7605c23bac7bb0ee91d363dd874c8d731eec35c471f8f921c7a374c7c70dd11a4e3e386928ebb1f1c3ae46518fb219423c8c7dd0ca11e3e3eb86508f1b1f6c328478b8fa619422ffc7cb0bfd129e3c684a68f131e2c25347878f12129a374c787094d1b9e3c884a68dcb1e3c25341bf8dce06fa371c6e5037d1b7e37481be8db31b8c0df46a58dbe06fa0b8c6d902e1003e352800e8d431a84007469d8d3a003a34dc69b001d1a5e34b800e8d271a4c007436986020da21b6c30106d90d9e180836687bb0c0c1ee51cb83e6472a8dbc2eb236d145e2438516a2e70ba48b9517585d645d28b5c08f22d546161859184892707c424951218d0644828a6c4f7229944ee2bc913a9f0b0bf47c2511785fe445a18cc2eb0631435624090d4849f0bbc12743bb89160eea22ec48708b90dfe184837e85370bb414d429f85da0a7a1f1c30b07c50b1e17582c685830bac16042bf85d60afa1f5c30b07d50f9618583e486830c1c1a0442d891210b2215c489085510a6244842885330bb414c429d85da0a721a1c30706850cfe183833e86770c1c19d433d860e0cf21f4c30b07d110962448424884f122421342f985d20be2232c48708c91186243846088bf121c22f4463890e118a8e3c431238d45fe185917e9fe30bb47f851df8f6616428eec14923b71df4369c7c10da51b8637081bea3b3451c18a476f8f061dba38bc7c10e2d465e39c87b69e1f3c3c8cb51d784924756035822ea3a71b3c3db51d18a3212d2300c6070c0209fa8e7c0ad0152007218ac2fd0629473617685b702560a728e5c683092147268e483f707e63cea8e4cf5307fe418a7c3c605090218f21f3c30b07cd3c3e8e48f0f07fe3e1a8e4c3f707e63c2a8e3c12d233147161fb9064a3870ffc1fb9066a383060405181dca37f19ec8dd83cd0ee21dcc3ea87cf0ef21dac24881b308251b7633d91a303ce1e148de872f0db946f611d8196a37705bc2fe91b9879a11528dbc607058146d603f9129032d46ce11282c0a363)) (q (ReplayFast.packedGroup 6 0x1edc3678eeca6ab13c411c915ca6a7181c31d535189924a529a7c4c70696139a9a6d0f50d2d4d2e3688104a56f170495b50fd80b613bc87e836aa5ff0efc13051d3851a357289fc0dd0ace0f726e3c4f10a29370e006826e9b4b07bc34192249b3f0d340274beb97d611b454e4d9b84de1c4c37347c58cfa174c3e2872d05ed358616c8b0a99a7334c0834d4d895e167a690c2eb05da0ba45c98b9905b22a0266ec0d30052041489f826c99a71b3439b831699971a9c39d4cc385a62f3a659c6930d9132761f9831699371ecc2c6456f99860a049a78cf50ade32746a38cd31936353264ec56f19860a0c140934f19ea31d41018c9d195635ac66b8d0d0606158c8758d1b0f6613c437484c91ae9327663a820305fa32cc66e8c9d0ac60fcc68686231996164c27887b30dd213246734cb39966326c6cd4cef85462bea64dcc9b21d532ce32d85090cc618ec33485cd0bc233bc2b18cb31a1a188c6908237168d33be1ff859119374d2c3db456f85060a049a78cf5269a33bc6d28d610ade0fd46e18c9b19d7050c9a94cc3850633ac6e38cc299d70a049a78cf505d6196c33482e90afa4d4497f8ceb1b3e00a41ff80d50ac635742f091d31b7d4bfe14092ff194e071c0e781a70afa0bac32d866905d232f42f085cd23354d4e1a6919ca3a717348bd859123a6041a9a8c57d03aa0bac32d81c70cd20ba41408cd71a8e35d42f08c8302aa17340a19194a69f4d3c25c84c11ae94d3e9a684bb0506370a9a6c2831af54d2e39c8f84a6930c5c87885108adf03342b75347854a0a9c5cf50eb87ee158c87549f385460a9c4f953458062013a9a1c3f30b21371e97f8dc6a683032496f47cd89e21f3299fc05b08860db299ec34b26294cee99d8023003e32aa99dcc83004e31b299cc35d22014cde26384e4a21f443c1b54d6599060d2c6b25335a5d24cce37e86bb25d54cc62b69170a65f0a844b4532d97360a945fe532b895e08ca2b7c0d505d60bb467a827f0ade3692994c05900b6346c9868d66a64f008c18a913900994c963a086e4a647008c39d87330d661e5402782a522c14c8615282a715d9321e1a3834d190d4c7e38b86d8a63b0d348b0531ba5fe31b2375c6eb02914c6631b859ea62f008c3eb445988b20f8a98ac033009d4c4e0198143009d4c4602c8082a61f151c130530d85d60bbc985c50500e208ca984c76f0f1949f693e84e6a60f13c43745305a3ea1c6239fc73f0d2d4c0e49b82a312754c066a98db50b9a36b297fc2ef05d215740648260a5fb171421f52fb822210fa97cc06109ee0db297bc05b010d4bd620b8438a5e70b2c16c8be69a230b4c57e4d0996960a944fb4cf98ada167a67ac2eb05da33ce076857904fd331e3d08514994330841528ba298eb32846868cf319f20bac32d82ed0cd20ba46848c75198e0a1c1408d110bc233d42e6919b05622e5c0888bd50542465263acca11a1a33cc67c81d505d6071c17682e901e24bcc97a828319ea0ac463a81550286280c4f182a305ae46542ce8a1ca5eb03c46848ca11a1a33cc67c81d505d6196c0e3866905de34442f085cd18ea05540a189ff13de086450d52f381e232846868cf319f2075417581c705de0ba463a8155028628444fb821913c9343617582ef25cd32866508cf905d6071c0e782ed05d234349798287198e069c0c78a5914b6297415182cd2336167453652f39942343467c82eb0cb6071c0e782ed0cd20ba49798cc7034e063c52c8a5d054617848cd52f39a2232846868cf90cb619a468485e10b9a0bac174919b25e604444f74d0d847608d468652f385da0ba4978cb1905422be2686cd0d19e64bbe17582ef24794bb608291d30b214bae02c8086a5d30ac4278915ca5cf019c11552e58696131c971c03306494b861a384c722c14b7e17782e904c14b7620b9176a5b7159c06e83daa5b315942c852d78ed2105296ad0df24ad4b4e29485508aef0b8c2f9878a8ae715dc2b952d18b4e1742967c6930d920412924c0a124914a460f8809b25221252966c08f03ee06b2188c0310046013c89c8310a59707b40a486d30efa1252964c1830c221182051c0a3014a0072362c6c505ed4b1e33b846b09214b163419256a4c707c493142958b5e049414a52c3823a169c20952c1a1b2007413a829ca57f149c2a8511f80ce447a95ec2a5023616a414a52bb8326065474752b9a5722d042368a6ca57311ac23b8a66a56f04dc21652b588d62772959c5a70ba52bd608d811d15e94ac60b981a681cf03ac07381dca55f27ac23a89caa45719ec0f6922aa55b05dc0d352ab85d605dc0ee52a982ee0b121bbc17906ee118a92fc04724bd4a9e0fc9172a3ff02ac8ff5285824a4a12952c13903b94a8e033929ea54349dc189529f89fe08ba918c47d24614a760bb9174a4170de40c1920b05894a6e0e691d70589496e3c5925aa533026c0f190d1a1a24a5e86f80bc8dc71b8c05e522383e2488c05f5133823a44cc24a529580620852949c1e721a14a461d787578eae1dfa947c13708554a36096842a8e370a4c38d8790a517026c04c8b7aa5130c2c184845ea50f06ec05f52858b5e0a4a1bcc3790302118a91bc67503c6143403f87b08eab48dc3aa475b8dbe1d6a941c6d30db14a0601884c92231441e0969106a4ff05a422a527d8f2a1e1a93dc6bd0e7549e611080310d42) (q (ReplayFast.packedGroup 6 0x1a7e8d285d687a7040409d8a46820304046c883d309de1a7c6bb874b1b72312c6ce844307da31ac4888dc50ac60f74006800506da1d243dd4911989636743a58db902023644221869f1aee0fb41e98c6b227e34ec488828519d131ae277875f0ec21d3439b836d00061eea488c69f1aee1d2c6dc8c4b1b3a0fb41e9802901aa2442625c74b1b720f4c34f8d770912121c185913b1a764de4674802907f6034c488d1470f751d2e1e981011b221a7c6bb84ef1222121c1cc8cbf00b6009c6258485030e31ac9c48ce926f236741e6823b0e960db2635c487189612140c3869f1aee0e6465f80270202364402d83d30f761cec35e823b010d312e1cc8cbf0c2a1a7c6bb80270202364402d83d3097e13bc28489110cc2196431d823b26fe14546ce879d0f46440c39c836d079a1eea564c62118a91a7e99c8dae86af0d5c880440b8d3e1cda1e9c3d3197e0e6c6e043d39b8204046c881d70cce121c1e983971b720e4c6bb937f1b3a110c0c883ed19d2356c685829f050a2ee41468d3a832301d40e481d1090e03c40c881a908860fc456043d39b8237142058db918964de46ce856307a6121c1ce8d77004e13041f983170e6e1e9c2c986151591312e6e28ce9004a31ac6ce8d2b0d9a1cdc7c28c4a9a5700947764c6b98d6122424383e5019a0e740828d770d9a1cdc7c24c6b87fe312e1ce8d76881737042058027072635da205cd2b0726312c6e28d7707f2130418b87310eba440c0808d9100b6158c221933f06d20f7427a80db020236442218dc51aee0fe44888c6b0cb21224333840b1b5e178421b440b890e0f0c1e28c51137219fc0f8809b081644b2695d18907a51f3611c87cc8203122424381011b3a122c695837f002e0f928a3d34b0e7534ae0808d9d095e45fa080c101070e32fa62ec487158e11b462a410193ae34ac0808ce9070a370411c8c5d1b72451c1438dc50c420fbc59a5147820233a41c28c5d0cc219646264c5d87a60404674838518ba198432c8d85850e18ea62ec487159304442424a4f8c4e065453649d7890e122c413c0710a0a0dfa080c101070a3702080c8271592009406a830307ea04048a8482783220e0c6dc440d8c2a1212205c40d08160ea41d391088d93004404843d39b5e122421c86c91b220f4c1ad8d848d930e0c4eb43d392221b246ce8a4f1aee317465f84891b5e10e41a289d707a60e5c6e043d380b6009c18184bf09de0c4c398873922061edc1b6831f079a0f4c41386e4949f0e444eb46c98d92317465f46c9890e45fc257848b09120f9400b837f1b220c0425580130e1636149bc8ce907ce34ec10380cd13ae293c30a8485030e009402d80ff0d921a4c0198c9498bb0e644eb4c4ba6f23672527c9d71896120c5278ce907320e4465f8d772712063c4ea4c4b949e33a44eb8a4527120e446bb4a4f9222121c9bc8d9d1896293c1e68a449897312c2ce8a478cb2122433385e1148d313e244848726f5285e244848709160cec19e84a900220dfa4ebc6590cce275c2f08c4a93af36e42438a17189e275c2368477149d313e2448c4e942f36e43308659091207240e882f903560a141618a17189f16745234a17890e313c5128a17059a293a627c46b08d22912625c489148f10ec6d74a398142491a4a1c51d0791244648889431b72291c51c4ac9870235da523cdb90cc2196462e8c4f148e29261cd863e948f12246dc8469090e11d456481c903a204440d44a398912121c2348a46928712242338daf189610e41e18489091628e45248527078a4e1c4a14c4b872235dc488938919d24de46ce83f31b8a36bc243838307320e5c6c88cbf1b8213bc01384bf0222312c24291b10c2a0d1411d87da9897121c0888abf8b3a1212488cabf122235dc1c88abf890e122462586610cb207240e88db918ba11b46278abf228e36442218d9d22fe4de42b681a9073618e28a3cdb90912121c625846d157e317462786610cb207240e88387070a06a4626c2870c71244648883831b21244623384870912312c2458c3b12220d948a38c4d0a4e0e5c1cc8dc1197e4544013873b0d7a4e1c33f808103ce4e2e9c28490a28f151c1cb83991b8232fc013823b26d93176244848708d611cc6254c4f8912121c627846918b904068a38100a7130ffc1fa8dc526fe3672394c72905ed4e1e33f8493270b477c2a951eb8d721a6a394d1eb0e514dde9bb8cb8a707122424385610ac632d407183eaa7031e9c3cb53798912121c9be5377a6ee008c6375377997e4ddc25d8ca927020c54399879526f217142e68cc5050e0a0c64f8ca501a6467409d9182a70319643339381193e4e0c8c182870bc14e0e9c08c9f0912121c143810d198a0f941f98cb4a7030ffc1fa8cc5196a4dfe2b6917ea6fb038c1f2537b861644ea9bcc4bb194613242739377869a31ba9bac5a7023a19f415382f70e4e1b4c3b687bf029a10541a585d6a6e72b1c9b8c46b15814dbe308818305894db62779349897e4d2295ac4730b0e1f4c8d285d293af4ad44eb536b8d16179a2f4c6870bd14da693a84e4a6cf039c8b8471b806e084a296c213042a14b42d4871a9ddb063c77653658c0a11729b1c625158d4d86378871104dd4d7e02d8082a6bb05e4232535b887e16d421c5359899200c410947b780b61eda9abc4c7069600cc19147b789de0daa367d0eb031e) (ReplayFast.packedGroup 6 0x1af43d080870a2a061c206400f806a012c27985cb072214b455b937902021274180805b09de2b046b68287020244b425b86590912199c2438d7d0ac635242f085cd16722cfc44183d50dce003c0188cfc958304042e58035009613cc55b84ef00b614b425b8487069a1eb43ed873b0c2a1af404381870909127625b849d1ad20d343d6873b0e661acc3ca91610b8a36348c1813b268a340255bc2870cb2199c2f086610cb2121c31d8ab70909172e2798035009608ec2e54ab78222460c6d945cba6f214b41c881010b9635e4143809f1abe1cc48748d0f19324d4426480310f230d34991476f958a01fc4de46e1a4521392296c3910a591b5e26484e48b9712ec25c85c7850e35f2296c027003e3212279c397006913866d385cd1a9d128e27f8230813f196433385e10626027c1a291b087b307cc34182f72246472a04fcd6f1b6e32746cb404b806a336c04f839119b2009c08084bb068e0c4c3989103072e33b43db83a900b613bc1b687350f421cec359873d0e92318c233848707b2061c0b484850c2a1a8c03f8c730066012c19281e1023a1b848de43d999b2009c08084bb068e0c4c39987950e761af43a48489010202cc1ec8547078613842e2843719c50f6624583c919b20c6c080835f091246240c5843a813f00d404f839119b1035e34983d90dd1027e01a8cdb01ae3324101830102021d2425d8027088e0c4c39c839719da13bc372856122fe337c1e8803519b6035c664820302021d2401384bb062e1ce418086e50bea027c223c34d18e5027e66482030e92009c25d83170e720c0437287312206016c1b587330f2a1394664874918c615242a587330f2a1cc487484e70b461e3439283b1013e028410940d7872233640808c73004e12ec664820300b60c043a48c6300620d3406b831319e21cc4399937f21d2440c349879519be08541b6811f01ba139c272932309ea19e429640d7897200c400f805b069a0c4c398873321d2440c3ca821504260db41b484e709ca16a4050852909ea172c91c83b0806b01d408081c903a22b0406b8ce519b6318c0d48cf10602016c25c8d2b19b2009c1fc83170e621cec39990e922061acc35e87950e9200d41b684a309e613d46648c7300620d340c6869322c2013c10a811f0b8e17342e586d7029100d63a483f90972009c18b87370f4e1cc439e830118c612242438443088e337c185913b199e081c2b292d90b8e172c37484f306c61e343b78791081e104c1a3803506451e46244848b08da2ada3a4c4c91991111632c86671b5d035e61d8ac101ae11149bc8dc51b6e198432c84871b2e0fbc22183930c722b246d945dfa27e36da222cdc51b19035e61d8ac102024de462982fd0976009c06b84451b12364c1f68563062e1cc424e86e9040e0a04699449d89923402222c10109760bf49bc805b0bbe319c6d3849d07f20d343e384450e621cec39990e922061af43ca836d031a340c264803126a2084c18884e709ca16a4294811b0b9611222efc02707da4cfc3a48316893b4de4646418b8b8a4b8206bcc3b1582177c629810126f2127406b8d891b4e016c27784f309ea3684646802709760fe418b87330f2a1cec35987310e7a4de4633848b069a062c059855d07920d6c6c08033064a139c02785c70b964c24961418b87f2111401384bb062e1cec35e818d069a1ccc3ca8c670102062c98e93270b8e172c0179108888b0d3425d802d1afd035e2508c3b1582177c6298027020212ec1f683170e621cec39e875d0d7a31f46328d9319160d3422283dd001a002c06b80db0f2214ac0c68c271aff02d49934c278eb60eba0c6c027031a02dc0404791890e122c9ab8791184d11161a68c65004e12ec1f683170e661e5439890e9093a17e42228d0100624d44109831109ce4c9c27285a90a52046c2e580b5016e44223c8c35b1afd1b5e36b879086430f54190869298fb30ec5608c53004e040425d83ed062e1cc43ae8c9518fa350e1408d429a5f026c9114c7d958230ec62983ed004e040425d83170e621d7464a8443090e34bc63e834d185531f61408c7c9a5f2b0461d8c5307da009c08084bb062e1cc43ae87330f2a12741a284e70202173464a82811a5d314e0808d691afa314c2e68d48a25b132467e4c539afa4de46b683ef0886196433385e118a51a761808c9501ba1a722efc5df1add314e2438c528893112422391088bbf199c56086590bbe30ec0808db7225a44fe2e68d54a25b36dc01384bb090e0fe418b87370f4e314c235859498772b0461d4eed869a324a61dcc3b003e324a61dcdbd020201d461d83a31b56371632c866706ba36be2f091b0987730ec1c98d72987737149bc8d990ac636e425c8d8f00b60c041f983170e621d743748c3b227e370261dd3791b320c04244848b1b5e0d8c61d4dc5840e37061408d369b7313246834ac1850e2b026d7c3d50d26341c0188c929b3b15746c8c4ff0a3d35de33f91e69a77477c2a84ac1a6fe01d40e481d1090e339466d81a919be110c6bb8d3b158135de0ca8ce49ab70f148804d3b87da3364695cce319d346243a54cbf88ea299a64ac443227d31ae2ae851e98974bac93d87ba948f1b7c3c2848e87a700dc266832282030f4c0808d5b192a050c1438ce88d3b1d8434e474b89121d2a488c489090e0f948bf801309561c2a3a5c35d0871)))) (q (q (ReplayFast.packedGroup 6 0x34b60268d2ba2721eb2691d1a50929347e0bb82c28a9b1dfc3d5854c9a3b1ce401a4d198b521c5467f4d138a5a0132687c1f7034d342e9b483129a0b332c9ac4d0399960c4a680c4ef0fb533fe3de85d299fb25344b582d312f5012e181804a8d3b081c34e4cfba6fe4d9a67bc23b266933b60f6913299d707a49124131a2fe04c23edc4bf0fb511ee1f6847a910711a4441419188ce064266fc67325691b3e25e86ce99b707a492f4cd98c22482a3bac1e70ee92f0e0f88bc28bd30bac2f44cd5804e0c5a351c4bf0d45333e11b92e8990f321c6b24ccd83fa0552664c1ef2481331623891e2998311c48c94c9f8472327a65ac133053d0dde23f8376996311f49004caf88fe48ba3e4c60f0f9132b617e91508f8f0bf43e34ca98d123a2a652c48721a9328e0c58d0a806b12ec01a4c9f80b213c410f4c9d88d2472a64cc5c1251d322e2d48292991312443ab83b098fb426c8598443214511860bc846098ef421c84184432101319e3048c6698e700ec19e4c6f8396070c0d44c6782f20f7c23f846098cb133c19f4c6380720772629c3f907fe3d8a626c4c9042530ee1a683491f2920ae0f581488eeb11b4248475f905612d223dc443192a11ec3ba875e984f11d47ad4beb8a7612d25e1c099252e124a59fc50d0cea154259cc09b0a4e0ec2564c06704612b0630382730586072c14c4ab783f20be250bc527270d220e8dd9267091d1f360f892c68f2f19ec95947698aca09b2365c67b03da1da496145cb8a4e4a420c5c00f0b961d243e68cfd068e1e5c25d83150e661e543658d05233a04ec0c591828f9b03c46748d048f2f00a400745cb8f2e172c67e83ff1a25172e2e5879707ea33f23cbc39126721e5c9bf8dab07fa36da3cbcdab07e2365a3a5c02126251d2667f800f0e922444681830318ee03c41ab8cfd0f8e1ccc3ca8d050e9646248c1474b98ee0d341ac85c522c11d264888d0307ea34148768cfc8e17032428946cb81aa034c3658d030af233da373c345086d1b2e2448487019a03541f58d028b974dfc68145c78d561b2a1acc4c91a0a132467d849706b2313c63b800f01e2462468185c70e9644b22e3c0d507ea33aa1acc4c9098e33ec2c5874919fe132424b84c30912121c245833b0e1633dc63b834506b2004c0698143225a46741fa83e51a05162e078800e8a5b43a435444f38062139c34a8212893b019c11744458d661d0a1ead38109c5003e1ea839907aa003c64f810103ae19643338ca9053e328c14385e1198a11142e68caf050e33149bc8cb5093a2ef41468281194912761f98cad21da32e2222c31b1952040465184c90406127466084b726f232d418186590cce178466285cd270632e48c1844502760d1427984e707121e4c65884ef0dd113860f890e0893b4ddc1ce8cac888f081425b930687ab198432c83d5088e313422383d5093a0a1c2708dc90c4e36f2279ccc1195a31bc65784b7262d138631286231b751276223800f0202196433382870bc212746de8d570b9a355c0eb8667053e341c5e4828d1b81127632c8667050e1784080849d09e64de4296858b09c211a462d458b888604042c583871b25162e2e683ef18b514b66a783870886352a279c1c90cb20be4143848718be307c9bc84e109e6358c1f78c5489e7075c333848705460a7c5e1449d839207442438cc5195206b42e68c5f08da2b52223cce507aa33b42238cf10c42198432c86390202199c24e846919aa17842e68c5a893b33c408086590cce121c66a85e10b9a317a223c3d519da003c64f8ce50cc219640e481d1090e0a0c66782c3035618fc3138beb05623334033822b081b094c28943d5801e0e6c9bb83931959012e06e85671b35003e00783850095027e0ca80868097003c08083d5081a027c4eb8ccd096e0e2466c8027088e012c189409f82020f54206800f13ae3334672809f09e208e425b8027088e189c3ed440d87aa003c1c1840c809713c411c8059004e012a23cd27522c110361c08101096e275c20684791a4e347417e93791a460fb48a887370e661e9c3ca84f30ac61272279c9d7020214b48b092e1068a285c68f449d8c42162a23cc38102024de424e85c702020e049bc849d0a5a12dc2798479050e369c2b38d428a5b040426482871a2511e601382fd09e208e410287890dd243fc35c873125d611e48a8449d89e2081425b852d05fa12746dc8d9907e6158c8a191508a5b13c411c8205096e35b4896852d1ae510361c08101096e275c9bc8287081a34746b6912d1ae635f4102823909e214b618186210ac643fa206c9d70b96103469685cd1a311036206852d09e5172e1a28347069a285c644452d89e208e401384b70fb60c4c39d86bd08ee4baa279c2871b79103611c802726f212746cc8eed0ac6103224ec2fd07f21f348789150881b13c410284b705fa0c4c39887350dd21e8426a851087ab040467683d5097213ca1eac3d5003e32621eac101001e33b41ea852d062635e427983d5071210343cb87a71b764de46d0856307de12742c8452d99da0f543998795081b10342738d5f0b9a13ce1438dc8893b17346af440d8992343a1eac345142e361c1a58c98813f0e0466c404b890e0f5201ac34d0f59003e025800f050e322c01a804b09e6172c55b84ef00b64de41c8800f190a14b408084b7090e027c1eac73b0e6a) (ReplayFast.packedGroup 6 0xa945ce4d63a5e2358c4f746eb854a1baa546d3d11519504e0f582a723bd503e07383e4a7c7504c53482c915314f4615389cea737086451c5399a33a137c9c2533589be154a6b4c665099e4cd49ea414f8cda19ac0a747479ad2279a38ac7150e8d47de7aa83f31e793c7e1468f1ea3eb00cc9e851df8d020bda38ad3e3054e1c52899d18313a7477c2a7454589f2197c32b825904a609744e980cb018a03241e083c5072e0e149cc8545099e505c8fb9133283608b48fa51f7a59a433c0ba8173014a0072899c4f90a121484332940f283608b48fb93d70cf6479c9cd9132a8430d24773540f94523084a06c1ed1aed4e6e33d8ca12735309e07c8c26a7372e8c554939b182144ce5139133143d49a60f0926893a7097412984f913a6031406483c109064b349cc8545219e05d40b984cf007a00724e9c25d04a6096427c85090cbe195c06580c907820f141cb83852732505ca0d822d13a647d6a008155050e18f24e9d3d713a647d28fbc29f2436072c03951f5a7ae1994a06872b0d0647d24e9c5210cfa47dc33e82f7054e503c4e9541f8d0650768fb9120a837197c32b863d28330a0c6e254178cae1994a0ac59d0bc1504e16a82cb160d37168db8dc522e950369eb940d282648948cd5413951a0b5497889eea8231a042a8540d85ee1a04a06540f85aa0b2c4f149d393a644cc4ec540d95a20b545a1540b860e0c141af4a8d951a0a844ed4a1b94360a845cb47478e8e20c2a04ca5505422f22a03c46722cd50169fd89aea80702849f854018396074c03990d6a7ff10b447353fd806e08529fdd3f912aa0b4c4cc46198c321e2a9fcc2cd05b2254a9fbc1f309294fd63da8628a20f10c488353f381da0fa2981c11122f9482e139920b058526564ca9303054e0a944c44995935a25241508994a7e319dc64453ef83e21a7a9f6c335007926462d38990a7d70cac01e53e983860a7a9f3c347266d273e4e882a3139d4f9650882a314054f8e38a82a310391d1e47782a111810d4e3a38352a7c3038c08953df85c6352a9eec46d18390296052803ca7b7007c0108e8e941b28341518a2699432f146504f91806600c47c853d997f630d41538a30a7af07cc0f381ed13a1421e8368e6f0692421a615c46d08ea30aa9eac4cf06754f4e00890d900792ea608e811b17514f4625d8d2ca79f12fc6965399895a4e629e6d08f069241d29e5c06500c607729e4c39306bd4f1e01c833ea2a3169c18e915108294f16280822ea78701b40ee40ad815a00f2946c43125194f061fa87c6a747435c9d1801ca77f04448c353bd824a4eba9ddc34d1bb94ee600b8112a76f173485b53b582362e7a9d9c011067d4ec623a92b49a97352c3ba53af88da05a474a53ad8a0208b29d5c6a70f714ea62c386eaa427078490953a7854a0a9c5d147bd8cbe195c31d83a10c791c6613d8d1e8e2b208415288b28dab322c38c87150f021b543de87d302920ff42e953a5863a12543ab9218a74704340aa43df87be15ea9d0c09915bd4e7e25584af0a891bae08d85a90dd537160bf822e8db3371436c539d86b610b29cdc11b0bb14e6625885448097081c02551dba3b612429cbc1ed19bd4e5627c851ea72705dc13982c28f1f33142f887730f1d2fae29f8beaa72309ec161538f94d20b645a2538d8ce6161c2e9538988ea03e42479383a3b6051a9c0c2a115f54dde26f8084a6d30c2c1838877256e21729b3c6570cca4d2e21a85e684ef09dc14d533f8cae19942cc85e0a66b10a42128135067d4c9e58682a115dd4c8e185830708494bc699092f0a63b0c2c2bc84b4a62f205425a5313910a12d2042c2a3010917660f680f923ba468a2eac5d90c8e1752983c1e712a94c1623e8462a5d345c423252d983da046c95a47558142049418e85af0ea93e2e61d8f8aa58f120490351eba3d6021a375c6eb0ba54af633d8494a56b4774247528f84e63fc2941c1250825111601992e5088a013292fc7410e35491e33b847309211d563aa83b0a4730f342094bc5854e0a845e2522f823a47ca914c27322e9489613991752417072c14e46ab8236322a34bc6ab0d2d4806231845d02fa45c28d8c67b236147ce18e91e38b4e10528d8c1ed2111467633f8494a327046c0a451838cfe1232899c4df226545fe52c82d915f545460dd83b0a1134c1495e4d89a112362289fc009027144ee2d482a50bad44ce33f854d092944b69418148a213189c31190428c2f185c3c550ed95b60a9c4ef50e1830605ec1f450d587d210a2840c137053d3e5673e907b0692424a776cfdb1c3e0d347e14e5383e2125486f80b88e37133438d4dc98f021c94246849508ce06d48f9414f81ce0fa20a5c14f0366052a6e2c7171915370623284849b772fec5d582a1146136e662b8c1105462eea6d9d0e9189936be8228e43069a407234fc67b0d3d368689c80528ddb16a43768cda8d2b00c469644e589924d6434a84e49b2716a466f4d899ce2394c725469b9cb239fc1a38e5082e305c434d4d879e7e314c7b44d818b52046c8844d7f8cf635e60f684948e831bcc3a091169ad32c841538b0c9acb2ccc1538b109ac70a8c4f047478e8e12526afc34b069a414a6abc5cd2179352e2fe91368bff17fc3c44d43802e024234fc69f0929022635c86ee810b16a42eb40038112000c0424d2d804634b2699d1431f09)) (q (ReplayFast.packedGroup 6 0x12ec26090c4969712ec26090ba9693405c81683f51e552be6841904e915f16dc14e427584ea0a6242dd261034d09a69a6821284130824349426798ea2d2c6988d751906351c2648031051a0854378871104ce09a413580d30aca335c1438d7a84cf099c6868d1b16960ac4698426798ea35d42648b4b1a62351c1468c83006208543798b4904060bb4655933b265222bc13386a10602216c6b38219261a346a133cc751aea13245a58d311a8e0a346418031042a1bc43d3865b05da19a413380d319ae0a1c6bd85e10b9a12e457c82d10b1922be6559329267631d46ba84c9169634c46a3828d190600c410a86f304060bac32d82ed0cd222bc35080d319ae0a1c6bd85e10b9a2e5a5a5cce51a8d2d2663a82ed05de0ba46a38b4919ca34c41468b4b05922b5a672cc7505d60bb4679856f05060a046b593291af6335c18180d507ee00946418cbb840600c40a192ce9693351c63a81d505d6071c17682ef05d22d245ac828d054234c44fa828102a9324e012818f010d31a615089ec989f0bc46b149d78cf651e23aac5310ea91b8e2ce921484db132414684e70f2643a40af8215001609b2188d24d25d504f66748d73027a5244649413d827a003c6748d7319ca0fd46cc8dbc827b324c6748d73020212ec007802906261cc462782fd1a0e04f46c789d7070e349c65d820500b21a4a09ecd0719d235cc08084bb001e00a4189873121d2313c1ac82fd18d2328c101831104261a4c696813d0282026402d805f0dc536669bf8d989b57080c6fb4ce98b1633a46d54ce587fe0fcca478ce49a0f00c46835491869a0402a47d3791b3152361f98cd5232e140269bc0c90121313e06a80d31a6e313c6cc5083a11a0fcc84143dd8ac60f72891d4692246477a93fc47124fd1dce04c86e28c8b191c32283cd082611543b5c7730ed5522e17785410cdd521623e837883030604a4250f9825a43e25d0c2830585282e5d082a70546282a5d0ca25054a2e821bec609096a0df42315487830618341f39486a913060ca43c611058552160be801ca42b1a142f146ed854a1bb2306c18324291826304860d0969155e2ab866e82d7004c089405da2220174110816b0d25520e2b3826ca90313bc1b6547f803e013236cc4c900621cc43c890e925290146219805081a346749368414819f034406780d30db13f0617685b70cdd3eee2da85e09c233eec7e0834b1c2151f62ba85710cdd16e62dc866f0aea10b2a3dc56b0ad219ba237c5f108de18a28dfc10f239d355605091be9aa735546a981dc8e4b1a0c39254798e561e0492b54778d021c92a3ac5b30b6212d2938c1ef054249c466d54738d1a2ada8e8c68b23a216c42cb85e0a8e3119c1ec46f5a6be1bd43db546f8b6e4822a36c11d0b4e19f417b87270da61db43df882b25860fdc2e951e3823a478a8f2d1e523bd51ae3449414a8d319fc92b417180ae05c2a33c6850c71519633c92570efa1dfc3df87ab0ba2193c2a94053854e4482028c5b508550006029800100a1518e19d93d52477134433750af87da0fe4857410b82160bbc8e781dd02ea48ea637cc6f260500e601c833c82af055c0d454618cf24cd2a2fc2190211517628f83a28d8b026c36280bca8b741d41f89066a8b3353428f54578ada0f8aa2ad44120f9514e088815aa8a321ac00e544f8952147aa26c4fb0a3d4e6633c9398a83b19f4392c1f32839042651c92490e4a1c1a081c109000a040a7f5c0d501a63faaa25caa1179a0b4c60554498cfe19dc6114aa788ea11a45534acb88ea11a456550eb897a43aa367c0250d9d1f6623487d884ef16ec13b46ab854a1aaa90cc53124311c663058718a58f181496354478b8242021bbc60d06ed035e18180d686430bfc1904d9b840e366aa15d42b23394e0e0f69382a88b2a8c2368c0e97f311b45fc544387ee3b6aa20d0af07ea3da269dc67f1a76460a8f0c67f23c2154267bc18f19ed50fe13991b6a87b13bc2788faea8770f6458653b183ce03e49d852b583da4ad2a1ccdd3069a3b12a1bcdd7068e378284ac34d069242529bac1eb26e950ce1ec8b10a82f0ac452d539fa7c62c5a952cb1114c60b2c581511987f20fb47365035846a298a794c1ff22e537de01b91189b0b3c8c79983f31e5131967d483f71f35281e50383ff07ea40d2503d01f07ee4052335c5630aca38a22a2c5451bde37d41f98dfe8a8b15141ff83f51cd9151672883f71c9114062b18592884b10fc21b812d0859032e2a2942d078a032a0a7c2a3140d032e23e825d04a603242a294170c2a02cc336866b0cca3614880815b019603141e0939f029e31942128d891ad2422c6fb93c50a0208b4008801700da4894952508b896e12fc8374df7a11637746fb94331c31422e9ed908b1dba493c7de469d80c21a728fad0d702b936863d680231b4142f683890bd07e64292845cf91279d35a6838908b217247d47394c6598ca35a400983e8a86b00cc0188e9ea82f505ca1a53f38af24fcaa1ad4350a8a36140fd83c52835361632f86571b0950d61e2843ea8670094927c4f1047201649278082a863234c458942f85460f62a12d425153e2c341678bcaa85b197c32b863ea5e34bc44f2542b8cfe4e129c5c67f271550a61518aeaa84f10c48975425a84a0b541658afea84b297c1648a92a84710dc8a4541b82aa056c0968436a7a3) (q (ReplayFast.packedGroup 6 0xd2c82852bd908e346695e8d1902ee232c0e693010ffe4c340f893090a12147448b867f23ce0c1c18485210a4e0eec4825309860a0c241d1530190ea34640bb88cb0592096447252bd9a3205dc4659301257a2392980c0751a3205dc46580c90ffe4c0412b8875113e086490f83bf1209487e931921f14714c0668c81cd01921ffc92589170cfe07c403a9254a4970c1c18480990136492a68cd30b105207b49849329119648a48ba88b9254e2394980931f0d06346298fc6070c7a1a1c48b912322d61ffa68cc57d0b3a246468c931ea6534c2495e9321a54e2392321c0b10c854c2698488cb261b246c1688874a6134c24472930d003212c4128822ea63f098c13986ab11714c361628653156d4c2648d930b261220a2985c1f5022206aa984d289122a11ac1ec9301854e0a8448c88b925e316dc139829aa5db09cc45752cf8982523295ec2c910e949ee45c92b71225492e4828643113d478e12a822ea3b305cc08781aa8c6b1774348462f8c6a18bc33743538cfe137c1a9517980de0dfa27cc4f909f619ba745c5311911370e16a89649b6b194c2bd4db18ea648626d4c56d07d1365633286570bcd362e2cb84b49aaf355c85c4d478d1a351a69ac68926a53496117822b1a43140c1614d0d89a216d41a14cf5850e1792670c5b50851333e0148312996f130425d9046993f009c647c4bb0992342a511c7b114452f261588dc304412e6609685b5086610a25cbc09b23d21d5ca3449cf89fe2b22351c1f12579187e2b2826c8b2347640814479869a11e401a44cba6664d521cfc03306061cf434983d725c90e76066840907d501c60388505045d0c8621a815a85bf11d41ec420d82364c7c3554209846e145437b914c820b1a34745409f813e34d4082828119c104160828da9013e34d467a8d950cc6196c0e381cf01e2064c1f881ab050636d431e9362820b04141c8826683b32e641648afa813f04141338c7503aa198c0ec865b038e073c176809f050e36d46a9828d04120e7c1ce8cb71b6218ec11d862315f5082663a81c7039e07540ec809f1aa60a34334865b050e178c6da866305d60bb41748da90c7a18945e48ba517320a9c1658a0f277e2a3a04fcc750406198c175865b038e073c17682ef19c2034c16f8da90356064c1068d2526164bbc6868d8b1b6218fc65b830100b608ec3138025013e2a3c53f82090d69083663a81d505d607640e381cf05da0ac41068a8085bf0414133839f19c232dc0c781c7039e069c082826718ea07540ec82ed1aa60e741468db10476296204fc05b013d04162658d3505be33841908075020a36c49778d2505d6071c0e781a7046a063ca0b44cb85be33841908075020a36c49778d25061a075417581d90cb6071c0e782ed0cd20ba41418cf51b6a47246a981590bc6069c8bc8235031e4c844e742df864204146d892ef1a4a08d41408d35056231d40ea82eb03b2071c0e782ed05bd0c860828db125de34941868c7503aa0bac0ec865b038e073c17686690ade34d41588321050e354c2f1828d26022e5a190c1051b624bbc692830d0ade34d41588c7503aa0bac0ec81c7039e0bb46708d5302b20a345018143191d082e1fc8cd4820b04146da820b050634d2105c20b1a4a31d40ea82eb03b2071c0e782ed046e0ac416fcaeb041b0a346a9420b8416009c6868cb6841704146da828705de0bac9858d8b19c2034c68682fd18ea080c65b823b00b6063c04386b50d2600c46474105820a0fcc6ca8cf51a6a0ffc67083f91b5215f42848c7503aa198c0ec865b038e073c31d820b196e34340d28d250562354c1468d20841704141f98d950c4633d469a84bf0476082c6c5930d1a4a371c37b8cce841704141f98d950476009c31186630a12196c2be863b19ea34d463a81d503b2071c0e782ed09de016c35187db0f461aec6a98083051a323c0ae8047141d041625f82fd05d60bbc1058d252616362c2778d0d196e009c656805b0e621cec39b91030da21e9c1b687b7193e33843ae84ef18ea080c16f820d1a6a33d46ca856301aa0f6c280844b06421ba42c881050b4e478c30f84cb261108360af82030aca034c3748693041a1da264fcc7504060a0469a8565193d36b625783e88417082c69a8565097e36b418b8023191d36b627884bf05fa31d41018731193f1ba42648dac841713c425f830d05fa31d4101828119ea15bc6708d95004e016465680d50ac61cc434991110dd2082c64f52218912492a90ac57304fd06d62b180d525d903066508a50817702ec0da80c09b0b0b9408d86de947f072c16147658922101c3b2877a88af124493384568f6336144f5825912821ec44ea807f04a227ec5e18d1b147d44fe1ad83ba947f2854233846d19b228fa841c67b277937de30593909b7b14c49f84d998c0e1b0a6c7c5090c751ec63d8947314851ec64f592a7148a19cc0fc8ab70d1e290412887b113f5274e4e984929b0b096c52047b19b0a14a4286809903e20b443d892530922285403a94069b0b09644a04d7b836a47f43d44d7582f24b1c2409127071e06b26b9c57d0c7935ae24186409acf08ac03593c29ac716742f24d478b6e179a698c5291a4f19fc9c294688e1319fc3844d1b83c64882683c45b07c533a65038d8499cb0f349614cd781ba520a655d13f03b9020693d8080989f313c9784c83897e) (ReplayFast.packedGroup 6 0x2e403f886481730c1418580b906923b6a472c7d111e200644598483012122ce47287d111e21474a6387e3112a1fe404c82e7060e0c2c9b2930911d20efc1e181f108d2238446d88b31082123c0b487790ea61a9492883b1022a0c749ff48b380ea1fe43e888f10fc6225400c84b1045e219492c921f04322312410c1f101791f4645987d10c462082459d2671082119c235949290431f4428486770fc62254a48867723d21fe40f884910efa1b4c3c2877926c61d4c3fc81f10fc6225404c867724ce21048f182e7060e0c2ca63847f0f1623a41df83c32932238446d88ef075e4e9447392b7173222cc4108cdb1b0a011c148844d1c054d8e3e888ed0a1a21928f4c8e50fa2142433b92671082478c3f1889505ce0c14183830b26c60f1c4768529294611fc47483c50782236c470848d1b921df43bc878d0ece1d4c2d0949923d2481447788e7173210b44108115039607b43528d0f089a03c42025491a61201d49b194cd0ff14d8e933808f10811f4693388410fa24a24474846b298e19dc8f187e3112a0b9c9b1945da99e1e329b1d26710821f4494488e908d65174476867723c65264477848d0ef61ed4314857d26c51f46a63945d11da19dc933884123c61f8c44a82e708ce1f44a48862911de15f4a6887790f164d8e2d09362a9a3119c33b945d11da12440f883c70ff11f4623386770fa2533e3c0848ca99b026494bc1f1252e1242a2ed45d08ce1f8c44a94c98a5234eaa2ec54724ce210494488e908d6532430a9267108212c41828309011e5172a65c52923c153263f188950a5252fc3fc51e386120c2c2f991e2a4cf531c93388ef0ce652643f1889505ce0c2418581e708ee12443bc87810f1a15dc8f154c78fc62254294853111da0efc47054a38fc6225404c80a10ff24c8e1e088e0a4cf0c2418592670c1a0b4c462526791ca11dc0f381870c2a006c1828307061623a42428cc511ce4adc2da8b9911664c8c4108113023610bc07c8f471e7a236c1a49388998b11dc0f38677198a499c248549fa93e528c42a54c588724d6c21647e384a61f8aa61c3050612023ca60c483074552fe0f891e0a97b0c24185816902ce21ec306885e905b20b4306881ea9770c2418588c70c1a23daa5cc5a10f1552de2848550a96b1fd495b8800a967070417c54b18cf61232a57c7ff08ea11a4a56c7ef2512200aa55c67b0cfe24aaa54c825257e20baa53c1f11aed1f8e12887e2a94b20f495b8848a94711b4494536586120c2c9b254a18a4e35daa4fc47708d6212aa4ec47708e6211a98fc847263e210aa4dc42f0b6a4c8aa4cc307061616a42d388b3256e239a523cfc10b6a22cc4738125148d525e0f8848f292b1dfc86e9262a9274a24474549188fe23a4472858708dd523e11d9262a8f3119c24747e384aa1f8a844d39911dd1f8e476909d11c21fe411f9479079219fc0f885270fc60bec1828309068a42242e2940b085e10d424a91e72522239c41088e50efa1de43bf8509007e010c3b3875321ba1eac59c92630aa60c7c03a805b096e139c23c83a30f26119c34980f5079e100a844c3450cfe07c429387e305f623bc844813b2906239c2d3849525221df43bc877f0eda1d4c86e8b3924c600cc02d801f009e1aa4472948d8d2604841e78412a9070c1c185812d0862109a844c8ef068a19fc0f88305060e0c2c4108d7f0ef21d4c59c835f0876102495b925f211222caa3cc7f911da4274470809b282f07c405f9329a1ba1dfca34530d88fe4a2284ec5432139478e46285f10c1a23a284ec307061202c41dd5091860a0c2c80c902f07e6410a843c1cb038606aa6b8c2a107b1095e95e8d7104ae0d14259932923c6421c848859f086e4f0a848c305060e0c2c84e86fb21224c341f9834921094246182830721214f0e182830b26a54276345813d251212cc00c84b1060a044498581af2666073c0bb85db0c2619bc0478539278a4ef47df909d073608dc83b53bd860e0c2c9a68347210a0fd47a3534da1520fd47b15087868a0c141838439210d478e9948257060e0c2c9a6868b0b6a10b40e581c303aa06ac9b182852512478a9c8d03f069a38fa8f1c13d0966006425885590cde184c8f182bea70b0c1c184853707754d8e34585e0a69b095c1a284b3060a0c2c2cf934d087e4d4e850906d07e642da9a6c4b30b3e0c1c18592b7003607d408881ab02ee09fc1445091a1220d2483c53298aba4ca2847c64124a20c1c185908ea6670c1418590a120da0fd47ad5329860a095c3208345060e0a1c2ce9187087e421a84ec87b0fe2217c43b81f11105423e2ce842484af4a24182830908e611a449486870a3a0e8c31f8075011e0efc303880310f6242446782c911d2095c4518219243d35c695e8309061635c4239846910aa4d944254d71860a0c1c84392bd1ae20f1c3f781f1091e1de49948307213a39541a6908ea13b0efc422830706120c2c1a3831d10924adc41e82e521524ccc84e4d71a57a0f1c3f781f1091e1de49948305060e0c24185906d20ca414482d8d7126660efc4225333868a0c1c184830b063a0e9c42492b7086620f442984250cf616a432e878b08ba112c42553298036044c1e3931f901e0c143f78047263e4ca472683f51bf14ca61f883ed1bdd4c7e182830b1bea399c1fd8e48a51305e4944530d860a0c1c83a8e4d2603))))) (q (q (q (ReplayFast.packedGroup 6 0x5a424787790f0a24843f180b9114e32a417380a1106223943524921896612c425688ff85aa4c4a478c51d0d0e0c1c185863b118319741e184248f9b24644938469077e2434259859f125e12142f883c7100e23043e689210efa1de41e6876d0ee211540db8411063a0f0c47f48c1860e0c2c95b88c10be2246423488070f9a1de43b88f5108aa05840b788d3211223c417584b1060e0c2c1e1843f084a07d4886865d2535422646080f1022220c496c825b0e293d463e6877f21ba1dec3da877d0ece1de417285f10cee24642348f510cee0efc4868919096612c42568397078642241f98629291e4c4a844c0f112320c1420392fb21113d461df890d12320c141838309061623c47a883f707ea418482a83a707861e2c2d084249ea3246447883bf121a0c141838309061653641e184250b421e2c1d38f3707e63d42a6cc305060e3d341f98f349cab393472a83471ced535e45a80470fe917562e985d50b52528aa6ac0b90e2a0f62a69d2a7017152d6351877f21ba07c4182830929a6225c920870900ea52d447c54d38d461e1439687e30592448446382d50546181c4219393116947ce3bc87530efa1db48f9831d03760eb2053c3070612029aa68c67b0ee9533617182e71125531e3be87170ef21fbca6394cd0d4a026c04c8845213a20eaa66c16102de20fc8ba922904c61aac41e54c785c20b9c3f1883aa96b14741d154ad83c207a43f753f5860e0c2c2d393f4a94b096c49682f10fc622b412c888b10121c260f88708a94722d426f88bea93312cc25884ad060e0c2c2d385a90ebe4adc40e549586120c2c3c585770be2224c30688a2a9271f3c41d82d3112544963f180b9115a096c892892ca74b14c49d2482d86120c2c4165491860e0c2c45b92b7120d4ffe183830b296923966c2811d11ca23029fec2fb0fce233448f85ad27094da60f384910f0a216417380991d2a361408e936891c30c1c185811d023623823cbc67b060e0c2c2e9879727eb16a44705385860e0c2c44692b711414d96183830b0b4e16a4a525363857e0b040e0865305f14d0e02980b8923b247495b88bca66f4fd43bd470f8ace1c3a053c0a707754cce2f985f1119d492e049924aa6471a042a9530991320ef444b5275a13a227a933c52912153d3e466860d123931de182830b18ee4ccc1f883fb20c531de182830906163cec7a78f531eb6110c1f68c768e2713042b28cd70e261ee49a1521f8b6e0a6a386c28d0e1a335a8f1c7e3113d1c3638690f519951c3e06e82b104de1c3c8a6440b88160c3a844c62320e13f1e0bb82be9f235254a344e0585ca0b841544c7d85f21c5263bc91526ca4a24a4e891a947f19dc9d746c5860a0c1c6c486c50032006c00a940b28a223dc4638a3f05020a0c8444a3f85360a6432a81c305f20b2405c48f784e60a6c14c865d147d23ce11d8ea48d8b502c45a86c51c7a502c182830b1c0a0a3471582810506151447a46c5a81622d47e3940b09620c1c184830b1f221b142ae83970a3e4d9447b8c7d18ee00d42638791205a40ac22190368d8b502c8f188f9060e3e4400c801b002a51447e38023060a0c2447986c50746119c90f908b0a1a1eb4480873b075e120c35988f511ee210c02780f902d219fc03f87d4a43f40ec8f4d0b91f4235a636c803491e70c1418393cf1ad11b1603a940b11f20064059809128a6208c0f491e9213a1f8c479868105421b128f4c8f90032006c00a94510e12225a8f1c01928163f1c183854704aa096c12e80b90ff6478c048945310460a8481c9021097600d493a9336a3c707bc00c801b002a514418283090746157c2338683092a0f643bf82a305420b5c86e88e6a11323c447a4fc7860a405c185830520c60c2482c940b0036005400c84b11f8e1f8c05c889704b60964a28822f11f21fec7de82192976110c11a8bc29f8f502c00d8015003251447e3882302b604448444fc785420a9c45a8fc711fd422616a88429f8f006400d801528a212c418285b70dc64dac480851f11f214348384fc38a52149c486909d114d34ae695804e9c07110c97c4ccb899a4ff2523c7ad19961c6a478c305061623be8e490731ec20fd485348e9850e06ba473c019096208bc47388e9111616742f088ed8cba18ea474c1ef05920b544749241115a224c92c883a91d30c14183801f047608d47e18fdb1f8e12ec3eb48e7803212c411784b3095a24bc453931319920b2403f88d324b2214a46dc1ef11b602fc049938491cb4adc49048db8eb2236a470c8c3256e248a46dd0f311312316233847708d652b2459c07f2481225617282e7111921961a287d10792210612d80b88fa3096405c444b8a1234ea05cc7d111e202e41d788e881731f8c44a88b311c2028429888651082079c22580b905ce0c1c185816908da123c3bc875324321a9418e811511ce0f1c21688ed0b6a4222459c3c10171219605c93230fa223c43f1886511662312432c7e3112a028429887d111e202e41e394c311da142433f886504321c0412148b3803212c43fcc22f24b1112e05c83c511b50ebe23e936481731f8c13087e3112a1fe404c87d111e20b9c183830b0d0e531c4598467090611f442088e903c605a447283bf0786238446d94790ef21dfc3c087530d4a43741d883af022a0c744738489085a168432e8665148e23bc33d878d0896) (ReplayFast.packedGroup 6 0x5dc98545eb87b20a8c91288bc884f181c9c942b3860e0c2c46692b71161097e32e863c846708cc159842705a220e2119c5eb05664af49448209084e12cc12f859f055e006c00c84b10b0e11cc16685fd0fc609fc119900905623f622fdc2a5272d17ae233847f0bd617f410484270bf616a4168885c8bf7119c41886730be617ea418c2cd01721f8c18383090616148441888450776074c2168655156d21164039267113120c616688408bd7109c2f58209084e19cc2f982e3106117f610484270ce617cc17185fd10630f444018905299e1e34298889f059a1f8a401d09d07820efc44f87ff122e51a429491368bfb109c183830b256e17ae2f582d110ed17ae21382090fb20b4443d442784be0acc42a842704124fd448d82e30cf617ac494846929621de43c585fd121e427440188ac8bfb14c445687e30592222a2f5c25f05664c3442a442786120c2c2f585fd26ba24a2159c2d304be0b2c3f188ad017208240f3867b123611d42488779084e17ac184830b0bfa24a423281cd038244d415982f9219a28e448744278cf64fd4171878b1006109c45648038a6214a448783bf12591a5e34b804e84bf0ebc12f46ed8cf2137c37647eb83d6477a1e8c209060e0c2c47f425f84120f4412f887b0cf60efc48487eb078e200a3f5d2570ef244d416487e32736228a12fc3d1077e097c3f583c3108e23d416588648fd7120c68c425f8a3a097c24183c3211e1b1212fc46904121f6433d83bf0bfa0b8c183830b04be4d944228849256e20f4a1787e3107614c4a2e425f84be109e16587e284bf08243ec83bf0d8a20c40f382090cf605bc2fe82e30fd6097c21347eb841253443c281e702de1fac44c93850136361444247eb841219ec1718307061602649d781150fd652442988d4b0b4210b4654843a8fd753443c281e70cf605bc17185a91b0a352c2988ca91049109e3fe87f327fe32a405085311b021fb21e8c209060e0c2418594ab07a2245c49287d9123e1fac290890d0fc602e4452853112160eec1de81d3084e2466654843e921b0b2444047eb860e0c2c3ec891f256e22fc2d485fd08d217ee171945c87a352ac30a82e304120bec1e889150fd21fac4868909213a0f0445188030a5207c4a3487091a621de46bb84d509b617de3c585f70bf643fa486c7eb05c6149c48691350f1617dc2fd85270fd2185448c93f70efe1eac0f982fb1aee154c16484d5123b136c87f49198fc6228c05091f910f5243629387790f52468ca34884b100652dca6148e5822a4c0a460c11b2425229e1e6928287a352ac10483d1114e0f0446085270a52241444c87d908d21f8ca179490918352ac10483070616230447288ff8b4e16a493d48e58bfa0b8c3c58d4b0ef2211c9fb9320918352ac1e888a70bfa0b8c234848d11ca1de2453c5fd05c608243ff87d908d24ffc2d484570f161de4a5844578a4e14a43fe909d0fe50f460b785fd05c608240f894690ef20f442d3888308ad0f46a34877904120c1c18583d112264adc45c85a908af1e2c293852924ea24121e8d4690ef21dc40f8861508d2115c22a83d1114e1f9c46085a90f16149c2948907213a2282460d4690efe1eac3bc81f105f623fc3c58551270e169427784db0b9243fc89187090fc64e12453d4690f0a1de40f883070616229c47f878b0b4210b408a86df0132026c46048ff8a4e14a4460d491213a4e12453d4690ef207c42d4878b0a42149c29488a70fc60a8c89148a7a8d21df43df878503e20c1c184889907764c2404993771b0a02e4442cca9103520c616580b8900f149c29888a48fd70c1c18585a70b5224723e6cedf1dde0fcc78044c5a2264d3a104c8c10fd60bec183830b0f9a24aca558fc3110a1de43bf91350ea643743d582090f16168441888a711fe201c0f8914525a6026469884f10d8a02fc25b84c5084a0d141de84e7121a1e4c90c873d0dd216ac97248318fd624643e6892b29563f0c4188927110a1df43b387790ea61dfc86e87ab0f0a1cb43f1909d121a214c40388ff910a1de43e694ab12563f0c460820911cb1e2c2d0830706161b141e2842490a707cc23491df2822498c04d8b3925224e1c05f84c706c60d9425b801f069600cc27387d708f21e4c0a180d708050826442877f0f5643743bc8753123220c449384690f9a24ac7e187eb05f617c42fc85f5041242743f1890d10a6201ca08926316724e1c11d84c711a712dc87f485384121f8c41889270bfa234c2f8892f096612c4256916b11fe214a104c831124e17f446985f90be222143bf87ab0ef21d4c89a87cd12563f0c3f588a7124202e40f993231aee12dc4728807078224349248209147124864538831124e17f446985f1125e22143e6892b0fd62394794880691cb0bec38485ac91830b8417387e3114d221648c8831124e11a43e694ab091920c6418930d10a520c61d7892f06160c2430682d311a51f36184830b0f9a18341d788d3125e20c423f82d310a520c63e683af125e246423984b30b3e0c2c184830708ba23049e147cd877e243444287e3114e14c41738927106224bc2f886770f9a246423484b30b3e4f0c183830b0786123421294b90ef12216418892f05ae2212418c7cd1232249c23483bf121a0c14184851d07460f1c03a9497100d1f3648c892708d20efc486830706161f34241885303ce)) (q (ReplayFast.packedGroup 6 0x1efc1e3857d089f0e5c31e43c78baa0f1c2e843ad84ba082433d816d0756181c183830b0d8a10dc212843f256e168432a83ad08ce52c43be87bf195202e431d857d0baa113c1e3c2a329450eb60b686070c7d0eae1e0816d075e08cc104883f119e231c46494d10efa1de43b687bf0ea621941d5825d11a10eae11982090cf6149c9bb915105650d9612b816d0466082418492c7078245aca6183c71196233c46388d111921424a5584692306137c293854c84af0d941d5825702da08cc24185fd10bd095e0b6820904ae1fec24194b484af061c0b6848304ae05b400c84b1079242743fc83ac87570eac21b86c488df42741e443ab86ca05b400c84b1060e0c24185812d085a19941d583c9213a0eec1d681cd11090eae1d5830706160d94096842d0cba195495b816d0a3a21040b6863b08ce05b4119943104aa12c4a0c444f841219f42e887c307b71e04a5843ab82da006418283090756147404883a287570c1c1858365025a10b43328309079242741dd81cd07560eb61198209118e23443fb858511250eae1e4909d02da0064258888486cb10fc36242a98036044c98f424786120c2c7a7416d82da0aa412387e3060e0c2c0b692b704120eac227847329621df43df8233271a0a9c1b2864d0be220b409583ad05b21b1469d843707864c0c42643ad889e18741b2c209048e1f8c22783ab08e652c43be87bf0cf60f6c2e882e1060e0c2c0b692b70ef61ed43bc83ad0c521e2c16b84b70d8a149c295852f086e14441a286e0848f08241d5844f08e652c40b683650552091c1538781075a082433d82e104660c2418588f71126207c298920923561e3432e933308ca0a048c64365848e0eac227847307b1091e0b682090756113c23994b10efa1efc12382a92719091e0b682a90172096c12342a9860e0c2c95b8233041216842d388cd0d8a09cc906843a848f0c1c185816d256e0a2c12382a9027610ec3624247841219ec1d5844f08e652c43be87bf07b617441d683a5108a05b414587790ea644d43c084b30b3e0c24185871d0e3e43a488183650c1a11bca4a878d0142492490c85f125f2332c123446f86160b9c6d188a3079a4e121b2c23304120bec3f094cd11a21e3426d84d50bde17b43c3416d84120eac227847329621dfc3d5877d0f7e08cc0b688b10b524e3415187e30172224c12d88d10f9e217a0b6c2090756113c23994b10efe1eac3be87bf0f0219ec1d68309061618340b682e50b524e3415187e301720d943c685f104b6249459f887a86cb096c403416d86160c24306844f117a05b43f182d710b905b6259859f07b6082433d844f075611cca58877b0f6a11bc2f886c50ef21d4c3be87670f021e141d682fb060e0c2c44a888d0a62028492492190f1a0d941b185a10b4e168c2d284251176520c216881d022a07b436f844d02da10042028f9d097e00a46d5444f87b608241d5830b061208cc46a860d125211a4a58877d0f7e1e5c3b693f50966167c183844f11864adc49183cd2156429c209848511ca10ea227c2a3294a02e21edc2090756161c185830904662354306892908d252c43bc87530efa1db43c293f50b02162433d83ad05f60c1c1ed83c50786202449681f101362ce4293920506c6113c46192b704e6248c1e6831f2586104c4198121241a366c32e8ffd27261212227c2e5114e1e2c491844f2906361441943db84120eac2c3830b061208cc46a860d125211a4a58877f0f5612cc2cf8305060e0f6c1e3880910064adc46187630b9a42446748a0711321212401c901075a0eac259859f060a0c1c1858923086e0c7457c4763a7ea4fbc33d82a322490f6e480820907560c2c184823311aa1834494846929621dfc3d583ad125a149ca3043ad875608241d685870ec6243a1d6c3ad07b61d8e84e8209115a0f041df83bd101224b4480858589be34c21edc209075611cca58877d0f7e19ec1d686c5077a0eac1df8209060e0c241858425086e168432a8665256e17449c683bb29460a8c0e282f901710eb61d5823304120c24185890f119219cc3068473296224243be87790ef61e042f8876d0f7e1dc43da846f075a52442d383cd07a3104c0db91b2875b19cc17285a90ba21e349c685490546210448543ab84660824184830b07a2232c48d860d0ce624542f8890d0756200c48243ab92360c24259859f060a23fc4238d1907560eb483083970c46417a1d6c3ab0412246c18583090466232c306891508d652c43bc87530ee2480c0dc83ad0be2114406d867307a224343c58527122e14bc295877d0f7e1f9417d88f50b0a15fc37486e50e621d8c18791f307b523d6104891b0ce60f442e883c3068e23d21d5c8ff108e082448d830b061208cc465860d122a11aca5886730ef217c41e8890d0f1614c444f87e31a32149c48b852f0a561dec3da87e50966167c17d8307074e0eac493892112563d3484683c325f524ae10486730fca0bec2c2857f0dd21cc418b8cd50046394c12987fe924f0c141839055072e188c82949218be219cc01489210c520b5c9b649218b0a15fc69948ff86160c2411988cb0c1a2454104891b0ce611aca5887790be20f4448688ff0f15243617082e723c523fe298889f05b21f8a44cc30706164adc4618111106652c40f688e1054a47722fdc5a90bf522161179168906316a415185d28bfb) (q (ReplayFast.packedGroup 6 0x1a0429891e7233a1de489a87531aaa28e490c9249199608dc37c914c846706cc150816d04664274154809b25e222da154c1b3054208cc12382530fe909c60fb808f22cd08ce1198247a5e205b2119c88d013202843fa83c1116d06ce18583090c1a05b43f180b90d1a095c55b81b305f2527c0ff8847048e08cc138880905b61fc2138c1b9013222b433b82db26d1091e0b6868d05f2070c97642338fc602e412b816d0d1a2adc0d98847112a22e408d830b061218341198929275e096c33f892c846728fc16d887a841316dc14f41b384ae05b418583090c1a04ec2e2801b060a0c1c0898247090a06cc07c8f551e7a3d1c1f9919f269a4ef425d84c71e2200dc273879321d20a0c78f82148367006c09d811304ae0c2c184860d0172121463b816d0d1a0be40ff81df10aa212c1549247085e1df4424876d079a047420985af11ee20f20b6c209036608cc0b682a704e105b61858309046618341b281b303da082433d813b02da006c18283070756044c42393651096091c3e9877d0f7e174c8e4843f08764adc41e811b078a531a1d5c36502da0eac24192bc875708cc0b6929d04c6181c18583090c1a06cc0f6820905664e4c1d588bd0e5611a43c087d2875705b40d98209254e4d0a159c1ed0cf616a408d86d484670d940d981ed041219ec09d816d04660c1c18588cb107e0eac1d78483119e11a43e9877d0da61efc1d6814901e231dc21d8409210e0acc21685a90caa19746b985d2875b06cc0b68209054e534a1b2c2090cf606cc0b6823306ca232c8d183af0efa233c3b683ab0bb20a9467282b2875706cc119811b023a0aca1b2c16d0c0e0c2c184860d041219ec0d9813b060e09c415383ab0bb20454362843b085a19541b243ab841206cc153891508da0f621b2c2090cf606cc09d816d060e0c2c8d1877d0f7e176408a86c5087610b42d085d30afa0c7e31e83970c7509c60b6825781721a243f18607003212c417c81c1045e0b120dec1ff05f106ce12b83c502da0ebc12b83450466082400c84b1060a0c1c184830b0366120c68c831f0fc2233c3fb881f04e208c433d846903e2520c84c908520ca3f2c3e988cd09ee1df43bc85a70eda1dc420981b708aa17d40de83ff02223d5218fc16d0366120c00c84b124b208bc3f182f10c0e0c7c2fe939329a90c7e0b681b3090605dc68c823308d24c2c41641b382da0ebc0d98247122a11b4423424788d211d442541b382da0ebc10481b3048e19ec3e991a303e21fba123c209122a534442341b382da0ebc10481b304e2091c18f890d122a1ffc423924b21062b0445c431f848e10240d9827102da0ebc1198209096612b41e6882d195202e456085c30bd5091e0d982710efa1efc12b8233063e520c123836512250c7e104867b02da12cc00d8019096212b4183830b063d0d9610482570cf606cc13887850e5a1df43df816d29062004424816906ca0eac0788ca901724634914883111750eae12b81f1041219ec3bf87ab0ef61b6c3bc87530efa1d9c1a2816d0c2a101c0cb807b00fe0f0c1de891f120e026c29385511a0248121b2c1f102da08242be8ca901721b14478891f1582477c15188ba84e305b41d782570466232c467881f079a520c46641b382da08cc0d9883f103e32a405c82d510bd06f63df876704120bec0de41b38efa1efc0b682090966006c00c84b1095a0c1c18581b30cf609c418fc75f2932044c95b881d063e174c15187150fc61a2463e81c111090c7e40e88290afa05b4303820900320c141858ce905461c543f1868905f218ec0e0929f22d109c61048257036619ec3bc87710efa0d140b68233290620044898247109207c493f864b0bea17e4138857d195202e43628ac111760a8c89188f1123d09c63f389130f7e1d9c0b6823304120bec183830b0ba2174c2028401097603dc014831319521cc405c815f0dd20a8c13884c7117609cc7fb41bd8ba2101420084c7097600a48a541b3841219ec0d98233105a05b41d7877d0eda08242d38413024a22f43f48915037a06ec20787790ea61d9c12b861505f60f0c1de89251212149c902831f0f1613d41b2840501e2463491443658b0216242ff41b3841219ec3be876d0b4e104c0db87790ee2095c1a2816d0c2a0c2c229845509ea17d41b283ab075a06cc2e690a91cd20e5c1cc8023215a3bc411d87da836708242c4877d0eda169c2098125024206cc20784090f0a1cb43df823305f6175c2638d9b0d8a095c1e1843b02da0c2c6548fdf017209cc8ef88be878f008c69543ad8ece100c078830b060a08242be90670b9a33a21d5c7790ee21df43b682090b4e104c0db84550bea114c27a840f0efe437412b834502da185417d830506161f943ff83ab20ca0f0c1de8397122e419c4829069098e523c48e43ab82da1854260840a86cb1de43b8877d0eda08242d38413036e11542fa845309ea19ec20787bf04ae0d1417d85d1098e0d943f2884710520eac25d9143061d0eae0b6861509660bec182830b20d6419498c8ca920d202e416a88d286cb08242d3877d0f7e19ec3b6840f0ba2131c3bc8771082606dc22a85f508a613d4092876702da0bec2028401005212ec18987310dd22b043ef425784ae0d943628307061610940b683ad075610fc6548307061610dc95b86550b4205b428e82090cf6181c05c93f70efa) (ReplayFast.packedGroup 6 0x5405c886b048217543f14015803202e443a80b90d8a05b421a8815002a19fc17887e301721b140b68435084a0d142a380a700360c14183830b28e6044c674859d0612468c07c92450bb23c947918f2f02360474470802305a64ff4222430982da51cc05c883884af07ac8f2882a81731b140b68257086a0c240b68257084a175405c8219002a029c20588010ffe19fca39811d0bb21fba205c16d04ae10942ea80b90fc60054053867f0e12228444f9473023a176441d42578baa1f8c10c80150816095c3fd8709112d102e2ea852f06131754184425782da175405c868d04320054053867f03da46743bf90dd04ae115c2a68d77101214242ce88ed28d50f562db83aa861302e400a87e310361c2412c87ec85f719fc965425783e2011c943922c848300540538305060e21643f880991a6251a40f8877f21ba02fc259834b202108662ea87d0802b17ac00a85ef11f100662ea80b8802b00542598452802b086400a87e30032095416b892c8433029c183830502da404480d84c7061640542e286150b3a407c2b184b907aa163200cc01504aa220200ac019096208bc0538305060e404480d8fad0bfa0bec07885f9014e0c1412b80151eea0c1c80884c70616405418490131a8a17ac0b685c50036006445a84e9112e1e4c120873d222e096c12e812528a202e43fd8219081607bca5d8823089a44b217dc16d014e0c147d683092026018418390111eea00dc101901b098e0c2c80a85c505f63c8c06a86d509d21e4c34980211c691b5618280a7060e17fe80885f9203517f60538305060e404480d85eb11f217e61a58e348bd71b140b68435084a17ac2f7c5d5108117ae12b80a7061222fc48f8917105e04942f580b90d060f642ec847308d2213449692c7124917ae417891702da029c00d801904b251cc40288810122213408980f900fe3a122eac0a70e4916967c58c3b06963e0a229c0a7060a0c1c2c48e3484af114c12b825d0b4a029c1ec8467295d169605381ef283d095e2298257105e07ac053941e8b1338dc1a38e408967029c18384ad86920d34812445382da487c05c816d0b6e05b434683ad8506178212bd46f02d906ce2d788a6814f114c1d680a704ae06cc0b684b3096212b4184830b11024c5c43a888b173211cc0f9887723061de43bf82cd05b21dc486e885f107218340bb81f5022221ec0d383cd00ea023c8d991290fe10eb60538257075a097422987f110ea222c0f792470efe0b3416c90dd10be20e40bb81f50222069c1df807524c621ba229c3ad014e095c22982c911aa0b5442a858582ee07d4088930b0a570e640d3445385ae095a1d6c0a704ae06cc40a82d71065029e22980a702da095c1d681b3061614ac3f6880517320efc0f9868310021ff49d282550fe514ae05381b30a560974417452b84ba05b41858b990782029c12b83ad1216094c48f81f30d064e94452445384ae029c0d98453105e220416488d105aa213424185fc88a7095428e825702da1a1430a81b30b8a114c47388da88a708cc12b40a788a6029a237c3bb0791114e059854704ae0bc41d6834508de0982053c2570d020eb40d9816d096612c4256830b08a61fc498b8b9904a607cc43b8859274a21bc06580a688a7151c12b81f305920b54295825304ae1a040f9816d0d0a0064258822f0b0a496430384530a5216746c78d768b0b095c0f983ad036605b4185881f11262e6406588cd014e4e94464452b803212c429587f70ff21fba2a6c457118a143469d425784ae14be0b681050171095e0d984b3096212b498b8841036620bc05c82590fda1f8c40d8257103e346c168880f254e20ca12bc841036620bc05c816d04b21fb43f1881b013214a43468257156e20cc91b880e8a5742741d681b302da0c2c3f687fd100a2e64a37919d10021fd49369210875b0eb41e283ad0036005400c945104b202e416a88430592231c16b916b12010eb60d983ad10461fec20587e30172225c12d88f90e1221aa205c01b002a0064a2882d505ae210c48084018222120c8c343ad82da0eb421a940a875b06cc3f683c3105e19fca34877f21ba1eac40a870910364274412948f295106ce20581b3075a0964200445390b20b5441d44519f7610e42f24425a93605b2205c1b3027605b4259801b075a09fc20586850b3a109455b8113051110961d681b30803100405c440b875a102c0d984250172096c0b68247156e114446a8855115a24b44048d1b11151146a568677293a12543bf87ab08a220e43f894bd26d11146a4982db109910960d982a111620b34461440b875a06cc3f184018542217416488b0875b05b42db83ad01721a342f083af8506487a1d6c1b3075a05b41d588d505ae217a1d6c2cd0592222c0b683ab8d0a50521b2c65f0c790aa61a68fc4848f1a343458260846743743bf92c483670c24185860d03660a841198247117a0aa43fa8365111a1a0c1d594d724ae437c3ac43ab86160c2430688bd03d60b84157816d11723274234877d0ef21db489a87710d8a10bc45d811d079a1a94209841102c2192c32784510f82090c66582170dde45a487288c305ae45321b2d09d116e0d9412a88be86cb1fd43ef816d0b8a1a0429392570efa1de43bf87850ece1d4c86e87ab0e5a214c45c42a983660a8412382af04a62234154825d117d0aa61e088b703d6)))) (q (q (ReplayFast.packedGroup 6 0x1db43b8840f0822192c0db84549143458c988489f839a074c0774899931626cc15189a2912f25b44b482a312f1225600983ea912701cc00e488d8c121172060cca1141a0302445cc0905422eca442cf470e363c42440c2cd14b51d8659d8b2316562ba43aa8afa894f1824231444389de012a1eec203097a13bc18084430ac61e24253874d0ec20f7243dc17f003921de0bf887582f60072211c42324dd21be0e2921c90d70bb4095816490cb4dbc9f9485f825a07d4085815490bb043438044b184e612c242cc7e310ab1c0412748238972438a3fdc44107d51f96a2383e68fb706640b247d78b6a10cc2f147998f321f5c7ac83f91e711f5e1f683ef1e851e668fb8f648e93181c31e472180da0592366c5b70bc11abe0fc92ac8cdf16d421785e6801f003c41144cf801e133a2abc00f0aad0866007821889f3003c27c462f801e18ba333c00f195519860078d668cb3003c90a45e9801e522a2efc00f281d16e600785b88217003c085458b801e4f2a2b9c00f28f91226007947a890f003ca314359801e3f020eec00f0bd1076e007857283af003c95541d1801e1f92073c00f01cd072600787da8323003c88d4009801e00220c5c00f0cdd059600781dc82af07d40ab40838d0e16741d5865d0b661fec31d4005801a0014041413da2ea167a080c2850585027626686e8801f003c0eb8489039202742c581550876338c3308db71922008408084b90bbe1f5c5218d8307ee24446cb409d801e196433385e0801f0404007858b03a2064409e88550392075c2c58155001e07440b281db032204f49bf809d072235b204ec18b001e050c3a48021009e1aa48749351051a1abc3668191027a121c06a80ff013a061c25b84850c6e0a0c69f416589120d1488084391add027606a83030286062c3a4802104060d640c8804f0d521abc35990e90d261b34390879b26a24d6404e80ff1c0a139c14781650b9e3a520edc00f0b1607440c8813d072232120e8c1c903ae05540c5835926fe122401484bb03a2323464883f5087210ec1a2885883a300a40e481d702aa0d642448749069a074421d85c522c21e643588739009e1f1c0a183f51a9d07460ed81d7039207446a98d970db24f0242dcdf7096921662e29277062921561c88d4890a7005c118484d8db21f1a425c239189519860ed81d7039207444254591805216421eed481001a0f7231cc35b09a5122e7c28029228d06462c591890c72064424584890b3a10ea0c8c19103b6075c0e481d11ade354c3308c909097354c648814319c5064699c800f07020e5431c937f1b2e36340c88cb88cc304046b48ca28c73196433084670916213431c448b8916214c4258c5c90a711a4243847508e62b3a426c84d10b2214c9bc885507fa003a42accf107f6215242cc3ef07da21561c98d7c90a7369c1fc83931ad9213624584670cc21964425863d18b9212e245848708ee4dc2421c09b0a4e485a245c4871086122c424c847166a11ac597484788e611a45a0448b83a2119c0e481ad108601d496684870916211c2398469188a21140f8809b24aa19ec3418c5f28e6307a423c1d108ce210c966884708d626fc2458c43013607440e481ad00ea196455b8c150e561dfc86e8820908f19642438c5505ae2adc6074845937211cc4e1484388ce07240e881ad0cc2196452448418ace09b23a4c03100661d2241fc57b096910562d79285107610542b393610e3520f633b922c907716bc94144b18612482c14e86530961156e34684b1115d155e2ad85569073146c3fc48338b3212d2417c565097a188c27885930f6644440af8bc8898b131497241b5828606d2416d1b525b520ae03f90d090531ad4975482581322012411c03b18c5207e0c18611259220761f382c28bdf4e4c13987d10bdd206e0fa918d034d20560fc868902f232942408f86901f02bc00e4809811e343a403d0e122e920160f8916c90074c94191480194e62a0c550875515491d062f8846b0f161de491f44eb8cca195c2f044e98e82332a24bc4eb092e13a2267c4cf2475111622281b2802b00546c5437d802a0df2304c0150c11060600a81808fff005442d47fd802a49823fdc01523a11fe600a94748fef00548df410b802a042a3fac01523e91fce00a94008fe300549e947ef802a486a3f6c01527451fa600a8bea8147005405147e7802a4b023f2c015223d1f8e00a915e8fc300548d647df802a46023edc0152279180e00a86028fa3005486c47c3802a435a3cbc01521b5007600a801c896b005425a476389be4b42040c02701020c5217bc1ef05ed1d7e0f991228e571a0c9fb47298aea341a38fc6052609082e260820a84eb1a3417c412f825e09d238ac68328911c0600a91ce8df30b946c046e183c24e2236ac2f115191b1633e93768cd715b467d45fd854a336a2fcc0af27d5021633e80848bdf197414e450f897e143a2f5c2a70e491756928829a8a9b14a433f8701228914be01392ea89670a6c14c86550963070c17c445783f24972229cff1087501460968050889b0d74a6044458ed646ea212c5272821102e302863c861714f412743098cba1954a5982c2860f0d242608023051a340c665430585860afc120c503093908662ed85dd0cdd05b61fd83f5205d02e62d984d2814f19ac71985671cd9006e01187da80331a0439440158432) (q (ReplayFast.packedGroup 6 0x3cf476f81931d0d3cf60ca818f1e793d960e58f649fbf068c76b427d83021192074c17b04f9039607280e8994b4f8c48a939e9947318c301479999461e641fe8ca49f0719a432d85e09b5b13e4315851e9207240c3744911898e24426c3c6850bc1314e6c38c531f050dfe6d6837e914313c4450414b829607b48ed4c539b0e314c1fd90c09fb31a144834fd38d0a18f277acef5031e3d6a7e5c2b9265609fa7e2c50304313f0e25f84428bc720cc2f14fc188ea11cc55a4fb78e4a27927cac3ed214d2b1e54b8ac7059a2a8a7c5c3d9134d3e26294940c9f0f2584169899c9f0741f41fe90749ecb070c0d341b587ee06d27acc1c522dd0ace15282b2894b19cc252410b83ea042a7aac1eb28d9245e12e8916906319f441847638cf21d8a425c0271095200630588009ea304ac98147498d121d227a7c67b23453d3609480ac9977008465d4269840609a2252c2a527510836172820c873f12941cf405d840a0172067c2e5019d132e11c84ca9e933a3458c4f47a0da41cc1fe8f3a9e731a4c79ac731062932961f88ca520d52f462dd829e941f0a9c1518a0e81d303a40b2480184f60b023aad44b0eaa2004169867703ce2d649d28bd09e4b09e415f4f1f8f2e10a23f0c7e11a35328e8cf8ca3238a1e6278cc677266e1242780cb2115df2c341518aee9b630c6c6d84ef3a7224062642cc850315278e4f189e49ddf1cac58c4ed794be3ad659182d916193ac63928b0c9ca7394c4f24e9784e63712746ca6b1cd30b645a34d61859635824f1c9f1059a278a72bc10f0039394e4f882d913953876086801c9c2714cc29a883309d5384633b8b1a979f2f3c1678aa29c0b0cb4197892e88bf060422f4dfb839601cc3e846678ffa199a6f7c3e711dd370e30892e8974b11dc557475597fe302c5d28c190eaa2dc26dbc009022536ae139920c9b4f12242cf45bd8b7a134a6d1c4b518c716f46314acf88d22b3a6cdc1a302ee352a6cbc2371d5d363e255859e836b00840da4d8d9c9e3a041f98e6a97af1cec7c24a9d8a0608b2548cbd7153a2a441688aac9b1708dc7584d83a03a3b1411c8fac915b003c4568164890f22bc7dd84869b030d347714923847608dc6be89231b9d35f611d82371d6935ce11d82351f6d35be65582a9047224326b6ccab0476243254ec2c905ae2a725ebc2d505b60b3c5eb4d67882e0faa6afc03d0ff9354e116822b09524eca6a5cd4b17fe0b445e54d4f8d0e18ea6a5c2d705922f72519cbad146628141518a1e975b4cb415082a717590a762dd829c9a93050c1ff8d4587fa393269fc1431cf60fec728448b87fe122a699c4210315346e28384b483ab071c0ea81548baf19e42eb45e38cca195c2f14c8d85d6062c0c88c8c9a0f0a6c32e8d069a3313f40394d0b89f2147a683c5070b75340e26484c71eed3406346866e99f7146c2dd492580222492678c57322e1339677b85cd1df51b3634686cc99c748041f14cdb886243e2655ccab286e0d34a104cd59ce641c41a690b886b31a141ac4cb9825200f2655ced71dc20d2c6ea4ca587f61e62651c79907fe467a650c0ef003932764d389410542263a648c4fb191b182c25a4c85a44216f425a4c7da0e6405c7f6906f0c3e3e2263bc43f1f7610e2467c8cf1849318e19684d298bb0d341a5904d20aa0fbc8284c4b974a20ec60c4c45988a269a296c52d009d31164de82a3131d30ee172809b210530ae2348473183d2116422846908d626fa5f5c1ed1275131600a84ea858f12e42e684c484fb09f41638bb38c1e12d2466c8cd1ce52d568ac8ddc968301fc56843df8c120f7a597cf671e820d346fe4af99d26372c1a68e86954b10e43428fba951b0fd41ff8ef294933a1c74b83f31d1906a60fa81a8947f304452082a11775283650683fb07fa407a506d01907fe410a503c3f91e5927e662d84771589270e2398ad493730ffc1fe906c9317133c19f495792ae3cfc6fd83491e91255e4ab834d068e37c24abcdef06963cd22ddc5bf0b7612d2497c609125b0604231492b846212bc13f4929a70635e2416c5651059249e2e1818a924b005c09c4923869a3ac2490cee31bc60d34781491f85b628aa42ec1c503a621740aa491d8a7a1f8c38c82309237374c76283491d8d245e0659394884700ec211491595520b3c5e9491396aa0a844ff4911804e229a487c34d1c3124367ca8d5f1c9e0d1c72b42a99c2224341548e12921b0d1c1a48e1c921730ac55749098d1620cc483c7f90bc1241603f8a9e920305440a9816491ff3bdc9dd8edc91f350e476848f593320b444d7461f8b9a12e430f48f1914e393a473c63d0cba134c30148e5858a183c42d48e19192236e32e83aa91ab019c182822a91a7019404848d1883e04e2467cba5054a28aa45ecbd505a23092190c321086a33d245cc8bd117107260e4851e919b050c7af48cb9c32050c78c48c98b3a231e342863a918b089442d48c38b9a3f4a45fc1cd038a06aa457c65d0ca617820d1c1a3115e2a7a0d1c2d705aa2ad20cec1a3033a059245dc8bb05ae0b5456348bd85ae370a45dcc1505b62a8a45cc95505b626ba45bcab105aa2fea0e4c7f9039122d64ab82db136922c61648b60915f0b6c5ff48ad883e0cf2453c4bb1a1522965b389f9054e2dd2451c8f7284910466048b9d054a2882063c0c701860592207c77d0ef2) (ReplayFast.packedGroup 6 0x50c2b382190bb610e454e8611191a0abc26180b9082e1a7411d8e7d1c12398c7278e311cd612ec14683f500962ee41b18bb08d3b378c6e88dd51bb23f0c6ed456791e62332221c07107460a1c2ea80830c1e210470983c305061a2c2e28a11055e5224242818702ee2e8432e91530a06323421c822f098602e420b805508861a7411d8e091c9e38c42b38e6a8d3b37446e68dd51bb6159e2b3828d07ea3372221c021088608ec34e90691f1a3fac1818203006232cc07f469d85fa11e48568fa701aa0fd465d444388863604781444388863b8476d8ed90d3a3aea221c479097e3b0477584431de12106597823b15f1183e2ea8e1307860a1c14185c50a8e366c6a58ba10c1e454c4848439098602e420b88d5114e33c4420823b004a23c473e48419bc637446e68dd51bc2376c25f884099e3372c11d8dfc914f050c678823b003e3d9c4538f4099e33a0c7498edd1d0d235651a82d7143d234664682bf067221da34ec4b7088511ee2ea825b04aa09740418283193e061c03a82871c260f0c1cc838711a2086421c824111aa02348438de90636105c7e388f51c1a02ec67886c10e8a33dc1a887fd08f600a4015869c9c1b23d40238a109bd30aa411b890c99ef0c6c20b80ef003a00ac1a8802908f61a7611b8e791cc638c473583fb0d3911ee70f8e151c36383470b862708f533c659782371bd1327e4698305152123566cd83051a9523469b585b30b6a435c87c8d891b362352426c54711a233c44268c9f035e119ca19825d22c633dc1a284391f6e011c71a8e411bda0d1c1fa8e37082e38ea426c5d515060864120825d22c6151c67b8daf07320e1c7db80471c6a37b471f909907f6213267bc54722520f0ca1d8627164533c62a38cf119ee341e6d7823b11f133de8a6823b225133c62ea8547150608641208a0d941a44a411b912495073ef489148d18baa09742a382011506458c7298cf1193e08642ed88d107863b5c6d788f9008e38d47108e0f1bda426467b48d18d162342678ce5304ba151c1cc8387223e144c04883c3124a3b5c6d780471f7a38d46f6841b213205b44264a8384ba08042ea868b0a8e2a0c64f8d970432176c468ca9d0a06323415e822f23ae02e4008801711a20592541c25d0a26234c15f8a90945b297c1698afe893b127403883a2941b457c6d74a07826a281a287c50f0f75281e05793ec924328347918a071e652136a1e93488bab15741e1843f0ba91b5603f85ef8daa2a0c4e882a51555175612d85d522c20f0c6c485ef109a313a2f7c5d519aa17bc4799160909b0efc2684649924624822eac3c322c217bc12d8a33288e10f43a3855f0ab2511c176812f19e221341418da70c921752426c8f3217a2132324c2ed1b4e23dc24194248bdf0f0c21f825b04aa17bc03a9161078609746c483bf063613444ca912d0d7e43743a9877f258a495c351864925160ec460445efa2c20f0c12e825504b628cc2ac85ef1466511c21e8387146645b4a238a2d1a0d45b61418d068bdf019c28985ef25cd28b61408def185e28b41538bf4a29b453476851618786458421f8fbca2c71c944b6515fa2be08dc7d6515f846e457a8b0c3c3087e448e2a391229b0723e46c1915f047241141a68e42a2bf3ed41a68e0e9bf7074c6fd515b85b60b54467515992da25e41538932a29b374c76280231d3613248a6515183b61224144514d9da2229c762503f86620072488d03f1222408a89ec1af050e190247ac8f505ae44f28a5d447087535966b289ea909b42e48388fa1109a39ca8a3c82124c64e8289ec9af0592268289bd0df091d44b60f8924124c62da44f98b7aa2570b4416b8bcca24b3ed47d691251ed544a6822901d1efe449684c8c8e8fc3180c3f0859b1a9d448e81c8e3d1ef2405c0118c8ea23f08042c54a1d83e2079c49849dba2b6276c52a8a1d1291446e1678bf095370b6c1688a9a8a1f43c42874a1da53228ea2c5c58b0121284650e8a2b05a228427ded0391c7a0d3480b490f9f9e243c7de51138ae60f8a389c28d0e25184e28186128d1f07f434782f8a1f319742d887e0a1c70cbc01e4227844e093a70cc8ff1c32436c11a834d1f79436e77b82351f9d1346a23833b18e6134414f4edd8976438a68ed3591a3a1bca479d08b11e6436c87c8edd069a438a76ec23b1db943e611d8ddca1c71b643d650db84763bda86cc54321b13f462da834088470a6c2118298993f38f481c9017069a3de481c8ecd193e405a77cc25d0d920efc19f4eb39d6608ec11a8fd09d673acc11b8ef8985330a461c89b325322aca86cc0b1049d435e1df833a90574a2c4154ff7844a3fda50ec2d705922872868d173038245a22e1c18b099e170a866c5bb053542ae25d84bf208942767d982351d9d426601180291bd9381670293f2a1233cc478b82391d09423e2868a548fcb1f946794d979ae6365c76940c782264ee407080df018e0242846ca310a1a28d22cac1cd049d163e11d8b548937165424d858ea1134afc8958b38a10b132423c50839672026c8e0506b84964f12829c50d0a9d41362948d7683ff07fc13a4e199bba08d470c487585820b0c1118874959f11d42398ace9e773cec7a983ed1eb5330e257851e958f41345638cc3182941461ec8bf4a09b4bcc5634ffd8fc6093a7fbc70106152ede08d8bb69fdb14a42938a769e7b))) (q (ReplayFast.packedGroup 6 0x97470983630a3a0a1c8c682830b3a176c34581b103220afc2d2881b090a095424e46498a060aec42986588b4b2ec428945598c12119228eccf502b512661df848687bb28d414441a383460d8c0888363034607760ad81d503ea4634437910d03b908ce5248a8d28863b920eec3c3086d068e2ae8a0d04ba068c12d851d0d0e08cc1b18255077e156424c83a324a218fc038920903ba181430184d30c920c6c1ee8baf124611a465f43dd84760f7224cc559077e09540d18233141a096c28e83450d0e18541b1854708ce0e0c5418437288e247c4868cab0b7a08ec24c85a50fc21e8c65d822b0d760a1c02a8c9312ad247e1a2843708ce097418d841d03ba354c324891f1247225c0f8848f233629cc3bc491f92460f72324c649123e262a541c15b050e18ec32e8607153a48248cd94b11c3236243bc831b14e71d4c52782a315d60b2c52c4a4f95b648645874a0d8a3a36bc12a851d1f7a1564256823311f2096c1a281a3077e134411d8a0d1de606546594a0d88fa10dc20e81dd23361c9433d8adb14ba2c3c5768b1515fa14c42d493de9317466c44b8a0d05460b544a8486b845a01c411584af002e4ba228ec1a304b60d8c1e1851d284a16963038d4f0a1f0a1c19ed18d1741068e2ae81a285eb2a141518ab281c3072c0e6918d01c201bc147c03d0039068e0d1823304ba0f0c1df833d04b60bd412a828f10d6143c2d284d1121a293c655450f8a1e065452e45a59d1a0a8c8bf428f8466097414742f584660bd41d1833d04aa01c4491864907bb08d4776433d87860cf217ac467034608cc12e83c3077e0cf412d82f504aa0a3e1ee886b051e3a34151917f288e134421b8d88851f07c456d8b1b14ba2c3c17380990cee4a4c0c482d30a621de43528afd191234bc47b831b0b4a0a3c576486b991a25b44bd88f727f10f7665584d1191a07c489b914685eb119c0d1833d04b608cc12e825510d622e411d807f121a0c6c0f883dd05ae0bd455e8a7f01363a2a1eec1f1155a29cc1ee8aa090d732ac32484d1042e32340f8848f0ef61dfc37f90dd047a523c9208b4f16f60a8c5b4433d84b63f7a0d1c25504b608cc2a3833d03460e8c1e183bf00e221ac1438d731dae22b66d7910911a921ae1b1825d02b6463443781d51fbe12b46d78d83063622b48b188d503be189c43541a388ce151c119833d04aa096c12e83c3077e068c2568daf063608ec8b188d503e221aa0d1c1a3287521ae3928b0f15b60f7604d8dbc867b23e48a642338aba0e6419e82870c820d8c19e825d11a60244031825504b60f0c28983bf00ea08cc0a9890110d60bac1ee8c8d1522247e8cd91471177437c35143dd84ce198c6ac8c81069a33c2119c33d06c6097412d8255077e2a0c1198281235508ce03a83dd112e143c119914687bb0a0464f433d84ba0e6403a836302b6463443781d504b609541e183bf0abe247c19e83dd1176225c8a390dd0efe1a8c77748bb91760974289825b1bd209741df83c30d9201d4456898b03be181c8cd867b092a1dfc86e8aef15030b2416a82a315012bbe506924124c62da2506c999059e255245dc25d0a26096c8b483c328490f7612e8363231a0244034871f077e0f0c28981d50d92151c1ee84ad1316181c50692a50e4a2a9c77943dd9d62151c506433d84ba0d8c1cc815b0786247c1df825504b601d457783dd067a225c2878e8d05462964578929915f5143e58d8b0f2532297219ec25d077e0f0c289825b0d9237a464f833d0506105c3cc88ba87bb2bbc12e8399012201a41df83c30a260d8c0ad86c90a8e12b46d78ef9067a50f426184171b1e1e642878f752032404c80a83dd203d2bbe12e836302b6144c1e1891f077e096c03a8547185233dc577825b0786068a67bca0d1dad33c6162942498cf0ddc63384b48ba319ec691867b0ba13376679861127e532ee301863a99671c9452e4085810a2962646c8b9112d2ef63e1803c977316ec9044bb195f24c0a5d7caf316660a8c5884b938222206a390c7c322f901ae035872095ff21741274af9811a1f0a48fd447086d162e0a8858a909b01c430646218c4221344e8462185aa247a0dac5cd097206d22ffc2a5172516266a58b0d15fe0b3459144ad8bfe12b42c4450fa72242642878e45069a411a287c3f90c42143a51ac3e719d1183e5de82a1182517562d98fd0898b14cc29a84c4875b22bc6a743638baa1a2c1b1921f0b6e0eb21b1c5d50b8a0d8c1338a351f0619a41d58283050e0bac0e381cf05de0ba43078a910a5714ac0d54a3598ea32048428d5893bb0ca41998438920b24144d1490993e24e0458d48f3808e07c48ab8d7891e3272c1508a588acf159c49948d58e4a2c6a1b1c5d50d160d8c2f283c318ed234688490490c4a4102453cbff146a0a845d741d9854207621b1c55d06c5213616b89dc90830aec30943638baa384c12d808304aa0a0c143884d06c6183e12e83c3077e11ec307856703d2011c34e90dd0efe495c9628e108d3b43cc9d080be8c1f24cc4f28e5313c6277c4f492c51f8e02642988779042e47f22b3d32f12d911ee99389e6888716cc87c43638baa384c041825b04aa0a0c143884d08f60a0c2ea825d0106384c34583c30c1e0d8c4918de91d6619242ed8439046a23447068e1e86c70a1c2ea80830c1e2104709868b077e0f0c14180710886) (q (ReplayFast.packedGroup 6 0x22cc13f84fd0ce209441a2850906be0efc1de831b18fa1bfc5a5830f0e621d742aa8be51fc240dc8158c9520591556598897121122c9214ec39b07260e5c0d782812196399c94e879104c2093c25180111de6077c28d90cf053a45941bc820b068a14241de8c7d0aaa265406094a128d21dfc3d5854f1f862e74505861908d228da2aad03d206e0fe42aa4913a47a1d246c849118f4e126a2aac72511cd0de62aa860506f2128a473cc0129423042235cc5f15aa11ac56648b399224aa2415c7ef196a02347794619854e4f421b1c91316dd08f603f899f05a62722105c3970f220e6c1ad835d077a082c11e83450a1209448a588e71b2237ec415867b06c628744fc877f21ba186482694a105b62df230cc2db171e22cc4e343638cf60d8c7f68c9f0f5e1e0450e849486c719ec56989d915722a2c53d8d7f0a620b942d482a50ef20d8c30c8d1c90573bbc4ed891103c23124826882b138937ee2848dfb1dd9239e34488e69bf7142470c8e1103c237ec7248e8ba09a528456f4e4995ee11dc15283629c3329a470c8a569c2324cc4f48e8b13d9312662494a118c137ee5748e1916892e762e68edc952f51341608a909317072c0e9898a907f0b2454b420b8736082a3c8c365272919a60ca81931d0916ce13d866889330ed427f931c841708f41a283bd072e0d741ad843b08124f5c100850904c2511c11f82ef041603c49dc828102264f843cb8009107e126412483191bf62a442d9420b84164f5c62785ef132a03048d0807f28d252846bb94350efe149486e87ab017a153c16a8f3d000e12ec5ce8791062537ee6278a73a2b617ba41fc51b06ca097c2698603107d08f61cd823c8dff26f462b8a731881087e02c92eb22aa087a11ec23d03f21bfa68eced5046a3ee25f2c7b1054a2d445dd8709131d24465c6898313fe2dec0f494a092072f941688c5a91271ec41528af28dff0e5c70845b391aa39248b18dfb0cf616a466f85b2847b0e6c21d8ef9035e0a047f8810f01e2432c204850904c2399c11f83bd1222146c1b2825f253a18f46318855094619c425a8c67042e00442b0857b1de6105c0ef8393068a3ef411e820b9f1e3e04105925f2022409468e8e3684173a6c7be8f771eea38049729105041508f64ca80c128d252846bb877b0efe148c29286ff0f5608f42a7807d1f86282c26d85cd11263b7417e831308d2240c3984fc39116465276ed0791cf63b747d24fbd989e16cc7c78f8107f23e56808925f1ee93e06814925f1f013e3e811925f1ef53be624183a11df209843fb8e669df32d3c733ce6704c13bce3fe81ac98bf11dc2368c5e9ddf2b444b1870914f93bb65358b2912f22d0c745c1e32941399e6c89395049d037e06f842c9cc7432480f4e5f94ba29a43af894c9cbb190c1304e5189fe371491e4e498e4a2bb22d9c5b313d5387e324818a9c3314a450e8d769c2f01fc70ac7d503724a5a50ec1ed143937ee6fd875f163138461ad8d5fa196433c6af81ac9c1b1734411450187e614026fdc7251841110e32a84428bf304cc2fc4de98b7612d43f4832909a52a260f893068eab2a2456282a315451bee3aa86fa9bb3391471a83f31c75370e6ea8ddb07e637926decdfb0531360ea0293fb13420b2c4b24d819eb642dc1fb90a09ae74df40bc8c28983f016c1344c19983e0f3460c44998d2210ec24c842c9a9f06042ac4d339956063c4ab4d23868e389267bc79710c933ce3fb8b4e977b2ef400e4cf18c9a478265fc5af01a1328e0fc87fe93f3079c24a49c393f211d44e14c9f8cf21542646c67b0ba5116e2b9845a990b060c2424c29a2ee4df425584a697bb105c1f3408981124baa5a7c1cd038a069a577c80f07752b1e1a68e5c951b3fb46bb4a838cf619dc33f8c60901f02ac4074a7383e252821b2c65706c9292632b84d284bf195412f4a35866616f2506d37d0af521960d0819b02c9116e8c2845b1a6621924c5c0730f2d224e82a925f1f1d0cae19583b90766224a491c6030c79247e8d08f3d069a3d8c0c78efc9223197c65148658ae645da387ce671c5a386c3878e5e8fc342bc3f048599fde3efc832870f20b50efe1df935290a70fe483747e1a0ce0fbc83e4773a18241d41f990a88eab446472483ef1ca10efe3aa83f9077d1d567ca90728aeb4dbc9f982c1057e15d4870446f870a11ba2cac801057e1f8c2ca466984f221622d9d2cb0e4a4ed224cc65d0cca3212243c2e70ee5110e32e86650cd232121dfc3ef20c50ed64328cf2875b2cac58782cd16010d8e76789112031068e16782db17b90646a2a91c31eae0fcc79f40e18aba0d8c0d1851d086a10cc345946f04b606447c185e10b660efc0a9815102220eb42218a9104aa198487c8ed7090e038448685a51202188c1da8760890f3e0c1d984868887068c0c883bf06c614740a981511f060a04457868b086a0b0c16081cd00da1fb424c803c877f0efc1b181a30d1606442f08f8304b6384c28e843328de0eb414483e70cb2005c093917d04aa08ac221869b87061e6456345a58d36425482a834b20f90efe1b1918d03461a2c0c885e10b6616c4457825d0a3a10cc1d68289058a09e42d2881b2322370c24283a28323096c0d183630a3a10d4219946f0b3a0a1c0c88255077e4efc1cc881a877f2a441df849d8ec23b5c0d8c755059a0b6452d41918346) (ReplayFast.packedGroup 6 0x143ea802700924d7c730400581660d343ea80a7004e0014137935f1c4d123605982dd091a1f543be874506a2007c024449d990612dc25e907c862f127411d88f90cc637847828ef107e60c5a331c34d192a376c6e18dd1105a379224ec23b1dc23b6c74e849d1d7518be63e8daf0c5e184666686108c5f0d347408e091cd638c42e687128c233fcc7c69069093b1324025433ba73e460c33f877f0f56154c2938319961e29841658b008583511ca37843685532c745ec82d1186101be1e2806f05520a1c12e81fb03aa506c2ee85db0b3a342a154c06f050e01bc12c8253055207ec0aa812d1ede02cc1e08c7322022282154c1fb0b3a0a1ca0d41c98c2224aa037c3c500dd06c61518b0e830b180c7e9406f830a10cc0d881c902a2094c12c80c503f6097427588af1f060594140946f05820aa405283970fda3f4c03783bb152e1272154c8af05520e5c7e942a984ba513c1e0833a830b07ec0d884370726097428481c902a2094c12c80c5122e511c0c28d2b0552029425685a50fda2ebc18c82eb04ce321c9cf83f922650c6612e81650f9605fc037919b273e0eec2e68e8b22660bcc55342a9850210dc1c9841706320bac1cb82a88633107420b83190c5e46dc154d19b254a4e7c26f889e830b06c40e4828103f60e4c0a88259030a02943f682a9115906160d881c9122e043414081fb02a20964062825d030a196c33183970c7a2a5a0c2c437083a105c0b2818506331a446854185a88e0e4c30a862f236e06140c0942523360c6434d87e109be2b2a34dcbcf0d36507218cc8c30d361dcc37d418580220ce41c281850c0611720d8c319086607241298259115e0a04a3782c111c22a4476b83c103621d8218cc437039205441298259018a07ec05991010502511c18c80a50fda2b7c69584ad1956169448686230dea240499d8c5e8deb188c25e825d016605fc037919b273e19ec2e686f50a4e37243d794609a573c047584adf9ade22b6650817f28490c6621b9447050244040fd825d082e0c6412e8adf1fbe3d2438a88ad08ce1214a5883c126de1dfc1d6939f0f56149c99a48ad9e9222b45d786fb0ee63466239847514d91dce3b985cd069a41e256fc25d0c8246dc233919b284a4e7c33d94b109be1dfc3d585530a52149c1e08ade863310dca2382811b2e0c6448082bf0cb6198c31d8a90863310dc68c8a9110020c640bf84b506721fb268cc641236e119c8cd94251502245426f8d7d22651a6e5e782d50ea9072606281fb04ba05548c681d5283604a4096869b193e13ac05c87ed1a32072234dc1fb02aa04a4a0d918d1ede09640628289076a44043f688af11c201cc162869a92574b241c184649217242c82840e580da039415c892a85530aa411a8caa9a3b320c666907d097a41ea666c4b7097241fa65bc4bd0a2a43c47c24ca1a84a45d47ef431780460c5c89c8048945b39446c841a3945a068c55a82d11525327e1e08c72945b28b459148a19fbe35bc4ab8cab11421d840c782cd14b932562e6834d1bc9122e80d904720623cbc06a848a8deb1bd487e802720b9324612790d927a931f678190ad20f64b3c86246f58dea31f425f905c98fb43f49278fc8914332ac4ab80251141317e48685a5097a317a450cd6f055232ac450890c98bf2434655924f05513126311890c987b19743298dac95ab3a3416b82d515a92fae7e790bb1056400a417c16501ca20ba5f2d3dd1555185e2a48616959f07cc56749918b52264254dca9b22362b525cec6770929121e0f4848696fb362c771444596262bb458a844515f92d2e3258628959f07c45f54859803a21640484acd88fa3f4a524c725134d28d617e82ff2095053e0a78a2093b70fc480a49c3a2923d64039492f8caa2922314c6730c51249e3fe8ca0923b062c472c4d30c1123166a78484913f1f843b9488b849e227c42a48598ffa03ba30cc6191115210e33a8842905f01b47e5482b846e20ba401c2a71ea9089e29f8a34815302a41134415824a10523f9c2ff10051c3e6a48d3e8dff24749e2429d918a2392085c39b021508f6348892682632b3c9b9410b87260e5c085820b03fa45cc66182f90ca61954128843102760d1428483bd06b60e149008131277e36443f98ccd05020b0414e86ff047a2b3c3e6882b122508f64e18eef047a1f3237fceed25721c3c3e688590dfe007c65b8d2b00623dea37fcb9d0ee50a7637f829d11ce20ac84e4913846a3eca473c84526e611b403f8c3d25323152415cb9d1faa08d477e429d95c22cc429492b91a75042e1cb820b08620ef41ad838504c23d34177850902160a7430a851b04be0d9490484d30c0612d442e8aff125e1d74251801700da0f944808799254a20ac46187252889230e817904320324b3c767482b988a1d540f882d511cd1d7613d88748aab148c29286e8853b098442e8e668217461c867810a84170e4c105875d053a0e5c284825112260ef41c2839b0aaa40dc80b903d1d9a3ec41fc8195206915562aa828127c236f41df86ff17ca224a2aac35f063620ac3d886ff16aa230c59886790aa9230e86d823511851d76105835f06360e141de8397053a14243ae83bf27c220ae1df82891c0a37ba3aed3d711ce1bfc33e85550e4a0b5415389d4853b0e4c105829d254e330c1cb81f923b2147c1bb83e9156e1954415944f1b22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35e43bf90dd03da04ec4a680470032094419184c58cee131441e45338a66096c6594533856629b409d825b0647297410688f0856b1dfc0dd91ec856704ec19182b314ba1cac3c2872d056a29a472f941311e20f5453542b5856a14860418a6a856b0acc2f58a5c8567096c191894d0c2a07b4534867f28d21de43bf913521ba1eac159825114ae006429492d30f8234c48a284b726a213c466386ee85670c8c4a68a6328d21dfc3d590dd0ef244d43c2867f03da20dc41a82e50236094452b852925a616b404c8d31228a296c3528abf056a0aca262c1bb24450c8e12c825d14d219fc6bc87850e5a04ec52e832314d651dc1ea88f08647014c52e420d859a23dc52d408584aa29a200cd0d314ad00561918a5f002a29ac00c8a6904ba14dc4a68a61010a272c02381e921e61b04369876d0bfa48bc52c81eba88e2992042c01914d214e452b853714c209744a6801514d60c8c52f86650cf6495c697877d0ef21efc3a9921904b60d2c52e92090109006600a8a6b0646297c29094610f5e1e0400c94691299006600a8a6b0646297c26f8521000a272c12c8a5d03d60a9c00c4015898a119c1068a690a7e14d4299866d0cbe199400a855728cd083610689cb000a25341918a5f0cae199429d453f9a32298a262c20d139600144a6832314be195c33284c514d214ee6ca85e1086629945cb8a610a7e14ec41944c5910213145364881841a272c002894d0a6e298404d853914ae07c41918a5f0a4219dc9f893a5063601445324323954e22041918a61000a253404d81f111762b7c05e4aa794d6195c332934b110308344e544cb957e4b4a106c20d15aa29aa106c20d154e29a2106c1ed0a424e6452f8881129a51a43bf820d21ba2b7c9314323874a14dc191820d129a001444089ca864729ac191894d000a2b544e5432394d629a456593671395083619181e914c2150c52b80990a6e29a42908837106a35fc6bb8d310ef21dfc26a913521ba45143e08821017e0164278801f0062021c26586b521d21a4c02e821504ca0832191ca610a86295c04c8323160322ec4104323939629842a18a57013214dc53485210cca07c49cc8a5f220e29943518d310efa1de43bf84d50eda44d486e87c1017e00c400f804f24121aa452c873d0646483a56fc1f1117643cc00f809b0cf6148441b88350d464a443bc805b226a1d4c1d8831b00662b7c4e585eb14ba021c35a90e90d26045c58082a5019e4b2a580c521199609443e08a5695bf1a8c3be876d00b6007c3328837106a4a345328a630b4e021ca4686b495ab2b547098a6895ab1714565894d1103097453481ed0276197c29086651aee142456a8a6b04b2297439288f111c2482c4408a6c95ab17ac12c8a5c959707b433f8521106e20d4a348d770ef21dfc3c291350ea643743d58553096e2afc52b854314c234bc9488b3924c6010c02d934f2466021a55fc4b703da0b9c04c87c1228a208405f8031099213c400f8059008e139c3c990e90d26017494a811f0dbd2a9e2f5825b14b92a5e1b0837114ce17c49324a9584b629a2517c52914ad281627882209257001412e8c6915ed247660c8c4a922f437c05d4139883e04e2464c483035d231e26f919a9187089c21e48ad866610aa450c0471f6d225637d8c5d113d21ee21f939d087521ae5f590b8905740047e690b7105642d2420c6551b691f2e33d87ca905f528418c482d845e08ac2818d1e903b2cc426f8b328ff3433c8b386608fc34aec77a47cb8cfe2d0a34fc64f0d3d1e9656a8c2505b62aaa09cc03b02711dce00b827909451d867b286611eca075a391c72516311bd69c78b1686330c6437a8a9505922a8237ac2cf05aa2f3234dc71f289e129a0edc1db1082062a335c827057d198e6888b1a8cb7344c9a8462f912a0d0a308cba9145e049450245d789920852002c0c9000a04442eb40a3814621922ebc81b0009127632b865f0c7512368ea8d210cc107ee60682c917c1001600281fb02ba44bc1e28d5b193e0f14002825902b645241408d89194111968d285d68677049465f431780b65202002c0c900090b7660a8bbf0546316a15ecbf5174e0a8c61741858b3a06120ead36f1a6a1212037d33f0fd1012680c816d1e590016129825900de031412e83c5000a012427f8d9102c31fe41d54049818a01bc12c8253078a0014880807103f60e8c0248151050e3e0c45789010cc22324642404980de094c03883c522020e8c0628259000a10cc1e081fb02aa46340ea8c730092176c2ee866b157e119432f891c80930f14062806f04b2094c0028433231a01c488083a3115e01242428465103a21aa052cff320fe41ec7c6861f2039012645788c6800b07ec12e941b000a48f427f8d9105023712002c1fb28360a1c0a8843722020f04038825d0746119c00280a50092196c33685bd19763f7c1758c8715220cea024c1510012240443d8660800b119c21b840903f6506c143815101e20b048808071027602cc18d8d53082e0abc175860d120220bc242816102fe0af431d8dc50c2a1fb433884ed005600146958049093a0b746d083170476378218bc23b1ba637346e8861f1bc90b7616e823b1dc10b7611d8ec51dca09be74e861f1d75012663e8611190636847408de3259e39aa002c0b30c5e127418b85150f3a1e8c3d2815f0d621aec391848d05ba) (ReplayFast.packedGroup 6 0x74007835f07920e1c577414584aa0a1c0cf868b03321fdc0b2810f050209440a281d10cca197c3f1857b034a023400e41a5834a04d41c38d7283a30a1c01585e5033e1a2c0cc87f702ca06941cd8641049e019c56487d10f2e12a425785030479052e6a58b1c828b067c0cc82810d163f1c14e822305861bfc0e8865d001e134a015c10f0222067c0cc81a505020a1c345807501e20514182808d003a052c1ca802a829705141ca85be826704cc14c402b81c2003c0159473156e4a9c21f843b0ce219544978345041604d4633842d02ca0f2c049825703b235e40f6877d0efe1d9c86e80bd108a10142018c831a5a39dc7168e070c3e052a0ecc1d91266211c94b41d981c2076452a894b14a6280435181f124a50766468847303b24a5c1688587133d095e3d881ed092a1dfc86e87ab017a26ec4df89810f9e25c20a2c19905020a1c0888539033e1a2c3fb81650f2e199c161810f003a003c3e88115034a03c412a875928e63f4c27580b9049e45944e784a718521b043f58395028a234412b83f31cc6410a1f9c7af205e0fcc80c47afa1920fbc80a425798b2095c60a4145828a1ebc41a86250c46401c7d1861f217d20d60ec862720fe3a047d48d692189076673d8fa5107a43020a2c5c50df6227c0a281d9106a20dc3138fa5107b35a483c4837a18641fc1f690b0906b12e431286230b06401c1368fa283b31c5424a877d0eda076448e47eb868a44042d2890d095a188c44a87af977e0a8460a47598d1606640cf853902221fdc0b2879708751b0650889e28ccf22bc21d45398fee019c29c865f049d14e603387f7049e019c008819f0d1606643fb816502220a0414386650cae14e455b829b0cce106c2bd82b28d3302f491381488d174d041ca80e08d0f1a649a8466d81a6185e0c9860d87f617f60148cd28bef11049f945df800a097484689e68b7f038413043f7a0d241fc1fb8f408b17035439f455783020fa229fc87722d114ee25a87e30151103e1e68469081e472a29bc0170446215229acf8512221cda299c18f002914860a980050b150836106851981c20f0c880420d9c661464807900d1ee608341288fe50a423b0c6b48ff5051208ec1c890090c82189c0ca853302220052106c535201a3f947198519201e14847618f731ad23fd400f84b704c20e44761823b1a8240243138195041a00547d581f90ff114d68068fe51c663dcc6b48d5b1fe914ce7f289f116360a841538afb243e2d1a290ce331fca40347b983950a4114667b9900d1c663f946b485188a4335a47fa451987263fd2265c05921ca1ae43d09355010e10961698dc6879f39d4839834d21750d668f891448647180c68d43118bbe07d421d42f78caa23b2159cffd04c10a2e9538260841b4bac9268dc683d7149c2948b7a82e345c41df40898c860f22042c1af0fc20052028c169237100663a991ee802b02244e58005129a07c441b8835002a29a400c8a6d0cee2e743be87790efe1e143b690dd0e5a014452c808514ae026412d8a5d0eb20bdc66482cd054629ac3458a6302e229942da84330bcd05c600f82e5024a20ec90781b30d4a0f3c0198170810b0054042405180a2297400c820d14d9014600a8a94803300545348521002a29a412d8a5d0e4a0a8c52c86870112272c095801917a212a465d82832355006628c8bd0802b014400a8a6b0112272c002894d03e246743bf87ab0ef2151c00c8a5d1cbe0a8c52c88f7025607aca32854f0afa142414f86550b7e32ea0f5c61509be135426d85c914be296c52e82e10cfe20dc41a81eb084a0ef453041eb8a9217da00cc0510c2a00545358089139600144a681f1233a1dfc3d590dd0ef244d433f825114ae00648a280991a624b4c27880bd09b6145400f831080a3014452c81eb002a29ac2d3805114b229b404489cb000a25340f8919d0ef219fc19184b104a2296c517857680a302244e5801514d600144a681f1233a16a453687790efa1efc33f828b14b615dc2948050851702244e58a6d0efa1efc002894d106e20d42d6805194ae298c2c3883104a2297200ac089139600144a681f1233a1de43b887530efa1db441b8835002a29641458a5d056629b41668a5b0b5a295c1ac8a65025a16d4219805117320c6c2ba8b39044a298445688330bc90d665318d1914da02244e58005129a20ec0d983cb14ce18341b091ef152e2982159c089139600144a681f1233a1de43b8801514b2298c3be876d0d0a16743eb8a650366299c3028acc8517022408289ca802b02244e585b7002a041414540158112272c8e6801506b2181c3028a6314b6299c9f9846923762e64532428b94ba02244e58a6d059a36ac52d4089856629b4145808904a20c8e1068a5c85170acc09d828b14ba23c429f83d885170944044c1ed0a6629a4191894d233a1dfc3d590dd0ef244d43c28089056629b433b8837106a295c29484cb1a6102262998a69056629b433b8d7f0efa1de43bf87850f7e1eac396941314ba022452c82e5054a16a489d85d304a2185c9698a56811314cc5348323129a35fc3c2872d282629743bf90dd0ef244d40f6828b04a2295c00c8529228a1f0404c8d3100864d4404480bc86470c8c1e28a5e86470acc53686770a6629a46bc87850e5a14d452e83230fd514d612c853486470acc536813b064514d61598a6d0cee)) (q (ReplayFast.packedGroup 6 0x2402007c09f001d0ba604f84ce8433027c10c4241813e1982117c09f0cb107ee04f85b88317027c2b94165813e1222073c09f01cd002604f800882b3027c0c5414b813e0592044c9b1163a01fc557403d845e05640338075050e16fc835839501c209048a9803d06be03241c3851328e610341cc83bd240e027c36080891a1a062c338814b075a18e41748b3503f62bea31cc0c312d90ba61668b0315d607ee4238d7082971b0447a80eb0136208486e877f1af103ae8958bdf0592302a061c09b060902263608acf0636004c1978da90c7220dc0fd85af15e62e7c16b8bbe807b0e54070806720d60a0c117859901d602e48c8803d0a260224416403d80ce094c061822b1a4a072c01e40eb813e08bc1209153072a0384033906b050616fc2cc828702b201d406483870a2651cc41683990792421c90386471b5203ac1f184210586062c33886c1029621648d7891105d22112488cf9f206e39bc6b4906c90b3352c23d8eb082971b040a58ceb108a32747c54647959e0c6c141828700ea338442c8013066e20cc7fb86c10c72191c41b81fb0b5e2e9c675898e8c731b0431c88379e762d240a18e648c7320dc38a92d703f707ec5964241813e0e54070806720d608bc0ac82190bb6140c120883304a6134c31c89dd079118e604f806720d608bc10c85db0a0618e4419440d82ee2e82117c0671b1e3534564822f10b605dc20646ff85462a12098c13108da11d423b8c5482b3001428981591a9a2b2438c859e82b3027c033891103ea2be42c281110dfe05647e2823092230014289426384c615f4078828885df0fec177490d93de137c4f648bb903a2c72418c1e92469198e54880151ac2198a3edcc490b49178e29e85e28f7b37ac1a68f208d3f07848c9468ba732137c34f46878d5620c4131857d0511196e2cd84b48c1f034c30640ef81de118ca2b456f8c461f6a177c3f903490bb61e092fe85d722ec7ee82351e0d0ba638a8cea85631324343426784ce4d1c50482a31445099e3078a42838f17340d2409f813e44040e3414f8c32053c51d409f838e0d7404f41cf89764a820e3c1c704ce4bbc07092df016600140e782b118f208d498d42b184ce071c07092df016600140e792ef0562345c11a868b194d0ac613381c725de038496f80b3000a31d40e78d691a5208d43458cbc839f4bbc63a82eb05da0ba40e782ef1a5235646278f83050e0a0c6738d3902860a341588a0285df15bc63a41cf98ea0bac17682e9190231e46278f83050631ec14682b115d5071e0e381cf05da0ba448e80e125be02cc00282ef0cb6320462787bd1f0601d414381a70a6631c23dec65b019231b232dc0b318ea099c2b7c4bb0f790bbe1338c75122215bc1778c97121a008c018834d0cb50bbe25d8c7505d60bbc3de8c6d25ce08dc63c49118476244248ecdbf038e073c17682e901c2356496f8005019232f411d8c4f1f060a1c0d3853319cd244663a8c971ad23572486cc7523a634f2478c0d301fd23b620b933091cf0bf401983491e7122ee11b823b1d6d22b611d84ef00b645049268c92914308dc1588061140922561a68c8e907b0094010883d07323932440d0c10c4642fa435c95b12a6257c4b187d912b920f601080291ba920de08e8bb6906b19fc94b482b87460ef441343f19b020ff41f890a68fd73d1c4dc83fb216d1f6e25e84a1196d189625d85650c4a0fe43ed44bd897a164c8cb8cac8fc3188c25e84f11b8e1e74888815f0aca2f2204ec2ff01391f6e2c991970f8d1ef6018834d1a591d865a78760836f06dc3bd86db24d11ece7ed82351e051ebe27787868ed72eac2588bda8eb308ec6e74741846a23fa122c529048913e625a860309f218fa39fc0c900551bae3d990ea88e312ec9f3405188e20142324c6530c9113fe23984fe8db305ec7924669860228d2054c53d0151020612e8080833f067c34587da882b07cc9eb800515110a5620a82948ccf19dc3a0437988fa0de2324c65f0c91031e34580c68c431884729462f88aa1dac96145bf8b6e1fba27fc1ed247d129e15a922a88bf181c5d0863c810313fc6c884a704a6394491e916b0c0e3a5c117805525463ca422f800501660e4c1cb8fd3010217bc14087e0810340f481c8e3d202e40dc76684b905020fe41a692bb0101129e12984a68af7318c21d4539882e18ba253cd91072e129c91e845f0c0e3f4a253c3c5094d14863348ecf031e3cb2253c005087d117e1298283145910b600a8d1908ee2cd21f9c8a122c50f7e33d868317f90c1696a882084af22fc1d08b4e847b00c401184bf006a0d342648731191e34b41e3847921d2152c0f486eb26a107661a48a46834b3da40ec8f431bfe00d40d28f1483b34ce47b041d18706190a0d2c6d91e650666019873f25c900f601e8876828b06bc00a4039a1b200e4648402b8d1600ac6a181450a42044a0a2c395005602449dc819903fa018c46982810a260afc143807501c20984159824f21b2150433287bd028a0f7c5488d8306324ae438a809b252d06660158091277244bc0a2c02b0122234c03482810a260afc364828700ea17940708399073630a4320845f077e05141de8199002a2cd4592929912e1066632088e71055051632082a9079e20ac43581310c4a20741678be680571a2c0cc819f021e00ac0a2839501c2098455b8657011a) (q (ReplayFast.packedGroup 6 0x1a5478449818c62056234cc4a91771013603a8f2f1e1200c49ac9351009a013c0f4809902361a62041c1f90105257e1ae8f2a8453198c0bf8df7096a08a4921494d965227a41538b0e917b1b042e588bc8bff4f9415385fe8fcf286c5ea45cb85ae0b241538bf089bb047491c441189ba146c0b0841089bb120c208859d0c811046208848309ba32d43f3808d219e0a7a26ed2510c6e097a225c62d0c660562208d2a70a3203046278267090610441b182610a5207dc9668271011e1fe40bc83c5087e260475984690895104695382670a32030433f8c4f04a626544af846909ba25346b58283253a260491892c708220d842e54981941626c226ed2a704ce257c234851904a60304567919d0efe1eac4ca867f189e28cc4c08d6b0afa0a0c94e84dd137250aca328527136248c420849b9a54e1464060867f189e152426f89b124624b1c2088361252126c660e82c917d1137695382670a32030433f8253132a2b3c8ce877f0f56257c2348a33130235ac8808283253a166c21f8c4f030e52842a7900520e2104426e860f07da48c47af918521492606284854f09be250c9188c1d149a49c45e0495fa54e146412984830182257c284863705de25348998a33220241b41a68e6e92bf4a9c28c8253132a2b3c13384830182313c6b58283253a257c519843f220242d4836823b09c20d3414391ae92bf46743bf90dd189e0ef4208895da91e52821b1c36313e634224a6c637041524762868014922f122441b49118ca60b0a0e8c1d1079122761c083ba9137245c351405392f2014c4b447eb81aa41a2393c1f528351aae1db93d485db43641764687800a0a2a31bc637073623a2208c61908220b2450945d38b361fa2177c20b087d098e7a387eb05de3d6a029c67b126607b408d82a500a605243be87d304c625ec2e980150bb225c22e9c68903f235d44ba846912e1098e2d4889a829316a4152811b0cf607b436987170f7e052435582630ba5014e0f6896d0d0e25b439380528d0f0a9408d86d30e2e1efc0a480f10d0d226e66f89708f8f3f045d28c308ec72c8c4bd804713e11bb61a680be8d8b18c428d82e9096915c62b99395043251622aad2dd082e15542b883ab086d155696e84170956435c6614427804e0f0e25f831286ab20e41d541ab9cb639b47358df5115a376a079c4350bc9020e0bb81aa80972b841aa8b6b0096020c4fd80f305422d441ea82d7170d0d5612d80f306aa4a9c53c88471302020c4fd81e900962e0c2ce8ae100fe361c12f946908ce1dec27088350db6050c0dc819686ab012ca398a79170e0b6c57040f3884e2dac4238981010627ec0798b73029a51a41aa414d808e07a43be877f0da643740a68295837620c2079c04b084e2dac4238981010627ec0f483c3085e2dfc08e86c5091e4ad43be876d0e2e155453c80f315c20b3c5af829509622d42362c04b0d8a51cc53c46c588ce012c346847708da2e1c5c08605097b167431e43c3868a012c25e86c514f20ef41e18b7917061bb423b8d63170d1bb629388471302026c2138b6b010627ec0f4804b0b8a226c44e8491142e20148f08c890ef21dfc3c284c7096e010c01f875321ba351c27391ef24c62d443c9805b24e63612362c4270aaa2daa25ec67f09791556a39804a897b0f0c5c1442780962b8416b82c9170e2d7c2ce860728e23f4a041c083108e098465484268107109c041804a884f2e1c570804b05b629e42c28b5f059251cc5b54353872a0d7a025c4270096211c130404b809627ec5c28ae106a60a945a884b116be0b3c53c92a705a22e1a1a9cae11706211c4c094690efe43741a984bd14f201fc93183bd16f112f65708b830096211c4c094690efe1eac3be87bf06a62e1444d889d254e2e1c2869053167e136c3278c8d0afa15fc105855520761cc41ae901d0f8e390a025cb83108e26040f881fd06a62e14a138b7f28d21df43bf876d0e2e1eac6548b8715c2414c59f82db0a1a135426d864d0a4629e40888f51260646340d58b51022a119c41d8f1905a2012c2e68c8a86ab096c5c1435396e62e142138b830d8a2e145b984df108e260433d92570efe1eac3be87bf0e8a07c448889fb087e011c1a98355063612f43768b7f19322d4225ec8471302137c33d86cb0ec6158c570905319d612f42a7491189be211c4c0867b24ae1dfc3d58ca9170e153c2868ae08d8b2e0c26f8847130219ec92b87850e5a1dfc3d5877d0f7e2dac02994650a9e1b144fd857d0a12188c5a88b8705ee36ac5af82c915c1109e12d8b8516d624443928ae105460b2416a8b5116be109c53c4911970e0b5c570484784a6211a480c5030431219657982a113d520fe17892a505aa20fa423cae1108e0b5c5c382d514f2219442382c916be238430380812551219600289fb108e17ac5c248598a1a4782423c25904a62daa04fd25109a6027a37bcc4f0dab1b544ca44f984c2150412743f18dee371a0f2c01503ca078c4b643ef87e236040d283ef1ea5027e04f84f8906f027c6db406b813e01aa188c09f06211fe604f87f88ec3027c3b0448d813e1232051c09f0145039604f80e483b7027c0ed482d813e387a330c09f19ed116e04f845a8cb3027c4324649813e444a0cec09f0339191e04f86488c73027c8a845c3813e170a2dcc09f1a1515ce04f8c3c899f027c6d34489813e) (ReplayFast.packedGroup 6 0xa9434f45398b822bdc2da8015081f2d0c152811b0f961764598431d84e60b4c583417f95ee482c58340f3962e329437a831d02fe48a457b82a1054627b45a1859d01e505fe0e581cd030605fc59e844f13da45248c684351c3a2d0c59882a3081e2bdc18d87f0889f0a9c29c431d962e005458f844f03960c744f693750a730a845a192ed15ed113e3038b1724522bdc1518b4311c21a142ce844e863b2c5c3418b1f039a060c59e846d0eea0f643be87790eda1dc429c8b371662103c66081b306360d8457b92250cca0c741dd8b268a734a3c57b82a316861a142ce87d68a6b0e5c3c8453394a2423c4f7453184a2012a297c7c124f2090a28ac6e103762012028c0510c961372289c62d090914460888c6e82af04440ab44f7846a08ec2a644f586a60f22272c4c709923e4a265d2b3234a1f4a254c3b3074512866ab8022893708ec299448f95b22ba41668ada891b44041df4487a2f219aa137cee504de3b8209ac13521c503960e680e483330bfc0cc4449846e132a223c48d029507260c181c8884b0ffc29a43ad8c161d72075c0eb075903960e080e487db09cc14c43d787ae3d8c79f83ed1ead0f5ea2d83fb269906de23a93b1036e123a1e3c43f078707f4a0d43a9802e019c42a439d93d6288c16b82c905aa291450a929d13a90dce1cd83990c7d0db625490cc86d70dcc1dd418d8d0a20e40ac406187520f2202fcd9707260dac03083850a12244c02f839d046a3ebc1b682351a2a06347da439d846a383a1b6c2351ed506361a6818c86d70e5c6cb40619b2e0e5c0118d9707260f0c1c28ecf1daa3b14030804d1ba60a0476886251d7101866e98ec51d9e3b247578ed51f0a1cc48818e031d96018427b836b074a0db4220873d00520fe426082050aba0f1c661944f0a72246c7638ed1098e239c1ce92e2878f374c7628ecf1d923abc76a8f850e62440c701806109ee0db4220861511f23b2c7c287370f4e1cec36887310e7a03c476783f9098214843bb8eb90b26126c2c8937b093e1b2c20b92e31d8d0f0e1c98ec5050e01341cb8ecf1da20a0c25d866d1d710dd60a6925682bf19f433c8b1682bb057c874828d0ed2002c2eb402b83fa0be434781fd02ba04a4128815b2262452432b800506ea31cc1a084a900560a043fa8911045a47fa1bacf59000a0f243fa837507750ea6407889c874f1094952439f8c620e141cf859b0fd20eec0e282f8873f0e1472e43578c56260211cc1c303a6433c41b416da1b24f1a067c2811419027621f802280bf08d47d640358b5a51a2011ce3d20723de401a80232076017c04e8035004640ec1cd8ecd1aa206341cb9036813b00d4011903b069a017e1c99016806b40ac01a8385207500d681580352215008e2778022806b007c815805f006a027439883c32229027681584c921d24d6411f911505fa111c0674035a056007c6a884a1013a405c01a8c8f0e621524874816d26b208e411f80cf80e23ec204ec3812055017e1a69114804702741d38301096e1324018820306ae405c011834d006a4f3c23c83c7112a1cc405981e90a9643a42eb935902360264363839f1d9a121c015805f009a033c349439fa206016c3db839f16710e9e04e8301096e132410186e50e7200d480b8357872a08ec766409d860212dc2648031040635441ab87890dca1e1c35c874d0f421ce487a8511006a175c2a49017072a3b3400f805b013a1edc97b86a126be520404d83b103c605a408f875a86af12dc1d385490a221e8c3cf87390f2a00d436b901706960d5c81043a79aa205b480b8357072a408404e8ecc82db13241a68479074e006a04ec4b704060d2c6a8801f00b605b44dc80a10a6202741cf87930f3a4d3c1d38514873f158401982ff0e7a440c349839f25ca5204066902d08121fea1d3c5a30bda15fc339878b19fd027602d801f096e080c263803306960bfc04e878925021e1c93e90ff0d521ad43a690f50ce64cf4a3f92f72902175c0f481630be21be20b6c05b13720e9c1d4801f0406131c01982ff096e13949ac925f04d2152c37986ef21d243d409086b10d761d3c3d087930f0e4cf4a3f92f7290214549a785ab07ae07a40b185f1089218ba024c04902da276a230d0ed15cd109641f8bce861f15cc31881650d890ba6174835e85271e947a4418b8c92062c6d1423d8bfe1f9a045c3e70511018e045806700c613e2110cd430a2621520dfc4d10fe10516018869681b3194c23040b7886645c2026c04d016e0e4479140b7816e3cc41cb804c816f02dc7428399009902de6f68f2f004e12fc17e8cd1069a00d4398873b21d21acc4d880b7016a3c2410184c9112a00c49a8935908f2013c08d85a9047e051410b8071228a3c9c381870700b61c5c0df869301b20a4a0a2cf2f006a1cc425f87350f421cec35e911100ea142478b909109e2016411084250a5d01360268e85047a3cc411d8144847b3cbc1c28f271bda14240268e85047a3c8c7968cd113963c240c6c05b006a1cec35e818d0e62440c87484bb004e132401888950d2a4d446268479078e19e405a811b0b5214a492d844909ea0db211ec95f220105160268521028901361cd83951e463cc40268f2f0afa3c2411e8dec809b0e547918f2f13963cc425f8921061e1cc439d90e90d6601346f649cb869a37b2026d099009926e688793569363)))) (q (q (ReplayFast.packedGroup 6 0x12c45618be308170b3c02843fd85e209840028a4107aa315c15383d1a296008a1a4cca91822020c09583ed06910f361788a3f14820a9c62b83b580a2487c139834985922f8a192c72516cd0c7662985a512ae0ffc1fe93010b4a35144ab42dd8992073a15ec59d090622bc7e942859062026429842758222336a133c7e908dd040e01486d101fe002c08183ff11e21acc186826704ea0f3c0278e7484eb09d4027828484eb09d41a68285850638aa13ac2832005099e35986d1020600a447880ff001609d406683f505060a1499888ed08120af40278e2f04ce389215ec2bd1a4638ba15ec349069a3fe2142ce291b3e3ffa13ac3f507fe00a4078820d04ea51046cf8e6c84eb00a418683e70812105c2d2804f1cfe3964133c4bb098e0c9439e8731199d0856146821521ce0ab20eec2a71801035e4de8941054e269a016c267000a31145d7802d1b72095402580d7182619ec0f881dd0eaa01fc92090dd0efe27e20eecbaf005a36e4133811103b9035e5d780d705ae0b7206bcbaf04ce001462280d700ea01fc3aa81111191035e5d7802d1b721a0c1338005188a07c412a804b2482437416a877f0eaa124423393be805b099c01682d50eaa0b5c9df848305b900b61338005188a2ebc06b875505b60b740168267000a4c3a06bc54704ce035c02586870a520a1416e40d784ce2ebc0028c4504ea00b601683bd18023e4403f8401154500b61338005188a07c413a8c130cf22ebc15e919d2732137ca3287790ef61dfc32685250a46149c2be87710db643743d58c010a9e14246b5875500fe0c1444d81b9012a00b4003831d086e035c23e860506e2117420b864281af142c4719445181e1f7422a80d70dd50c7618e81c11962056ca2280f10fb90c760c3807f060a06e4a0d914901e232c4a2287d484eb0b7413a8285975e14341338005294e311213acbaf05ba14346098267000a31142938c0128d21dfc3d5854f09be0ef415e41ff97fe0944591870916ed06c657881b116510786293867f252106f632f8653099d05fe3468fba82d308ec75640e78296039c2ab4155876a4f84144411d84be0e5c17b40f388620f9a06cd3391ded014604189ed02aa2cdc02885a701e62d1459884ff100617ec3be8b1715ee1db425892c309ba2c1c1e58b3d05a6005455b847f01b103ce59880f300a2171404189ed02aa2cdc401843b162e1a2408e88150c0a0054207863d0c7e309c57b8cfb050a0a6a08ec08313da01440aa8b3710062c5c2e2843b01e62cf43ec83cd08d22c1c85094570e9103ce0aa8b3700a2169c04189ed03da119c23e87d316622cf43be876d09b901460aa8b37010627b408e8b4301e61a340f08015037a2d140bf8b0703fe119c23e8b31167a05a432291a30efa1de43b6877100a107fe30384bc82ff06f45a28b4303c20054079868d02aa2cdc04189ed023a059c0bf859d03fe2cc43228b3d08fa102a0bfcb4303c200540b382e3037a2d14079868d02aa2cdc04189ed03da047479482750b3a25dc0e081ff09223a543be877901361db43b88b27196205fc59e41ff88ce11b431e8605167906f65a181e1002a03cc1698155166e4a4c3be876d0cee1a3458384b1037a2bdc4bb82e510760f2c1288155166e020c4f6811d15ca02649d78b3d109a4dba0f0d47301e7020c4f68b1701e61c9420882a1168a2bdc16688f7160d03ce00a80f308ea2cc2079cb1702aa2cdc07983d882ff0144598412388fe47ea041cb3102aa2cdc0918015022207d40418b170e561df43b681e1168a461c2408b3d036605fa0f0c123002a020c58b82cd0b0a2c1a0bfcf6f15ed020e0aa8b371662048c00a800512ee04145a185a70d461df43bc876d0ee2020c23f8b3d02fe120c5a2417f879a11cc1e84083820a2d0c0888b3102aa2cdc041930b160e05e43ec8b3c8247048c5a28b311952055459b8187162e03cc16f4123800a25dc0f1813b02aa2cdc43f887d25261df43bf876d21ba0b6458b81e1168605fc0dd81250242048c41080bf15ee01ec03b911d0dce1a5a0f0c2d9020a2c5a0bfc155166e2cc46628b3d0b4e104c16983cb03922c1a0aac1551662078400a847503fe0c7458b817f168650bc1658af7244a2c1a0bfc17f13da10cc371431d82aa05fc65489ec83ff11d40aa817f13da17042da8af7168650bc6548b1682ab2d140aa8473166105565988b4503c200540aa817f13da10c416c9131162d05560f080150cee05fc4f6800512ee07c40968b1f092a1dfc86e82d9162e07f40ff810515ee2d0c2d485872352055412880f115ca1d9404c86ec83c305fc4f68111025a45f20bfc17f168617ac58b81ed03c24a9c5a2831d166217ec66f8af70b42420218ec17f16860a942bf417f827607840bf8259162e1c94208892b168a04dc22782cd160d05fe0bf8b1f12ee011c0f0831d0e4a131458b92a716890c760bf8977163e078409d8411168a19dca398b1724e215fa0bfc5b50cde194c342868d168a2c5c39282cd054205fa0f0c539168a00540f082d9162d07860f08b3083ff0c747f841e1802a14e45a284ff0efa1b4c1698b07002a03e429c8b4503c212c457b811b094a051c5a181ff0d1a25dc023866f163d14e600a85390b22164ca358b168b272cc416f82cb05422c1c9478af68b232d0c00a8b3101f23d3c3be86d30a9a15fea238af68a9b) (ReplayFast.packedGroup 6 0x2af2051c003000a02cc05188d48167000c00a808f04ba1c54129800527ae4a4c23b87790ea60b642008adb0a520f04a158a4f068e188c58880f90ec9028e33188f71211023e1e28fdf000707dc0648005056a104412c80030a1209741e0839722ce094c0478715014602cc0f684950ef21dfc89a87ab018a0b2416b8bee818b2db40b98c22816707dc0648003000a0ad4208839722ce0f042848259011e07b42f840a38192096412e80510b5607b41298e8a811f07dc0648003000a0ad4208839722ce142412c85c10b55000e00282b50822000c12c808f037e1b02047c11d0006001415a8411078a177c0648d5b03e6094c08e8003000a0ad420883c50bbe032412c81f71ab6097402889e513e2023c31186c1121a0f3c0bb92ad22a60402001c11d0192096400282b503ee061c6ad80b3078a0f040518253018a04dc00186b70d7a1e5439d908b01d636243a384270b8a413c725934f20dd03ae1298259000a0ad4208825d063613442c8871503da12542f291530ef210343a9859301d504de06482591ab600145aa88ff19ea1d1a062ceb3047607cc3b0828705023afc7528ef70c3e3bea051c3c5000a032421f83c1023a031412c82b5082207dc6ad825d0456043c09b814b03ae028c0bc817501d60e8c2df825322ca0dfca62857f03da0c6c028848f12122124293940284570f1400280c9078204740628259056a10440fb8d5b04ba4ab440492b11eca03ac0ba825304561c54147831b03da12543bc857f0ea6164e90c848e8aff08ec11b8d9b1afa2df41a6875883e708ec47f41738f9e2f4c3e7939b0b2504762f6825d04a6047423381f303da096400282b508221c5424887790ea603142bf81cb02ea05cc1e085f100a2164c147831b243222c45b6457f84ba047423381f303da096400282b508221c54248877d0da6031406481f71ab6052c687811501e215fc2e945f1a94203aa2f6c25d023a119c0f981ed04b2001415a84110e2a12443be86d3018a03240fb8d5b255a075c0788115037e174e0a391e920e106fe06481f7018a075c2bf92ac823b07dc064916703e6096400282b50822097438a81ed04a606b43fc81af02f205d472b85d31af21de43a981bf18563bfc7eb8235023a01420dfc0c903da031412c800508220a846ad825d078a0f041d180eb037e0d84a50924916a5174e0f6825d108e413413845ad87822da20f9c1f308ce16b20f9c253000a0ad42088259019216ac12e85d3000a09740f982d714a6532c50045d3944e53244fb45c184b2001450845ad800a07dc15a841104b203242d59167142116ae0fb800504ba01444f2825303e6277c29491e1280e1b02081c10317ad0ad62d582590192094c1e2805f04ba01440028fb71ab60ad418d81ed0e4a46743bc87530782293a2d5c253004603240fb87610ff2043c051857f878a04da142ce431c6a0a146e940cb91b6032a08ed04d15b5032e2ce80cb0d0a04740ac42b5895a017c7584239850e347209bc005087204dc20f935b087e045407880c904b2356c1d58281050e31dc11c90c7072e16ac12c8d5b000a0ad42bf87db121116ae6b68d4a8b4b2dc42868b6c8b47168c6f8801f1d11168e01080251bad164e60382d7188d16460028c4e82bf1a040af8b188aff001423d456f89d2355215ac25d00a20bec7db4113808e0ad206fc11327c2037c21d4569822210420c6c259031905ae9f0816b1189157e2b2815d1935155e1ff856e8aa747bc3ab84928a7309740288ad305aa308a29ac00504ba30d45fd85eb146114c6391868b1d6114161508a8e89bb0c0460f430f8ba60c3c1cf44bd8abe1a42252c89316651206125882c86171414185445d99f2167c2b48428889f1814a42440f8cfe14a42a98d7b2855100651589e505b62742047c1f3011e4e2c29482d713bd023e0fb8467011e459c36043fd9cca37e2034c06901210126024804c8693149c1a443cd85462a2a1a4c6790aa50a164258e0e82e305c41df80e304c506360c68271020a51cc14283490a6219fc1788a2305ce02643848b2d10e621c4a348ced02ce16b4581434984e204141788a23031a3404128804b013251a43bf90dd0e1220c458e4285802a1c24298418d92e251cc4ad818d05b626fa0c6c59d11c222bc29a818c84e309c41428c59063f1a142ce88af063d09c61388285850a2b0c16d805084e30a14561805118b209c4654844e84e331645208c57050a2b0c028844f0cf601441428ac304e226ec1a4917304a22eec0e0804b05ca046c04c93af18a211f438f8cb119b20d8461f945f17c50a162008c59050a103c60842858802316433b83cd185a09c44dd92570efe43741fe828514810ff62008c5902220ff2200c2bd08024a9c608440185e21c941a4802c879b0f34520845d0802316222ec3cd148204442078c1107fb01441fe86af05a22f8a207c2d716610f361e683bd187e09c44dd825100960144a398c571afe1de43bf913521ba28e411a9262879b304409d83cd0e490ff62008c590cee4efc23382711376067603a8af9033a024c94b42b583e235e415a892884e309640288c1104e20b54561427180a230441fe82c904e22f8a1fec0511822120c16b8c58876b1814361434986920ff411f88471376103c608845d158610441da912113ae315a22ec051081e113e16a8c1087fb0ff4608840fa54e)) (q (ReplayFast.packedGroup 6 0xc50e4755800645623a6c003112d159e00185668e93000c8b146c980061b223a3c0031f0d1ce60018c9c8e6f000c45c472b8006234a393c00311e9091e00182468e2f000c4ca426180060982100c00304011c1e00189408e07000c4a346ff800625fa37cc00312e11bd6001897a8ddf000c49946ed800625b2375c00312f11b9e00189688dcb000c4ce46e38006261a370c003133d1b5e001896a8d8f000c4cc46c38006268235dc00312711ae6001894e8d6f000c4b346b5800625f2350c00313091a7e001898c8d2b000c4db4693800624fa347c00313491a0e001894a8d03000c4da467d800624f233cc00312dd19ce00189be8cdf000c4c7466d800626f2335c003134d192e001899a8c93000c4d54645800625d2317c003136518b600189348c4b000c4c145ff800625ca2f8c003126d17b600189488bbf000c4cb45d7800627222e9c0031311170600189548b5b000c4b045ab8006254a2d2c0031261164e00189508b23000c4b1457f8006271229cc003132514d600189c68a0b000c49d44d1800626b2253c00312b1123e001896488c3000c4d7445180062512213c0031381103e00189a8866f0cdc00e440ba18e2ada0eecc4103ba28da200d447041210f21efc35b0793000c1e443d58a1a0f1628c808287830a3401b85d687570bf48a1842686ff378411d8e7c86c7129c6bf434784764a5a0dfc4730095020e1a38083020a06fa041c083037e008c9ad8363075630da1b1c08314620d1c1b18ab104e219dc2ec82d302361daa1a3c3470107020c1e28ab10782020c0df868d06fe30dc2ce845086ff0f141bf8ab0878b06fca398411186e2fec6dd82cd11ee2f6a1b1d473037d020e0df8105037e020c5fd41bf837e2ac41b183c197f60b54028436386c606fc5588c35078228c41528bab0962102c5ed43c1837e2ac46548c3706ff0b6c58f436386c630dc48c802286c730d413881bf1562079c66f802305a6364c2d0843f17b636ac5d541bf826e30d45188349186e02740df82a5175612c458f82d117b50d26208809c868f1c945fd43259d223b3c0a18dde85eb10442b49186856b4a741418640854f15742374297954a10fa132c5051559098e097801c84bb3c4c11d8e8284b308dc3f0409181f2012a006c00d00aa43ec04842558aee1de2129cb191b262c42115d0ab199d07de131802c83e724b490386c8810707cc0418ab083e7161415e8bdb059a30da041c2d50105075e00189a2837f14649ec417990ee2e82099c01d050204ca0a2c2812199001600281450e8e05e4208819791ee352a0bcc8a300090516002812b07da4c0ca124005800a075c17a82d51e0100165198137153e28cc002889902f207cc5b38bfd1736235c46c8bad03ee09545fd81bf04a62fcc351889b04561dec3bf86db21ba02f40dc8095000e051401680f708ea065a129cbfb146600147c8889884572a7c0bc85a911ae2364351889b0efa1dec3bf87170db6437405e81b90376025404b8007052e1a5c13280d31796065c8fd8bf883ef241458641bf946600145fe88991e0206fc2338a9f09261dec3bf86db21ba1f7451980051132138446b88d9175a00b441a80fd01ee025404b869683e7075c5198005113202645fe8a9f1e0206fc1ef929708ea00b20ebca3317262ec451941bf920a01fc37f417983c607bc54f41739caa4f341a69300826f0444393411d98162ed41508a3c8233265c4d782a11295045e21d802281d7045c08c86a0819710dc01140c98b521e32062d1ab243e114a059ccf11e31028e43d8428811f10f40114081884e1eb46e94003878a0964001825d01d6020445b8081011e02cc10b83c50006001412c93d70146094c19240a3a33a1de489a872514720f045f9408f81460f1412c808f010214d2047c2530192023c07580a30006001412c93d7023a0314065411d8a524e648cd40c9811e0f1400182592849023e05183c5000a09640478081158228ca040c0a3078a001421f80b301d602046ad80c9020307cc66a40eb814602cc10b83c504b2097402880eb16322c3426f8253081e2b6a075c72b0ef244d4001825d00a2028c1e2800504b24f5c29880a30166085c12c800504a6118451c83c11299032e4fa8b59054e2d8a062c00527ae46743bf87ab05922dbc26f83490b5902ce1e28003000a09649eb825d04a602cc28480c500a2028c298904d08c1031605980c900be028c2848253078a000c002825927ae023c12e80c5018250fc65240c5a33a41343bf8363114a1eaca1f88c70a9d02ce05180b3078a000c002825927ae09740628051189e14c2062c0b304a603241e2800304b2017c1e080051ab6097406085ef06c6053c519867f13f235bc6d88778816703241e28259011e000c6ad943f07aa0f0426880b31ade5092059c00527ae097402880150a621d1c4a685272732463a051c0cb011f09640478003000a4f5c05180b30782031416c82d70029031606282d529422af2062d4a1165502ce00293d7078202cc06282db2942302a062d4a1161d02cea508aa08147097400180a2811f000c047825d0147014429c82d705b62aa2047c25d0e2a094c2848003000a356c04780a30a1a02cc20085a51af20f043bc8c0b226a1d4c51c9219042e0c6c0648d6e8167028c286825d0e2a094c00180050c4235e43bc823705aa44d453f83c11472) (q (ReplayFast.packedGroup 6 0x82ca3982b2815f10c40ab408f8112367486c87e081131574044865f0026180c63187d481130224009851b08861574130808f015e1a1407483bd072e082c9df928d065e471c25a83ad082a142418c94a1194903a607480af0a36004c221855d0112098404780ed01de12d4140884081df004c2ae87d481db03a405780e30cae004c28d80890aba0984140885501da03bc50383c881df1574044826101c61c04009828122021a1432b801d075a01b4237855501de217c1a440ef8d0a146c00984430aba0224130808f072e0e9c650919b194a0f3c26f88530f4503b625a9185100e24bc19c818122ca1c7a074c0af0cae146c00984430aba0224130808f288e0a2407480ed093215e449783390fbd03b628d8013088615740448261011e0a24a2386570d0a03a442a80e522020e5c3cc851704e200b404e813b277e122c4858221117623e426f876e81d3146c00984430aba0224130808f002e1dcc0768f1f15fe0a5a057c55d0112098428d8013072e110c31e808f8c6218ac2f4865a811345cc0e2855d06aa32a43448397002602244918365041611bc19983c881130e6c1c991730382113c34492a70026146c22183970c56196c1ab85e9275a0a1c0c2808923423cf404780ab032a3d8c6b48f1081573a4c6b48e82811f064c0c787e68113004c28d844322e61574654862b061e1a2432d85e903be4a9c1788509151a117a009c3930156004a039ca5305a22862009c0e900262adc32a80890aba513c6c888b328e601cc661839707361cbc0ab88e9196a082c0b8808f0552243c47f82350949004e2ae80891b22513c28f807301d2330c0be80ab015e0a1c1c9839707361cbc00983eb1a9a04c42e2818d07fa0f5c9ed874120da0b747cf40af87260e5c055855d0112330c0be817102c102ae03980e906b6200a039c0ab050602242ae82870a3e13f4a268d9101d205f46a6868d28e60be424281c103860714077828f073601ca055c0e9015607e41cd83971abd02ae0748251015e0e4c1af80ab086a13e2055c55d015e0e4c1af839b072e0d1405580890a3e13f4661944d1b2203a40be8ce3026210ec3f385c50d1a063444f86fb05f2139400f81df039e05e411a8fbe815f15741e480ab8112157428f84fd289e330ca26817d06d607140e980ab015e0ef41cb87ed19c6531412fc48d02c1095e9948820830b148402f801482f315742848e8b00a105862f281310f462b1462d82db166503a62ae82610aba02246618d9101d20acc0b087f70cc50586044855d1b22330c15982570cc503a62ae944f1b2216cc28f80e91fed02260b083bd02c21f642ae818502f20c3c1cd839706ca097c28d846f07260224255892306821a240088013196a098442a84a30e32216ca11808f14661bdc47f408982c20e5c2ae818502f20c3c1c9839b0c2a05f40b880cb07c60bd404483cf11fe0ba42e6876f10390ba685192cf20dd022661780890f49061628d839f1fb105e621b83bd02c315741bc818505d232a413081610b3615cc3628f4d02f20f320b0c51b05d22ee4654839702c205f427c839302b64df41df802d004513e62ae810b086d0f3620a8509105d0ba62ae851b02c20ba4105877685d3146c0b0855d0cb615cc318843b07260ba41e44379872e146c0b0855d277e104431b820b011d06162ae8051030a0b5428d81610aba061456885eb13b21c945dc83cc830b146c0b08379030a117e28d81610aba2aa456889d922e605240e18bd1151506162ae837900a2146c167818522e607040e18bd1089e2fb450c81491729113e344839708bd06162ae805102fa2454560818486f3146c0be855d19522ee40c2cc1b184219246038c17174630ec554417d872e05f4227851b0aba0e1438f8379038207348b984f90cb60614105810b229113ee1ad828e82fb0e5c0be869b09f51d06487839b0e82021234dc55d0c0a1a2431e830f0eed13ee1cb844f8aba330c63584fb09fa48020bec3970d3615741308385089e1c7c1bc81cb039a05f401c828e8d3715746618d910566147c0e684fd0d35200e21c8105086d1fee0c68b108ff3069478e861f1e151fd66f383ff1c151fa67628ec71da2374c74d84bb03b11f9e6ef8ea71dfa3b7c6b48ece8fc315741e447d98aba0714058917304c11f5e34685b88fab089c1e447cb96ee2b7416d8a7487170e2c6e047a7903610423d2cce51d991e8e81b93b7216515c62ae85708b2f1564242437d8aba099c0e6837c873f15742cb862b0d8a0e7a3a3c55d0e8e14d23d0c55d00060f222f1c5410bc5000e2a180b100051e762ae8cc310de0aca0a6c76b28ee46743ce814d144515ae2b588ae829335fc0a4877c8f3f15ac5d941c7838e01321b5c4b50fd20daa153c2e701321b7a04fd42d013d000e00182a6801b000c00644f9800613e208cc003023107ce00181f2861f000c18740538006014a034c00300d1035e00180d684cf000c133479d8006292227ac00309e9022600180888f23000c45a4061800601823b7c0030edd08860018220873f000c1cf41d1800607423b1c0030ec511be001846e83cb000c0f246d580061b5237bc0030ded0bbe00182ee8f13000c43543f380060fca145c00305150ace00182b28eef000c4a1476b80062b3a3b4c00313211d860018cfc8217000c085420b8006082a3aec00310891d6e0018d428eaf) (ReplayFast.packedGroup 6 0x1c24591444996ee110e128800480e71464039442b8a321fea0cac5190329063628c818c87bf14641ef44218a3218d2138c51904e10ff628c84f487f7146429940518a320142030c51900c1018e28c806283a314640e843f38a321a1a1f4c51912190a2e28c828a8567146415943d78a322a0a1e9c5191949030628c80c0879b146438a43c98a324e9a1dfc5191789098628c8260877314641e443ad8a321c0a1d5c5190dc90e8628c8a98873f146450c439b8a322fb21cbc51913f90e4e28c8c06871f1464528438d8a3219221c5c5190b590e1628c8aa8870314645d1437d8a3230821bcc51913b10dae28c8b8c86cb14642bf43578a3214e21aac5190a690d2628c8b94868314645b043178a3229ea189c51915710c3e28c8a8a85eb146452542ef8a322d4a176c51911d50ba628c8a26856b146456942a98a322b4214bc51914a50a5628c8c22850b14645e342678a322fba12fc519171d096e28c8c6084b31f4414c4247a29e167c14191b6846b025c05f4163871a165a084c0891a6d041e16a831f0b2103862b487a6819709445bb408f882a514c3b54081896e406a013c27d0909003600681631c69003600680031c8500361868e011c8213241018e35097e0bf4013873f21320e1c71c84ef01021eec398873b22221ba4368808f1c8a15942b18e211c761eec39d86d10e62440c026800d0bee5202047c73f009a0a0c71080d31142041c70781870e15020602683fb073238fa013ce011c8213241018e35097e0bf46e98081004e013414382811c8a38841fc85651c7e08ec31190ff09de0e0c71c40819c6a39047008dd30102085c2648203097e31fc65687310e661cf487491030f2a023c71b84ad222e0f4c23892e10e36169c293854b14720424382805b09de520432885f50755023e71a8dd3195a038439891031ba6008c1ef83a507661edc71c40279ba638d401384bf07fe0fd41fd80231c8a38ec71f856d01960c4c398873d2206023c20484171c6e445c700408f87c6116422083171c7102066e98e35097e383c0478e45046a091c1fa83fb004638ec71f82590102032e1a284ad082e032c39486ab0431096601384bf08921cd2123c2351ba614240c78284846b013404782871c89023e6e98e35011e383c026828104b238820b1d339004503ae294809905ce07c48ce94170e12413469882570ef21e1401f8043226a45143e084f100b203ac02ec05d02c620a2075cd850d4a4d4407586f282c702640b1420b8062013a0b1c16702c614ba027c01f009e112435641df9a4e46743278464836f169c06881bb04ad068e0238295028d06561e483810c85064e1ae8232831b10bc1e44185827e3a520c0c07f0cfe38520bec25b031905e633d84ca82e3000c89e416d91963ec20b0c4c10a01057e2a3815e82af52242434155857a10da085c431226103be0018d6a81db000c15a40e982761d5a073c0030d12449a01ac7090069021614380848193079c0db4029805220f2057c0470989023e11d8556811304443904083920220ca009c2e50191000e041855d01d20f241c283970112513c6618003011e004c098888d082e0df2041c003011215c42ae80e907923674009808302fe0bb2041c003011203a46ce843f01060f1c3ce408381d2000c21f855d079202246618013021a203c041833504cd020e00180e9087e054c047855d0792043440789170106004c09680af011215c466180e710ee03b4077810b09be240a085c509226503be047808917b22abc1698c3081db03a4057808907260e5c047889f01da137c0d140ed811e022454d408381d2000c21f80af011215c42ae83c90736367402f8393072e023c0098271010605cc20b833507721e643e686fb113e12241a6887720f21d1c2e68b4081d302242ae800301d2004a057c0030112004c2ae80af01d310bc2b8810a815f0e4c001808f0112004c00a80af086615c463b817f0ce2091ca238eb50f42105c00180890ae2023c00a855d00a203a40a683f31bb103a62b3890905b22c444f280f9022502be047801503ce0224047842d0aba014428480af163a2c845918587016502be044808f085a15742848051209a44cc26f8ae704a20a4a001c013000602242ae8d910a3e13f41cd898a80070e6c0448003002602bc19780e91b3a056c70e8385138503a604780e927c2000c04480130aba3384a2c820a81d303a400180890aba147c27e801319c25164057832f2332023c6a7848507de0582074c0af0112000c009842101d202242ae8d91011e15d433140e98aba03a4680820a81d3157466187d70b3d02be9e4800380261574057842b0caa19943f0846f0006071417c8260815f022400980e908ba004ca2380e901121574661944f1b22440407684290caa02bc044855d0a3e13f4a26808f05f203bc0e088ef0716118c0b040af815e0982077c0890aba147c27e944d289e023c00982f9226207040b5846304bd03b604780890026157421085b90d2244c40aa40e98bca004c2da80890b32179c346855d1b22513c12380af82da0aca047c55d011e098455b86530caa51cc0fc80891986004c2cf80af071e0e8404681f323b24efc3cb83e905de10a2057c0890aba330c047826128e6167c55b865503f2004c5c982ef072e4764867845721a9023e1cb8013011e0e6c05780891b3a157466188e919e6))))) (q (q (q (ReplayFast.packedGroup 6 0x3943cc8271029a1ce414e8ceb0d81041e1c382610c860ee204ec10900ce0dc204dc37104c1006604e8019013604dc149409b813a055400c810706fa19fc2688183013a09848cd8aab17ca01fc70a885d15824a5c078812901364634604917522d209e4111829d066e0a3a083c09d00320b5416481552336041c00c8261013a2b0430383d702b6463421b917522d237dc14e827904961f7c19c85bc87af027400c81550552032ca3487790ea60984880860700061cfc1408d6d22ea21d418d94231672281c55d41298c0e072c093812922ea37dc3ef4155a8a64c0c096815485930a4c121d30315f22e4a04ec0190196090c04e82c9008e134416b85d6859328a416b8a54813b090c00c80cb013a465402384d105921b8204ec09d0196090c00c841115821c5c2f7804707d5090e00c80cb04860f5c006841115821b5438b80c10bde19fc67583eb85aa28a21ebc2430032466c208800c8487006400688bd003209841dc8293001a090c0018177053a230c739424387f6090c16b85cb07ab23dc243424386fa1434612401984a2032c1ea801907ae18942c882db0bae090c0dc80a10d2a45cc16d85d703ce19fc0e081fd19620dbc2138d7908da1dec82686db237a03e4336424385b6175c294867f07d607040fe836f1af21de489a82cf048649ac37043eb85b645cc2eb43d7819600641eb870907a90f5e1ea8a7d0cfe0b6c03f8ceb172232a44ff401981960f5495383eb003211441eb8b9113fe19d4675445187aa4a9c00c8111085211445b182d11721114604c82568033175c00c82d102221b84214c0650d5d0fae03a92a701960f541f5801907ae2e444ff8675022603c435782d116c50f5e38480198c4a175c00c850d1f110f561b2836b01320f5495383d711e601cc18283eb80ea2e4a1eac365013207c4001846f0552208416d90dd04b60b3c3bf839b28f236621dac0031bfa3d9c0ff8f128197032c18f808886e343641dc41ff84c208fc26484f2819730bc06583710c5e07c41e2867f0926494c5ba825117fa00141ec40cb8c5e07c447e88fb078a07fc065847313a6216405985250a4612e42c1927c86e311a423a8c331566181465783b883af0a1c35486b321d21e6c9a88e0d051a0a04106408987720dc41308fdf0a86032c1e285891b360b5c47b8537053a075c5cd8089044e07c450f861117ee05242d78bfd01a20c6c05c437186e21f1c0ff83b486e307fc12880cb078a0ed43e583710f9e01943d4913507aa12149b78217228a1e421eac1ff078a000c77f84f70f210ed6a39800322020e3c015809d20e23e847398d6921710e7ea39838fa5f60f1a1b8c2d105b62a4a1b0c0031f4642fc82090771ad239e21a3c6cd0506156a196c717029e0304421848685eb41a4727907b1e8206d483f42e99afa1eca063c37107710196032817703f21cfc295406585d234dc3858065058a194c17c81fd018d0ba6364875b0e164dbc9b1872b0a7e0a0c16292430cba194c32f860b115e0be40e181fd10b6134c17482f507d60ccc19683b885eb10a40988485022e42848598f5b216e06d473742e985f207f42bd8c76852f0dbc405880d06c103b653f80e78e120ad2039c0e7052e014403982db06f101ce073829700a201cc16b82e880e751cc0fc80e7052e19dc1b781f101da09c4028838f0fa6161c3bc877b226a1ed403982f904a2194c1cb92a90132085c121864d068e18a2076c0e7052e11cc13840e784e201441da846708ea11a41bc82f501da039c1cf82c905d10ed6028836f03e20c7c1c787d30efe43741da83d506f10ed61b781f100fe0b5492083b505d10f5620883d9254e0ba21dac251072d0eb61f489e686df0dbc28280190b4a0b54377436f8dde00642d2836f059e1aea1b7c3ad0032169416d86830cfe0ed4228877508da079c18f85ed0ef244d40018d35096215f42f885a9234e434426f8251042e19f431683bd06dd0ed61ea80030dde00642d2847d076a0b5428243d58032169437782db0d050dbe51c869280330dbc28286ef00320b5c341401986de141407784110b3a1c1c2f6801907b10dbe9538683075a1bbc1ea82510c5a14a438384731a750066234801886c300d44e64019a54e1044392850505d2289435192c724621de41b0801914410bc61788260841703ac105416188c64b1a02ec7510f720dbc0b0845480b31f040188059003e017224cc2e50b5e1e3a246d359006214b2245c8c707a507867a28df31e6e07647864183830630940f08aab05b62c620f0c183184a13441be8c1308e6124c3bf87ab03c2149c24541e18306309423f8c0923f62f541688b18830713441be8183155648c49638c0906c207820c1c4d106fa12340c1917a891b1c7c65883611812154c23a8c1289172cfc58c4487919e283ca0444719a06139a237c2a900fe0d92232c1c71eb9118e1c38462835304440d44463890605c222fc135087503fe01080ff0b8e4c5222ecf7f203a0764813445984e2310c7c88672889f0e2c286848e87ab1a0c28683ac83ff0f540654197847e0982065c0cb16ee1a0422783c4819709445ff872501962c8c0cb88a68197032c55a81ff17fe0b5459141ff820a07fa065c68103e20f148ce867f08ae2c8c92980ca88af16142c44449841609120ffc681078a30e435187850e5a112489081fe88931a041e28449089f) (ReplayFast.packedGroup 6 0x511c1ad873f02b207ec66e82890006027c0de4049803a0ea406b810900ba10ec3cb838706b6190c39f804d001a00841ca80750006012405182710246195432e850d0c7e116200ec38700ba035c1ad8643072a000c39f804d001a008403a86650cae197c2a0853d049a04dc00e804904e2048c286942d08b100761c381f30e7e4fcc00e875b1b520a2200ec38703e64fcc39f8003011a0c4409a801d0c7e0a241f0859e826f20cc2f0412380ba00341a2823f000640747bf90450976341418a4107807e05040108c09180623740ef82570d9606dc9ab80950b15035e011839501ae0a0c091810706da096413b853a8247094439f859d0bc6166401e822105660e6445f410780ba0d7c18d82510e7e056c03a80c10e2e041c38593d721b2420c0a741078e2e0304208814d090e19d484483bd029d035e128873f0bca041c39f8289288e37bc02e835f0bca0c6c128815b00ea0ef413880d70ed6420c0ee4107873207da031c14d0ded017602e82510082048c083800b0b8a000c39f828302b604dc6c48cd50846008c0a6870b1a6e1b2486c8063067d053606084110a1a121a09bc05d00820e5408341238082008c020800b0006128411d87a50e7e1194128805d024644041e741238e7e056c11b85c50c4617347e78e710e16050c20883d50d81038e00182e880bb094402e409da6b208d4626405d8082002c2e28005004501061dc90d90016171404e8443015602740338b9304a208fc00585c5000601742e685cf09be136424588f701c60b541c682ed00fe078c8808cab11362c041ef83b3069a0114020809507463a74134802d08ce03dc3b2405d8016027412880ab00ce2e4c02e83d311ee038c16a812282530b6c14a41238006002c071838d00fe3c0c1c085a90b8a440420a8ee1160217440dc802d07fe1b72071c38505460c3a02ec09d00160944055806717261714001805d05aa0b5c17982a301c644046b681031502164c111939928ca149c2be802d086e2a1c50384171c3a0642081c003020346ac34c92090506195465d40e38cc623dc547405d801609440558067172608fc07180b70e6e0104001841527324674a32864d0a46149c29287790efe1dc43d5854f20a608ec60580d919563b8475482570766084c0dc809507463bac353846700b9038e055809d00ce02dc0058251172608fc0019101082a35b418d85c500064e648ce864f0a4614943be877f0ba21d143d5857d069e153c17b8d1d05fa08ec9048ea9040600c410990f5005a16043c3409d8156038c04e806780ce042204ed1010139038e07182510156092400585c501120554a128ca1044623dc303829d1bee09e43ef8bbd067210da071c0ab038201b43f68f4d00161714a118a0707bd034e24382d10479032e33188f714e502ae97e800a80df0c7497a879880d30a3415690e7042100e625483b8801744040054019852e01ca005c01900161a3417c81c3041251cc01c873f00ca1d6c03484eb045e0a22034c019001651cc01c870b077201a4364873f0d1a0be40e281c1020a0c7c128817d00de0eec05585d50bcd02ae3ad89dd11da1b2403a8d4f02c604c40248361046e02ac78d81431c3500e600c800b020a032c0018d6d020200e406983df13ba01bc04140d38196006400581010d1a041463b40ab80e60dbc2868bc3140102760018d0680b73a0411d8de48073032c00c800b0202000c6b6868d28e604141dc83b707660e8c01c88af0a0e241a01cc2190a262774304400b8032032c0018261013a04a48808d6d0072098411f80031ada092c00580b701563c0c6d7907b1f4e0f7c01883a50766427c02d80d3218a038c1408b2f031e050c08140e3a18a0a248058713051a42b410780e3082e0f9437984410e9e0da2069c0031f4e00c414385dd04322cbc0b28503028612d42618283042a402a055c0b704763aa447c8ee10062034c78282870bba086405581650a06050c25a84c30506085476040d3897e188c2128e9305023b042b2828d0b1a4eac10740b780060dfa005c261049608fc0018d6d016e0034005823b096e37546e684c907be034c6f28623024610946e882811b95034e6e68dd5001a0a1c2ee82191b96059428184b5044e0a0c6e880d3051a185c10887e70de21ca43888cd71bb5002e00680031bc6393c25d83df00163a0414385dd04322cbc0b28503031e12d411382831c62034c30785fd06c20fd43948e6a8017000c72784bb1c12048c7188281165e063c7c283ff0bfa1cc40058db2824705742af828d0e3a0b5c15540b784c2092c11f80031ada0c7c1a683df074a0ecc09b8ee3203a3e3482f801f006213249ac84dd0de20334388814d1a3a41fc05b82811fe6157c2b2828d05a209aa05bc003203a0c7c14482f5165e15e40a18d67016e188409186c0829b0334001828711da1fac5974137869a08ec25b88f91d3a3b64101803109924d6418084ef0de643a487a87870e9e1e4c271850d06ce110409b8ee5050e17742ed8e87028608540ed8eba826f157c2b18ebb27e63b6a01dc2610b660ae413c8537053a09240a5801d007602e2094c09d0196041e88081018006040204ec26100320c7c04e85e5007a0dc204ec2610032041c04e8039a1b2063401c409d8196006418f8395020e0e64130809d0e7e01d403385bf07724d6c01e843913ba178414484170ce2)) (q (ReplayFast.packedGroup 6 0x104001872700aa02dc0b0812880ab0bfc130805d068a000c2638055040e029c067807d039e0d7405240cf87220372053c23b096e0e4493e826f08f2029a02ac4c704c201741a2823f0006083425c84e70f2643a438d8f7104763a6200bc0d104c201741a2800301aa0a040b1815d026d0046068826100ba10bc2e2810708fe12ac2b084af0e3216642d8856b019e0504413823100aa004400b834307ca00a406ac0d501a2098402e85a3064217141a280410d8205140b1814305ba0d7472340d580063d2c11d8e8880530344130805d068a08fc001802902961c6c37990e90d621e4c06a81a510463d9c11d8e9281ab03543a581aa8297000c01b80d51f323e747cd88ad1d4500a6083846701a2098402e8345030e000c014803701fe06ac7048dcd0d9e382a01bc00304b900a617f826100ba0d1411f80030406133438d803721ea09a41ae80291a3a07843d783b48283041c2cc85b101a2098402e842f08fe15ac067811d169e093a07fc14301fd047699f87e2820f0344130805d0006144408483bd035e0a0404f87f70616055c8b28d970566093c99f80e38ed605340a794a101810376130805d068a000c6f18f031d563b8c25d81fe81a351cc1c780d1172651cc0fc804100060d140718107023a06b40d3814b08760a1c14084090cc2107c20d840b00aa094411684ed028200340b4801f04763dfc8228fe32066409c10180dc82d3000c74d8ed11d723b4c7638ed50406132488b8565096e0bfc9924141868a000c0a080b700b61734481816504760e446e1416586ba36320a0c003028204a40b1816182c23b0411d900a82c7000c849823b1dcd05860b0823b07223aa41838ee082c3000c856870d1f4d04a600181288283000c0a0815d25ca0b1c3a186a7078205a47d4415d8006051430f8ee90476425a0a2c0031f2e08ec74f41418006083416381379ff608ec75e40dd81ba0662099c003001a1fa411d845c82533c1411d90c480b7000c02d411d83f2072c0bb82510481041e07180d1172651cc083845f0ff9041e0718ab70cae03445c9947303f206b40d3814b08760a1c140866118c6106c4c5884106f612d2071c345156e195c32980d1172651cc0fc8003039a074c5a78cf321960a1c140843b088e102463182eb1b2e0e0c28384b50ac2210420b835d1a3a038c2e68107023a38c41368e08823b08dc3ac41078b9a0b1c083826d1ad23f9a083c0031eda08dc7cb40d181a20d1400585c50e7e0f1a068c73f03f20104044808d073222fc84391d909f501060688041057a0fcc21f40d1a54e118c0018261003a113201ec05d21b2459401e40638232047406880630ebd034608381290232098402e813300fe0342099c1070252018c08c811d04c201741de867f060a06ec55085d91801041e09480630232047433f813b0ed6098402e823f000604cc2318161007a301460488dd11be077c1b184d5008600fc241835b021201d418281bb012a4b2c0838409180203d4234819904d23e4a099c12900c6046408e94690efe1eac3be87bf04c201741de8c0918162cfc32783bd18024e3460541298232047433f813b0ed6030c11d94a080c7046408e813b04c2017421d944700c60ef430c40638cfe1dac06180632941048e2dd84d2823b04ec08e837d0246452c1e44123823a0df433d811902761dac130805d000609c41de83930186495c03a807f0ef61dfc1c287b521ba048c14a84630899048e66f84730b0e523c5a5411d827610ec3929447077d046608c838d023a17ac1b2411d85ae0c7c1aa41198276047408c843b0276511c38b872482330c7c08e82d702761c9439388f702310476091811d0b8204ec3b5843b04c2017418f84610a1a5284168868f0d8e150c0bb829d065202e2091c26100ba10bc26894470292174a08ec67f04c2017416a866b01f2468c3be86d305b6118408e842f09a21534a2385d2823b04ec18f843a81a30ef4550402f8d2e00bc01980d082130d741d140cb8006319478940a38146032c1c282d70569032e16a81288147020402e8a910a6e028c1908aff10ba1f0c25e8293099e02b4140810d2912121409884fb0f4502b647b828902b618e415d82790862170c5de40a3952223dc39b84150102007410080cb0c4200ec2ca9489049212140988837064a0a2411d807f0afa02cc132409f825e05140548132810302042a0853d0cae000c32d8cba81031f8c12588010cc5007600e8d370442195c32f854104a20dcc114401d80ba035c1c3803d04a2007201ec543016244fa00ec399003a035c39f807500ba0d6c04681090ed6027c208832d010200f42cc88bf0565027e13187d10159020602e807501ae00743b58081070e0d6c1ca873f065a22bc0f980a3013e04747c88118814701742e28345047e09c4039879918a61c3c1f38497034a1fe43c983f921d2221204fc50d06c20b5c3ae8c2b10863002040c42f288e0cb200ec3990e7e013402e800d0042035c1ca834506b600742e28049204a3ddc16e901080930174006834500060944024901b1eea407404081fe809301740068345047e000c855822b03b21ccc7be879508e1007602e801d075208840c3810901ae0e54001838706b61cfc0268345047e10ec2048049013e194c0f993f3051236a40668f95215618347c7409f81ae00741d4810900ba10ec02484190f2e) (q (ReplayFast.packedGroup 6 0xde0018038806b0b942d7878c80671e0c3f9873d0b063cd2010c0f9004100a604a91ea804307a40d1401787220d7a008c35928d1003e18f8009001e00547db874907a20144a34875f0efa2c4457686d31181003e8a58c4e801300240038011001e00a40108201002e018c310401784c20204331803b0511003e014801100120084003820104c20204001828905ee005c3038ac104f609e42d987df1fee039400784d30969005e00b803304c100a600382610022020401080290b3a005c21d8c630506196c3e4803387a6032c33f823b007a030c18c40298022001c331828329120984051801d00a900460358029002251c2014c009000e0044130801d0082008401484bd022e017c124824b026a318c26787fd053a00cc01a835d19d100d60318a2280671f941444029800e098408e8033115e0d741ad80288067001c130811d085e0074035847f00820024141859928ae08644458f650c261e7c11180a6805300240038011009a0034130801d00060d142e282190092347401981ff1eed00460038261003a041c0038261003a00240108f65169e00a401a803d006e08241ad8010806b05dc1f68df7053a16cc13c864704461f7c198828e805300240038261003a2d3c7b2847f00820a242108029038200d420687c90b2a088c14e865f037a062c053c927066202e201ac041000e0984010803d006e047410c85990c26093a014c009000e098400e8b4f1eca069c958817509f500261de803500d6119c0038041079a0084130876b09221dfc86e8281018a068400b80f10052092432c8009022a04e40088725256a28844ae80728023001c0108261003a005c00880368053001c130801d006a01040358281018a066c010801700060afc6cb80d306b60046014801080d7001c130801d020d00d6003828704c2007400180350146365c1248021000e080441b40358042000c18f82f706b6037a010c02102a605440038261006a020442e8aff021a01ac27d4021800e098401a8081086a008405680a70476032c303850e81971054130803d063252841e940ad897a133a053c021231a029c32986331742001c01a8261010221bc127801d0006459408440a7800e00d421a802104c20204437824f231a105400e8431047e18e41418103027a00f48b2831907a6466ca5085270cfe4674285942b0efe0d741ad90dd02661c7c9318a810b921b1c3c493df081d0086003918d04c200d40408003014e0a2417b8021074e0a7429b8279207e134a010c007051203cc09d8003068a02b411d80cb06ba059468e8021032102b6003828901e6098400e8192814f001c1308035010210d425e886f049e198c29b80ac80ab000c24281311d9e08ec820402184c208fc0ff848d0042071a01ac00704c200745c94007814e01c40fe82f9006a001c0a8805526c6244403581cd02f60d6c5de40558502001e0538071000e207c0fe82f90ca60194001918d058a0d744154035806a029c0388ca9000e034402a4035850e01c40fe82f90ca60cf40534019803200d415284b1061e164c3848a6e806b29f42c88851109e00d41544071800e10ec053831f000e034406e807100ab094402a4071814e0374346806500060be445781c1058a094403840dd814e0c7c346800701a2176c17c81c304120374242828326c609440538065000601c6038810881bb4dbca449487090201c2053c0a7063e037465480a681d30aa4167839a81bb001c21d40cf859e1b0a053c0d104a2029c06680cf01ab0b3c13340cf859e1b0c3848b64819b03b424740a784a20b4405380b785b616ac3848a70814f0b6c1d040a585b601f616883a080ab000c242805503a901e69b7805580e2521a003c34501a210bc003843100aa0ef4074840904a201e48ce8a8d0ef244d43a9807d14ee1c24253407d80fa1c240528a7c80fb1ae42278a392736085c03e85aa814b10243848b3924be46c4a238a6e80f30c5c13882a906260e2c3518779226a1d4c51c939b1aaa486410b83a109d201f42fd80ec80ab094402a4007886201e400387b080fb000c1238d34800f0dbc03f80730e1219fc23a82571c2a138404b8095000e03dc1a28251102e206434b407983ce10bc1289447059e01e403e80a501420b6c5c887090bad029605082db04b50286001805a80fb079c12894470cf601f407c84750fa61df43bc86d3226a1d4c2a680a11c2e0d5a050c475288e09440508e170d690286a238409068a1c2429483bd0d3e02842b783b080fb511c138804b0e120524337407980fa03e403c8b6307361c24370407d84e2012c384864a80f319ec23a87d30efa1b4c2a68e170dc5016e3038d3522e607045d04055939a0de4384836e8067000c68e804101a209841de823f00660154190842f05121dac00b83e7032209c433f84951a4e1dfc29387ab20a6310a02ac0d1006e09d40fa8f6f26061444016812708fe0f940c8403781a2452c0714033801a406c7be81d9204900a604a80790ed6119c89b80bc802f04641b7401181a2041c23f826100ba10bc00883e3023a02e4679824f010612d4112801706160c842e28345047e01040c3800300aa0a24014827f093e03343608727006606ac2b1805a80670bfc07f8033008609a401b405581a2041c23f826100ba10bc00883e3023a02e4679824f010612d4112801709da1714140810701a2) (ReplayFast.packedGroup 6 0x41578025068a010c04c81f128d2095c0089417209a1de4278915d003e44d437e82450d624d12021c06502161be42ff8b9300f2005466286448003000c1a280090a1a056c38480231f4239cc00081d7217100be0fe802f0012056c8a4803d85f20a04488402f855e1bd404c81f11a62095c008904d096e13c41f8915c80270094294810b068a0b9c33f8013007a010c59d8887168e222437a85a7013207c4a3482570022505c3bc821b003e1e2c01782b702421a92021c025007a0024a2982cf019900f658587090d85004e012867f0a52042c1a282e7002600f458286d7161251a404c81f104ae169c3bc904d0f16186c019403d80260024a2980b680270094168804302160b4c00a811126064634009846715f206a2009c5f30cfe14a402581f1007a1b9c1ed801280974c0c08a867f0a5248fc3bc8785226a15dc025809904ae004441282a700ea081410e805902de144423f887880971da4375404382564474981800705a60052019c0990a52124c9c388250ef212dc89a844922890096012803309620982019c04300ae098402580df006651cc0388087009a03fc35b408785b60142026c67705b6277c56b82e502360132038c0330b8a0c5c00a850d001600242f2804b0afa11cc059404d809a17640c4807080af010c019810504c1010e130804300ae0c7ca3981050cfe2ba43508a7f140201fc025804d88ea03e470a404381ba021a01fc34d080d00961308025007e010c026809115d20b4ca398014812300fc021804d010f0244084404d9952277a021c03f004a010c65492a7059e2732021c03f004a010c068945305a22802021c03f0086280416d89cc8087010c00583210211010e2e2804c807f00fc09d8025008651cc07b8a7f059e2ba202bc5c504be1674028800b00121792021c04d0192042201fc02505a200fca398032807f040c00a4025804a02845b140258b8a0c7c5b2802513ea2b64190800a804b009453882db15b100961a0867f0dfe07c42e28891111e061ca398b5905c200945ad804b08e613fc16b83d90efa1dfc3c286d30ece437401f80c301d900fe0148095017e00fc021813f0dbe015c04391eb0d7a036c39d8403080a13043d64095837602d40a34029828603d407d80bf017608d40144025830e19fc1a281131b4a23cc0058025012a025c8f580f5009504260198b9081ef0c7c06ec26119520326178810f01ba02844ff8b6f254e29f4573804b00fe032206ec411021e012c050836b13fe29f407c847503022b9a050c04d04c10246026810f00662dc412f85eb14021d7c1518b5701223d4453f409185aa2ba2026c04d00662ba408781f10096024453f80d128a6280455b81490caa194c5ab920b053632d4a238b650fca2e244418283050223bc1f78b8b071209f2048c10f0066013412f94690efe43743bd86db15d222a4455807f08ea1f7412b889b01fa03e407b8095012e28040138696809b32a4953804d13be273416780a113e901368b981c3254e043c001804d054a0244025810914de0bbc07c8475030102469538ca90cf6005402880dd09622b641718167009601c6a34877b0db611d49348515016a0612026d17303864a9c654867b021e0dd4038804d002901c60118071080205245a6404d8046037422982810122013208bc0090045043e31280330d42000c14586b904c232a41b791730386012c7a780f90efa1b4c2a686b502130a7c259828305ed00ce01986b704c203fc16886ff020f10a4140840a81ff0b6c35c403380660dac0f88ae7001614341b58d77077a07aa019c26101fe00cc33b93bf1726119c0ce403381fe041c0f8803313be14340258d770b0e11cc3268f188067041c0f88677000635fc3be877f0f7e1eac084868b03be008c1b184db09aa034401f804310ae2b7408792bf0aa2193c291835d06b643bc80e8033204d043e084802301a203740f886270c4605e4a238ae28213041c6bf87790cee0424286862301ba519425885490b9215dc56c41099afe1dfc3d5877b0f6a19dc2a785510b9a19340df8628820f0e5c02880d100460a9417788f705a20d0207fc0ff14fa0c5c0f8804b0b0e11cc48e80b281ff098416d80ff08ee07c433b805109261e041698ad909622b5c2d4804b0b0e469c05985490c3a004a081c2db05a62b6207fc2db15cd037606e89de81db0ef45ae40df83e207b41b740d3958e4162035c06b077a044403580d328e610eca23800304a2061c1c882390012014c028834508ce460c0f880df0ef21dfc745820509e244d486e91470d3a007c05a821f06b60e0c12286690415037e028801113be2b9c06ec14915ad034e130809f0fee196408a806b0012014408880f101a601847db842f02be4b2a069c261013e043c0888287050201ac3fb86590012066c23385691212313c21784eb115e249442a82c304620ddc065c0af018b029c36040af888a2c42053c2cd05422baa035c10f02220e7c13087f7013e196409c81d080c70ccc1dc406180a23edc57a82fa80bf1d247db8eb1015e235202ac865085501260cf8659006d010602e8260804f0d140fe82f9195200ac329804102221cfc21b80492202105c1a2800307720ecc01c8335004d01261a28041021a1cfc088800303fa0be432b8ca900c235b41dc842d101e0eec1c1817280830d141e1403d83e21baa01dc65d11c9)))) (q (q (ReplayFast.packedGroup 6 0x1be45798b11165a07bc19d401b812e014426b80090276152c2a4801b0042022c7874029869a1fd2010c069003a00849ac8ea1005100d61dc80c707060ecc42481728053015c1f38ebb0f6e3fa2010c54507ce388a00ec34d0a8a0f9c10683ff0f79006e04b80510df22bcc5968b3528d218743c08034801f025c22b8ed68013008400481170012008c010800900920f4400e809505060a1c001800d068a065c30a859b001e10ec07b84630812318c19184b501ea02dc2768797026a249c20b8419089605c41ca8f952156006c22e401d8092008400483d1012a03bc00740098092065c014801d00120a0c02680e10b3602d41b680f504b1013614182870afa065c00e876b014623a47b28467053203040a680b3090d00260248197005200740018009009a038405a88f7013e466c2328d5709361e92026c049032e00a401080a3009a0ef4071404d8052065c00e8003004223dc04f804c805301243b58021032e01443aa8c4f04ee00a418d919d0ef21d4c59c894d0bf237a40548262801301240108197001200f462740498092008c024802100060c7c0cb8025085e00f402a828705060d6c01dc219017200ec041945701d9015600488d511a20e4400488d108ce50cc1ee80f100c101260108003063e065c0248009003a028c2f29153081a0a1c026c009009a163c508404d919a2842024c76b00420c7c02485e522a60ebc02a890908e648fc3be87790eda1d4c026835306be0e44042404d9212159c1418051032e0c6c59c804d065e0c9c06b8b0f014e27a2026c90900c603f2024c021032e0094217803d00aa013403f835d0091013602885670ed646743bc87530efa1db405c89dd063603f459c89e905422bc2024c021000634740288197007a159c3b5919d0efe437418f890900aa11cc21780250b8a0d141ad80b90092013444084e509ce1e4c874809d1f46188c7d2404d87062424239804d00d605aa026c28901ca0f9c06585450ab23c3c0c880af05620a8436040498ed6065c05f80dd01261b6405e807501d2198a01ec35b005304bc061827701ee1fc413180a9024603d2010c021008201440cb804d0ed6001401e8755233a511c3be843d0e8a027c0148d89084635941418dee80530c34014831b01fd00a61a8834f008e0fa2010c02100820c7c02f4021808201443b580ad063e00a42b389090cfe01248a985e500aa0084031c2d9002a10340624049863e01040148909015a065c880805508e6012407d817280930104014843900aa02b40248283050e065c012841701da018c0414049a2020104028876b233a1de43a98567032e01bc1dc80b1009101be037808781f6000c18d8417167206440438545069a0e641c186f305ea1d3c02b40fd95da483c5894029863e065c01285b7243e027c10487ef04e632d40e180fd0ffe198a010c051233a1dfc86e877d0da6279443088630226008401440ad80820c7c081847b0159040e47b8588805708fc0154025823a0092066c23f0199028e0518024803b0074012409f813e009200cc23f0031004e11f8012800308fc000402f847e00ba03cc23f00f103fe0ca802481fb0ea401240fb83a2009207bc7e3004903d629d802481db222c01240e999e6009206ec8550049036e57f802481b308fc54e40d790ea0092054c0a90049035642e802481a308fc97340cb853a0092064c6430049030e3808024817f093c01240bb8496009205bc249004902c60588024816b1c5c01985ee812b313c04a40ad8082017a052c0410a61012e020804a80730d1401c8d888143095424a40978012010204ac76b00a6024602880910ebe2bb2048c0510ebe094c58d402b827600ac13040879e1e06449ac854481030f3c3118cd480930144627831f121219d42b3834501e2000c21c87db083e044c024862080ff313c18f842f04322424304879f08e6032a015c02f005501c68b982f727d101765ee819080af08cc3db90611e6e06d482b404d8ed6012e2988050807b01046274033807a00cc004807f03c6012c02680d7004a098492082cf00ca1afc3a983fd0636486416d8bde809b00f40198009068a01fc0018187009a098404080a31da63a6c0068ed1096e07fc2e280ad0f4901360198009007a01fc1288001004a2d5414382810bca1e9401e807f030e0b6c54d825b291211ac5e1404b877a00ca01ec03d009600cc004807f063e013413080d70f4a2d540ad83ea809b061c001807f0066012c01e849d0c82119c18f8261001203c411087a505aa06041be403d8096000c32084670d1218ec17b831f1a6a00cc004807f030e0be412881c3004a0a7c01e87a5178603a2025c033001201fc0018187050e012c128801316aa1c2c0b68023046e2332025c03300120a1c0ad834500fe098411f80d716aa012c06c8283073a3a947478ddd01fa1232025c03300120a1c0ad807f04c2035c5aa807303c60d7c1de831b21060b54510404384a2009201ec73f0eb61804144403380fe017401280991602002a017c01304c1007e376874d05be1be2009c00119520004012801306de01cc1a2802f254e4aba000c345004a00041b78073002627c400f802f8a5252fc0198bc2803f11cc4f5401380e60dbc384802480030c8400080510012514c009801f014a035200fc07d0569004e00080510012056c8a481fd007900060098025005e) (q (ReplayFast.packedGroup 5 0x14a4173800906de204c40889f1013219fc8ce8011209a11dca0b82570ef213c40228077226a016474a81150802278408f82d30a5d00260029473002a0c7c02885290012011c3b186751af211dc3be877f0eda1d9c3d583470dce43dc002804728e600541a5920f0bfe05fc2be817d01f200fa004c00528e600540f3831f00a214a4173800d00121bd433f8d79209a1df43bc86d3068e1d8430e86e700ca1e2c08d82912316051a007c0510a5200249cc86ea8013014404c9416800b00240078197000600148a4945302b60074143873f0502006c8ba8641002e0c6c00f80232336355c11d87a4803f0024007815b013e119c007802300a21d3424987790ea62ce41de81b0803700240079453032e006c051802280370074004800f000a056c1438197013e0434047945322920054216802100361e8c00f80168043003c011401f885a005425e80f1032e007c00d80bb0f46198c242845b0391007e18d805102be1d342488e150ef201d43a9832b167206c2002c003001e0024020805102b6023c00e80a5000a4404143873f19aa08e447f808100720ee41c183a521fa034c84d401d8012003c28e401b9cd22c62007c00f06ba002404b800f086a04ec01780030036040412180d5003a019c05d81e50862009465c8021231a007c2be828322ea45941d1847d08ce112c05785a100521f143914029812e005416594292335007e004800f027600bc06a80030036007404b84350202090c00a801f00ce009465c8021231a02ec1a282f70512134c07980cb254a08cc2a28f0f032201ec246402586b6003a010c48900da387200ec0db0566166c24e401b8012090c004800f086210d404b805103ca0054216801b003e024401684930efa1db40108aed16322c4c58d85a90366049420982d3162a0f2c0e48afc80370024007813b005e00f2007d101001e006c04b819700120354028801d02aa079400a804b086e0b0400f802d233a11d43bc87530136019c05d8025123e021c225841d1a650096244815300da1fb450383b8803b003c00d80970012014400e8437025a4c0c0f2804b005a00845768b19163616a426f85870ba1008604b801505b233bc149401d80123d448d582730cc5006e04b80051d61003e0cb8009004a036c03380d522020c7c219801d001e0a0c5c9801b007500760048067021a0444140848900da2ef400dc6632912121401b400f8012009406d806722020c7c0078097086651bc00185c5077200d4064831b00420f7404b83b9006a032418d8021074a006c02e82888037025c18d802100a2002409d84d70036007403480291f19007600e8ff307ce0fda010c09700a2) (ReplayFast.packedGroup 4 0xc00380130276002400686eb00a612c4a2385ff0b4e003c37a801180e20a0c259400f800a1b5c00981ed00a219fc29480a0801b0014028867f0a520c7ca398d471a0205f437a80150dce17fc24c864500f21d82004c00500860074003c005008601442948001000e19e400486eb273200ac06f4009800a001c02180510a5200041739153063e3654346947302b21bd400a85a10b6a0b4c0f386d70cce01e43224007800a010c003800f00a234c41d6805100220814004800c800f0014000804322a6365434681590b4204140029473063e10b404c80510a520b9c33f9469297e20143bc87630c3a1e2a000c0050002001c00585c5002e32a40138088802f001400380aa800300140218001002e004c09d801f2296014a00fc005003b004c02894690ef21d4c008820501d60bfc59c83bd10d9006e25987ef196a0a040468ca2802f001421f800f004e19e2007c0050276010c0288529013207c4a348d310022505c82682570ef212dc89a87c10062013c0138004801307a4023800e80030014082800528e6005418f8009085e05f400086f50bfe3314322807905a61b5a000c00528e6005418f800102fa03e4216805128d200443be82050ece03ac17e830308050026028800913ce219c33c800d90d203aa004c00528e600540f3831f00a2))) (q (ReplayFast.packedGroup 3 0x14021800b002607b400885d706ca14a42868d768023001401180430bca454c6ca868d02b20a1c14188cd0b1e0c24007c23701a205b2006c00f0045002600280070002010c004800d000a004c019800300461c2400b92a705520a94008830e802f001401980130e12008c00b801900360a9400e82d1002a0a1200ec019002a0d2200dc25b05a20e6a00cc1070009005e00280230276033400c807c802b001455b86550035003e25082871199003600280070016010c04c80010e1219ec1e288f3005601ca004c005000e00cc00080430bca454c18f8d950d1a51cc0ac80e70e120b441d082830611001e00280010086) (q (ReplayFast.packedGroup 2 0xc00080070012002c18f92a7000a32a41b7868900b60044006800f0e7e0a1c75980d90c75003e007858e8023164416786e08017001402180010012002c015836e8017000c00080070012002c011800d054a0044227801900260d5416883aa8027143400a85de8023008c15282db000a177c25880ce8017) (ReplayFast.packedGroup 0 0x50086)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35592 : (runProg 6 (evenMask 217) (s35592,get4 s35592 0) p35592).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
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
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4283 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4323 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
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
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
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
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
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
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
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
  intro h30 h44 h48 h82 h84 h86 h88 h90 h102 h104 h106
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u66 := (R u90 (R u84 (R u82 Z904 82) 84) 90)
  have u114 := (R u90 (R u84 (R u82 Z905 82) 84) 90)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u92 := (R u88 (R u84 (R u82 Z1007 82) 84) 88)
  have u68 := (R u88 (R u84 (R u82 Z1008 82) 84) 88)
  have u116 := (R u88 (R u84 (R u82 Z1009 82) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u94 := (R u30 Z1500 30)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s35592 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4028,(R Z7623 u44 44),(R u1 Z3 1)⟩,⟨(R Z810 u112 112),Z4965,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R Z2157 u44 44),(R Z5725 u106 106),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z3151 127),(R (R (R Z6767 u68 68) u83 83) u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4304 u86 86),(R Z7771 u44 44),(R Z269 u38 38)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5115,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2384,(R (R Z5982 u68 68) u92 92),Z2384,Z2384⟩,⟨(R u63 Z3273 63),(R Z6883 u68 68),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z481,Z4588,Z481,Z481⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5355 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2739 113),(R Z6264 u83 83),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3536,Z7033,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z659 79),(R Z4806 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5489 u106 106),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2968,Z6580,Z2968,Z2968⟩,⟨Z3762,(R (R Z7342 u83 83) u92 92),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4080,(R (R Z7655 u44 44) u92 92),(R u1 Z37 1)⟩,⟨Z1048,Z5004,Z1048,Z1048⟩,⟨Z2229,Z5750,Z2229,Z2229⟩,⟨Z3194,(R (R Z6806 u68 68) u92 92),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z320 15),Z4348,(R Z7833 u44 44),(R u15 Z320 15)⟩,⟨Z1400,Z5140,Z1400,Z1400⟩,⟨(R u49 Z2518 49),(R Z6038 u83 83),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3325,(R Z6924 u83 83),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z525 15),Z4688,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1783,(R Z5380 u86 86),Z1783,Z1783⟩,⟨Z2806,Z6326,Z2806,Z2806⟩,⟨Z3585,(R Z7104 u116 116),Z3585,Z3585⟩⟩,⟨⟨Z710,Z4848,Z710,Z710⟩,⟨(R u102 Z1970 102),Z5603,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z3018,Z6668,Z3018,Z3018⟩,⟨Z3813,(R (R Z7390 u44 44) u83 83),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z148,Z4148,(R Z7683 u92 92),Z148⟩,⟨Z1141,(R Z5039 u106 106),Z1141,Z1141⟩,⟨Z2295,(R Z5821 u106 106),Z2295,Z2295⟩,⟨(R Z3228 u94 94),(R (R (R Z6826 u68 68) u92 92) u116 116),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4464,(R Z7850 u116 116),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1495 u94 94),(R Z5173 u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2549 49),Z6096,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3394,(R Z6968 u116 116),Z3394,Z3394⟩⟩,⟨⟨Z576,(R Z4744 u106 106),Z576,Z576⟩,⟨Z1815,(R Z5411 u86 86),Z1815,Z1815⟩,⟨(R u127 Z2850 127),Z6446,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3649,Z7135,Z3649,Z3649⟩⟩,⟨⟨(R u79 Z742 79),Z4896,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5645,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u127 Z3063 127),(R Z6704 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z3861,(R Z7450 u116 116),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4269 u86 86),Z7747,(R u1 Z213 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5080 u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2344,Z5872,Z2344,Z2344⟩,⟨(R u127 Z3255 127),(R (R Z6860 u68 68) u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4524,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5320 u86 86) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2668,(R Z6150 u44 44),Z2668,Z2668⟩,⟨Z3462,(R Z6998 u116 116),Z3462,Z3462⟩⟩,⟨⟨Z618,Z4765,Z618,Z618⟩,⟨Z1871,Z5451,Z1871,Z1871⟩,⟨Z2912,(R Z6490 u92 92),Z2912,Z2912⟩,⟨Z3703,(R Z7166 u44 44),Z3703,Z3703⟩⟩,⟨⟨(R u15 Z759 15),(R Z4939 u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2125,(R Z5687 u106 106),Z2125,Z2125⟩,⟨(R (R Z3119 u92 92) u116 116),(R (R Z6728 u68 68) u116 116),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩,⟨Z3926,(R (R Z7573 u44 44) u92 92),Z3926,Z3926⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4048,Z7629,(R u1 Z7 1)⟩,⟨Z934,(R Z4984 u106 106),Z934,Z934⟩,⟨Z2189,Z5730,Z2189,Z2189⟩,⟨(R u127 Z3162 127),(R (R Z6777 u68 68) u83 83),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z273 u38 38),(R Z4311 u86 86),(R (R Z7788 u44 44) u116 116),(R Z273 u38 38)⟩,⟨(R (R (R u90 Z1337 90) u92 92) u94 94),(R Z5120 u106 106),(R (R (R u90 Z1337 90) u92 92) u94 94),(R (R (R u90 Z1337 90) u92 92) u94 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5996 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3294 127),Z6892,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z485 u26 26),Z4632,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5361 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2753,(R (R Z6282 u83 83) u116 116),Z2753,Z2753⟩,⟨Z3543,(R (R Z7056 u83 83) u92 92),Z3543,Z3543⟩⟩,⟨⟨(R u30 Z679 30),Z4827,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u102 Z1955 102),Z5498,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2979,Z6608,Z2979,Z2979⟩,⟨Z3767,(R (R Z7357 u44 44) u83 83),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4096 u106 106),(R Z7659 u92 92),(R u1 Z44 1)⟩,⟨Z1069,Z5010,Z1069,Z1069⟩,⟨Z2238,Z5766,Z2238,Z2238⟩,⟨Z3198,(R Z6812 u68 68),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z340 79),Z4365,(R Z7837 u116 116),(R u79 Z340 79)⟩,⟨(R (R Z1415 u20 20) u26 26),Z5145,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u113 Z2530 113),(R Z6056 u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3351,(R (R Z6929 u83 83) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z543 79),Z4708,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1797,(R Z5395 u86 86),Z1797,Z1797⟩,⟨(R u63 Z2815 63),(R Z6338 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3617,(R Z7112 u92 92),Z3617,Z3617⟩⟩,⟨⟨Z719,Z4854,Z719,Z719⟩,⟨Z1990,Z5611,Z1990,Z1990⟩,⟨(R u63 Z3025 63),(R Z6674 u44 44),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3826,(R Z7397 u83 83),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4168,(R Z7687 u92 92),(R Z162 u20 20)⟩,⟨(R u88 Z1158 88),Z5044,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2304,Z5837,Z2304,Z2304⟩,⟨(R u63 Z3234 63),(R Z6842 u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4484,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u30 Z1502 30),Z5178,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R u49 Z2598 49),(R Z6108 u83 83),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3412,(R Z6974 u92 92),Z3412,Z3412⟩⟩,⟨⟨(R Z588 u44 44),Z4749,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1822,Z5431,Z1822,Z1822⟩,⟨Z2860,(R Z6456 u92 92),Z2860,Z2860⟩,⟨Z3661,(R Z7142 u116 116),Z3661,Z3661⟩⟩,⟨⟨(R u79 Z746 79),Z4903,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R u104 Z2081 104) u112 112),Z5652,(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨Z3080,Z6712,Z3080,Z3080⟩,⟨Z3868,(R Z7465 u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4275 u86 86),Z7757,(R u65 Z227 65)⟩,⟨(R Z1256 u26 26),(R Z5085 u86 86),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u48 Z2349 48),Z5938,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3259 127),(R (R Z6871 u68 68) u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4536,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5326 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2672 u20 20),(R Z6160 u116 116),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3467,Z7008,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z622 15),(R Z4786 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1893 u38 38),Z5456,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2940 113),Z6540,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3716,(R Z7171 u116 116),Z3716,Z3716⟩⟩,⟨⟨(R u15 Z763 15),(R Z4944 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2134 u106 106),Z5700,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z3123 u92 92) u116 116),(R Z6733 u68 68),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩,⟨Z3954,Z7589,Z3954,Z3954⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4057 u86 86),(R Z7643 u92 92),(R u65 Z24 65)⟩,⟨(R Z939 u20 20),Z4991,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R (R Z2211 u44 44) u47 47),(R Z5735 u106 106),(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R u127 Z3166 127),(R Z6783 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z294 u66 66) u86 86),Z4323,Z7793,(R (R Z294 u66 66) u86 86)⟩,⟨Z1350,Z5127,Z1350,Z1350⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),(R (R Z6012 u44 44) u68 68),(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,⟨(R Z3316 u112 112),Z6897,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u90 Z497 90),(R Z4651 u106 106),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R Z1734 u38 38),(R (R Z5366 u86 86) u106 106),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2776 u38 38),(R Z6290 u83 83),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3559,(R Z7064 u83 83),Z3559,Z3559⟩⟩,⟨⟨Z689,Z4832,Z689,Z689⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5508,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R Z2989 u26 26),(R Z6620 u116 116),(R Z2989 u26 26),(R Z2989 u26 26)⟩,⟨Z3774,(R (R Z7365 u44 44) u83 83),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4116,(R (R Z7675 u92 92) u116 116),(R u1 Z91 1)⟩,⟨(R (R Z1074 u81 81) u86 86),Z5018,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2277,(R Z5773 u106 106),Z2277,Z2277⟩,⟨Z3214,(R Z6816 u68 68),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z346 79),Z4424,Z7842,(R u79 Z346 79)⟩,⟨(R u30 Z1452 30),Z5154,(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u113 Z2535 113),Z6072,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3357,Z6936,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z551 79),Z4733,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1801,(R (R Z5400 u86 86) u106 106),Z1801,Z1801⟩,⟨(R u63 Z2826 63),Z6410,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3632,(R Z7116 u92 92),Z3632,Z3632⟩⟩,⟨⟨(R Z723 u94 94),(R Z4861 u106 106),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z5625 u106 106),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u127 Z3045 127),(R Z6682 u44 44),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3832,(R (R Z7429 u44 44) u92 92),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4183,Z7737,(R Z166 u20 20)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5054,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R Z2316 u47 47),(R Z5844 u106 106),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z6847 u68 68),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4504,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u30 Z1509 30),Z5190,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u113 Z2634 113),(R Z6121 u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3420,(R (R Z6979 u92 92) u116 116),Z3420,Z3420⟩⟩,⟨⟨Z595,Z4755,Z595,Z595⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z5436 u106 106),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6473 u44 44) u92 92),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3670,Z7151,Z3670,Z3670⟩⟩,⟨⟨(R u79 Z750 79),Z4910,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2089,Z5657,Z2089,Z2089⟩,⟨(R Z3092 u44 44),(R Z6718 u68 68),(R Z3092 u44 44),(R Z3092 u44 44)⟩,⟨Z3878,(R Z7481 u44 44),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4285 u86 86) u106 106),(R Z7761 u44 44),(R u65 Z239 65)⟩,⟨Z1261,Z5090,Z1261,Z1261⟩,⟨Z2355,(R Z5958 u68 68),Z2355,Z2355⟩,⟨Z3264,(R (R (R Z6875 u44 44) u68 68) u116 116),Z3264,Z3264⟩⟩,⟨⟨Z459,Z4552,Z459,Z459⟩,⟨Z1606,(R Z5344 u86 86),Z1606,Z1606⟩,⟨(R u49 Z2707 49),Z6168,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3503,(R Z7024 u116 116),Z3503,Z3503⟩⟩,⟨⟨Z643,(R (R Z4792 u86 86) u106 106),Z643,Z643⟩,⟨(R u102 Z1899 102),Z5463,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2952 113),Z6553,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3733,(R Z7330 u83 83),Z3733,Z3733⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z4951 u86 86),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z2143,Z5707,Z2143,Z2143⟩,⟨(R u63 Z3127 63),(R Z6739 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩,⟨(R Z3988 u86 86),(R Z7594 u116 116),(R Z3988 u86 86),(R Z3988 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4063,(R Z7648 u92 92),(R u65 Z30 65)⟩,⟨Z1025,Z4999,Z1025,Z1025⟩,⟨Z2218,Z5742,Z2218,Z2218⟩,⟨Z3183,(R (R Z6788 u44 44) u68 68),Z3183,Z3183⟩⟩,⟨⟨(R u15 Z308 15),Z4340,Z7804,(R u15 Z308 15)⟩,⟨(R (R Z1388 u83 83) u92 92),Z5135,(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R u49 Z2510 49),(R Z6024 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3320,(R Z6919 u83 83),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z517 15),(R Z4668 u106 106),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R (R Z1762 u66 66) u106 106) u114 114),(R Z5371 u86 86),(R (R (R Z1762 u66 66) u106 106) u114 114),(R (R (R Z1762 u66 66) u106 106) u114 114)⟩,⟨Z2781,(R Z6304 u92 92),Z2781,Z2781⟩,⟨Z3578,(R Z7077 u44 44),Z3578,Z3578⟩⟩,⟨⟨Z702,Z4838,Z702,Z702⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5597,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u90 Z2995 90),Z6660,(R u90 Z2995 90),(R u90 Z2995 90)⟩,⟨Z3799,(R Z7371 u83 83),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4128 u86 86),(R (R (R Z7679 u44 44) u92 92) u116 116),(R u65 Z127 65)⟩,⟨Z1086,Z5030,Z1086,Z1086⟩,⟨(R (R Z2290 u106 106) u112 112),Z5788,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3224,(R (R Z6821 u68 68) u92 92),Z3224,Z3224⟩⟩,⟨⟨(R Z375 u40 40),(R Z4444 u106 106),(R (R Z7846 u44 44) u116 116),(R Z375 u40 40)⟩,⟨Z1490,Z5169,Z1490,Z1490⟩,⟨(R u49 Z2543 49),(R Z6084 u44 44),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3375,(R Z6959 u92 92),Z3375,Z3375⟩⟩,⟨⟨Z562,Z4739,Z562,Z562⟩,⟨Z1811,(R Z5406 u86 86),Z1811,Z1811⟩,⟨(R u127 Z2841 127),(R Z6438 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3639,Z7131,Z3639,Z3639⟩⟩,⟨⟨(R u15 Z732 15),(R Z4884 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z2010 104),(R Z5633 u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z3056 127),(R Z6692 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3849,(R Z7433 u92 92),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4256 u86 86),(R Z7743 u44 44),(R u1 Z200 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5075 u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2326,(R Z5851 u106 106),Z2326,Z2326⟩,⟨(R u127 Z3251 127),(R Z6855 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4515,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u30 Z1516 30),(R Z5315 u86 86),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2655,Z6132,Z2655,Z2655⟩,⟨Z3445,Z6993,Z3445,Z3445⟩⟩,⟨⟨(R Z614 u92 92),Z4760,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1846,Z5443,Z1846,Z1846⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R Z6482 u92 92) u116 116),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3686,Z7162,Z3686,Z3686⟩⟩,⟨⟨(R u79 Z754 79),Z4918,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2102,(R Z5665 u106 106),Z2102,Z2102⟩,⟨(R Z3097 u44 44),(R Z6723 u68 68),(R Z3097 u44 44),(R Z3097 u44 44)⟩,⟨Z3884,Z7485,Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z250,(R Z4295 u86 86),Z7765,Z250⟩,⟨(R u90 Z1267 90),(R Z5095 u106 106),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2367,(R Z5970 u68 68),Z2367,Z2367⟩,⟨(R u63 Z3269 63),(R Z6879 u68 68),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z472,Z4580,Z472,Z472⟩,⟨(R (R Z1655 u92 92) u94 94),(R Z5350 u86 86),(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩,⟨(R u113 Z2727 113),(R (R Z6246 u83 83) u92 92),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3519,(R Z7029 u44 44),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z648 79),(R Z4797 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u102 Z1906 102),(R Z5481 u106 106),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2958 113),Z6564,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3758,(R (R (R Z7338 u44 44) u83 83) u92 92),Z3758,Z3758⟩⟩,⟨⟨(R u79 Z787 79),Z4956,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2153,Z5712,Z2153,Z2153⟩,⟨(R u63 Z3138 63),(R Z6744 u68 68),(R u63 Z3138 63),(R u63 Z3138 63)⟩,⟨Z4008,(R Z7602 u116 116),Z4008,Z4008⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4032,(R (R Z7624 u44 44) u116 116),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4979,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2158 u44 44),Z5726,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u127 Z3152 127),(R (R Z6773 u68 68) u83 83),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4305 u86 86),(R Z7782 u44 44),(R Z270 u38 38)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z5116,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨(R u102 Z2394 102),(R Z5990 u68 68),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z6885 u83 83),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4621 u106 106),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5356 u86 86) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2744 113),(R Z6272 u83 83),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3539,(R Z7034 u116 116),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z660 79),Z4811,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5491 u106 106),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2971,(R Z6584 u44 44),Z2971,Z2971⟩,⟨Z3763,(R Z7353 u83 83),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4084,(R Z7656 u92 92),(R u1 Z39 1)⟩,⟨Z1063,(R Z5005 u106 106),Z1063,Z1063⟩,⟨Z2235,Z5751,Z2235,Z2235⟩,⟨(R u30 Z3195 30),(R Z6808 u68 68),(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨(R u79 Z328 79),Z4352,(R (R Z7834 u44 44) u116 116),(R u79 Z328 79)⟩,⟨Z1401,(R Z5141 u106 106),Z1401,Z1401⟩,⟨(R u49 Z2520 49),(R Z6040 u83 83),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3326,(R Z6926 u83 83),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z530 15),Z4692,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1788,(R Z5381 u86 86),Z1788,Z1788⟩,⟨(R u63 Z2808 63),Z6328,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3604,(R Z7108 u92 92),Z3604,Z3604⟩⟩,⟨⟨Z712,Z4849,Z712,Z712⟩,⟨(R u102 Z1975 102),Z5605,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u63 Z3019 63),Z6669,(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3816,(R Z7393 u83 83),Z3816,Z3816⟩⟩⟩,⟨⟨⟨Z152,Z4152,(R Z7684 u92 92),Z152⟩,⟨(R Z1153 u24 24),(R Z5040 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2300,(R Z5822 u106 106),Z2300,Z2300⟩,⟨(R Z3229 u94 94),(R (R Z6827 u68 68) u92 92),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u88 Z382 88),Z4468,Z7851,(R u88 Z382 88)⟩,⟨(R Z1496 u94 94),(R Z5175 u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2594,Z6098,Z2594,Z2594⟩,⟨Z3395,Z6970,Z3395,Z3395⟩⟩,⟨⟨Z579,Z4745,Z579,Z579⟩,⟨Z1817,(R Z5415 u86 86),Z1817,Z1817⟩,⟨(R u127 Z2852 127),Z6448,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3651,Z7136,Z3651,Z3651⟩⟩,⟨⟨(R u79 Z743 79),Z4897,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z5646,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨Z3068,(R Z6706 u116 116),Z3068,Z3068⟩,⟨Z3863,Z7451,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4271 u86 86),(R Z7754 u44 44),(R u65 Z221 65)⟩,⟨Z1235,(R (R Z5081 u86 86) u106 106),Z1235,Z1235⟩,⟨Z2345,Z5882,Z2345,Z2345⟩,⟨(R u127 Z3256 127),(R Z6861 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4525 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5321 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2669 u20 20),(R Z6152 u44 44),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3463,Z6999,Z3463,Z3463⟩⟩,⟨⟨(R u15 Z619 15),Z4766,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1885,Z5452,Z1885,Z1885⟩,⟨(R u49 Z2920 49),(R Z6492 u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3704,(R Z7167 u116 116),Z3704,Z3704⟩⟩,⟨⟨(R u15 Z760 15),(R Z4940 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2130 u106 106),(R Z5690 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3120 u92 92),(R Z6729 u68 68),(R Z3120 u92 92),(R Z3120 u92 92)⟩,⟨Z3930,(R Z7576 u92 92),Z3930,Z3930⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4049,(R Z7630 u116 116),(R u1 Z9 1)⟩,⟨Z936,Z4986,Z936,Z936⟩,⟨Z2203,Z5731,Z2203,Z2203⟩,⟨(R u127 Z3163 127),(R (R Z6778 u68 68) u83 83),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4312 u86 86),(R Z7789 u44 44),(R u102 Z277 102)⟩,⟨Z1341,Z5124,Z1341,Z1341⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6000 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3295 127),Z6893,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z486,Z4640,Z486,Z486⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5362 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2766,(R (R Z6284 u83 83) u116 116),Z2766,Z2766⟩,⟨Z3553,(R Z7058 u83 83),Z3553,Z3553⟩⟩,⟨⟨Z680,Z4828,Z680,Z680⟩,⟨(R u102 Z1958 102),Z5502,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2986,(R Z6610 u44 44),Z2986,Z2986⟩,⟨Z3769,(R (R Z7359 u83 83) u116 116),Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z88,Z4100,(R (R Z7662 u44 44) u92 92),Z88⟩,⟨(R (R Z1070 u81 81) u86 86),Z5011,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2240,(R Z5769 u106 106),Z2240,Z2240⟩,⟨Z3208,(R (R Z6813 u44 44) u68 68),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z341 79),Z4367,Z7839,(R u79 Z341 79)⟩,⟨(R (R Z1416 u20 20) u26 26),Z5146,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u113 Z2531 113),Z6062,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3352,(R Z6930 u83 83),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z544 79),Z4724,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1798,(R Z5396 u86 86),Z1798,Z1798⟩,⟨(R u63 Z2820 63),(R Z6340 u116 116),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3618,(R (R Z7113 u44 44) u92 92),Z3618,Z3618⟩⟩,⟨⟨(R Z720 u94 94),Z4856,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1993,Z5614,Z1993,Z1993⟩,⟨(R u63 Z3030 63),(R Z6676 u44 44),(R u63 Z3030 63),(R u63 Z3030 63)⟩,⟨Z3829,Z7422,Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z163,Z4172,Z7733,Z163⟩,⟨(R u88 Z1159 88),Z5048,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2312,(R Z5838 u106 106),Z2312,Z2312⟩,⟨(R u63 Z3237 63),(R (R Z6843 u44 44) u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4488 u106 106),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u30 Z1503 30),Z5184,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u49 Z2607 49),Z6110,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3413,(R Z6976 u92 92),Z3413,Z3413⟩⟩,⟨⟨(R Z589 u44 44),Z4750,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1828,Z5432,Z1828,Z1828⟩,⟨Z2870,(R Z6464 u92 92),Z2870,Z2870⟩,⟨Z3663,Z7143,Z3663,Z3663⟩⟩,⟨⟨(R u79 Z747 79),(R Z4905 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2083,Z5653,Z2083,Z2083⟩,⟨Z3082,(R Z6713 u68 68),Z3082,Z3082⟩,⟨Z3869,Z7475,Z3869,Z3869⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4276 u86 86),Z7758,(R u65 Z232 65)⟩,⟨(R Z1257 u26 26),(R Z5086 u86 86),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u48 Z2351 48),(R Z5942 u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3260 127),(R Z6872 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4543,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5340 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2673 u20 20),Z6162,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3498,(R Z7013 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z630 15),(R Z4787 u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1894 u38 38),(R Z5457 u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2943 113),Z6546,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3718,(R (R Z7295 u83 83) u92 92),Z3718,Z3718⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4945 u86 86) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2135,Z5701,Z2135,Z2135⟩,⟨Z3124,(R Z6735 u68 68),Z3124,Z3124⟩,⟨Z3966,Z7591,Z3966,Z3966⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4059 u86 86),(R Z7644 u92 92),(R u65 Z25 65)⟩,⟨(R Z940 u20 20),Z4994,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z5736 u106 106),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3175,(R Z6784 u68 68),Z3175,Z3175⟩⟩,⟨⟨Z300,Z4324,(R Z7794 u116 116),Z300⟩,⟨Z1364,Z5128,Z1364,Z1364⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),(R Z6016 u68 68),(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨Z3317,(R Z6898 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R (R Z507 u66 66) u106 106),(R Z4652 u106 106),(R (R Z507 u66 66) u106 106),(R (R Z507 u66 66) u106 106)⟩,⟨(R Z1735 u38 38),(R Z5367 u86 86),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2777 u38 38),(R Z6292 u83 83),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3561,(R Z7066 u83 83),Z3561,Z3561⟩⟩,⟨⟨(R u30 Z690 30),Z4835,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5587,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R Z2990 u26 26),Z6628,(R Z2990 u26 26),(R Z2990 u26 26)⟩,⟨Z3793,(R Z7366 u83 83),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4120,(R Z7676 u92 92),(R u1 Z92 1)⟩,⟨(R Z1075 u81 81),Z5019,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2278,Z5781,Z2278,Z2278⟩,⟨Z3215,(R Z6817 u68 68),Z3215,Z3215⟩⟩,⟨⟨Z353,Z4428,(R (R Z7843 u44 44) u116 116),Z353⟩,⟨(R u30 Z1456 30),Z5155,(R u30 Z1456 30),(R u30 Z1456 30)⟩,⟨(R u113 Z2537 113),Z6078,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3359,(R Z6941 u44 44),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z555 79),(R Z4735 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1808,(R (R Z5401 u86 86) u106 106),Z1808,Z1808⟩,⟨(R u127 Z2834 127),Z6420,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3633,(R Z7117 u92 92),Z3633,Z3633⟩⟩,⟨⟨(R u15 Z727 15),Z4866,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 Z2004 104),Z5630,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z3049 127),(R Z6684 u44 44),(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3842,(R Z7430 u92 92),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4184,Z7739,(R Z167 u20 20)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5055,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z2317 u47 47),(R Z5845 u106 106),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u127 Z3248 127),(R (R Z6851 u44 44) u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4508,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u30 Z1510 30),Z5191,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z6122 u92 92),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3434,(R Z6980 u92 92),Z3434,Z3434⟩⟩,⟨⟨Z604,Z4756,Z604,Z604⟩,⟨(R (R Z1843 u40 40) u44 44),Z5440,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6474 u44 44) u92 92),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3680,(R Z7158 u44 44),Z3680,Z3680⟩⟩,⟨⟨(R u79 Z751 79),Z4911,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2095,Z5660,Z2095,Z2095⟩,⟨(R Z3094 u44 44),(R (R Z6719 u68 68) u92 92),(R Z3094 u44 44),(R Z3094 u44 44)⟩,⟨Z3880,(R Z7482 u44 44),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z244,(R (R Z4287 u86 86) u106 106),(R Z7762 u44 44),Z244⟩,⟨(R u90 Z1262 90),Z5091,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u48 Z2360 48),(R Z5960 u68 68),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u63 Z3265 63),(R (R Z6876 u44 44) u68 68),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z460,Z4560,Z460,Z460⟩,⟨(R u30 Z1618 30),(R (R Z5345 u86 86) u106 106),(R u30 Z1618 30),(R u30 Z1618 30)⟩,⟨(R u49 Z2712 49),(R Z6234 u83 83),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3505,Z7026,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z645 79),(R Z4793 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u102 Z1900 102),(R Z5466 u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2953 113),Z6556,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3735,(R Z7331 u83 83),Z3735,Z3735⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z4953,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z2144,Z5709,Z2144,Z2144⟩,⟨(R u63 Z3128 63),(R Z6740 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩,⟨Z3992,Z7595,Z3992,Z3992⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4064,(R (R Z7649 u92 92) u116 116),(R u65 Z32 65)⟩,⟨Z1037,Z5000,Z1037,Z1037⟩,⟨Z2219,Z5744,Z2219,Z2219⟩,⟨Z3185,(R Z6789 u68 68),Z3185,Z3185⟩⟩,⟨⟨(R u15 Z309 15),(R Z4341 u106 106),(R (R Z7809 u44 44) u116 116),(R u15 Z309 15)⟩,⟨(R (R Z1389 u83 83) u92 92),Z5136,(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R u49 Z2511 49),(R Z6026 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3321,(R (R Z6920 u83 83) u92 92),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z518 15),(R Z4672 u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1765,(R Z5372 u86 86),Z1765,Z1765⟩,⟨(R u102 Z2787 102),Z6310,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3579,Z7078,Z3579,Z3579⟩⟩,⟨⟨Z704,(R Z4842 u106 106),Z704,Z704⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5598,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u90 Z2998 90),(R Z6662 u116 116),(R u90 Z2998 90),(R u90 Z2998 90)⟩,⟨Z3800,(R Z7386 u83 83),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4132,(R (R Z7680 u44 44) u92 92),(R u65 Z129 65)⟩,⟨(R u30 Z1096 30),Z5034,(R u30 Z1096 30),(R u30 Z1096 30)⟩,⟨(R (R Z2291 u106 106) u112 112),(R Z5817 u106 106),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R Z3225 u94 94),(R (R Z6823 u68 68) u92 92),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4448,(R (R Z7847 u44 44) u116 116),(R (R Z376 u24 24) u40 40)⟩,⟨Z1491,Z5170,Z1491,Z1491⟩,⟨(R u49 Z2544 49),Z6088,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3378,Z6961,Z3378,Z3378⟩⟩,⟨⟨Z565,Z4740,Z565,Z565⟩,⟨Z1812,(R Z5407 u86 86),Z1812,Z1812⟩,⟨(R u127 Z2846 127),(R Z6440 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3641,(R Z7132 u44 44),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z735 15),(R Z4886 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2029,(R Z5635 u106 106),Z2029,Z2029⟩,⟨(R u127 Z3057 127),Z6696,(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3854,Z7444,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4263 u86 86),Z7744,(R u1 Z201 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5076 u86 86),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2327,(R Z5852 u106 106),Z2327,Z2327⟩,⟨(R u127 Z3252 127),(R Z6857 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4516,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u30 Z1520 30),(R Z5316 u86 86),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2658,Z6140,Z2658,Z2658⟩,⟨Z3452,Z6995,Z3452,Z3452⟩⟩,⟨⟨(R (R Z615 u68 68) u92 92),(R Z4761 u106 106),(R (R Z615 u68 68) u92 92),(R (R Z615 u68 68) u92 92)⟩,⟨(R u104 Z1849 104),Z5444,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u88 Z2900 88),(R (R Z6484 u92 92) u116 116),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3688,(R Z7163 u44 44),Z3688,Z3688⟩⟩,⟨⟨(R u79 Z755 79),Z4919,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2107,Z5669,Z2107,Z2107⟩,⟨Z3100,(R Z6725 u68 68),Z3100,Z3100⟩,⟨Z3885,(R Z7486 u116 116),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z258,(R Z4296 u86 86),(R Z7766 u116 116),Z258⟩,⟨(R u90 Z1268 90),Z5099,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2373 u38 38),(R Z5978 u68 68),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z6880 u68 68),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z474,Z4581,Z474,Z474⟩,⟨Z1659,(R Z5351 u86 86),Z1659,Z1659⟩,⟨(R u113 Z2731 113),(R (R Z6248 u83 83) u92 92),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3521,(R Z7030 u44 44),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z656 79),(R Z4798 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u102 Z1907 102),Z5486,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2961,Z6566,Z2961,Z2961⟩,⟨Z3759,(R (R Z7339 u83 83) u92 92),Z3759,Z3759⟩⟩,⟨⟨(R u79 Z789 79),(R Z4959 u106 106),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2154,Z5714,Z2154,Z2154⟩,⟨(R u63 Z3139 63),(R (R Z6745 u68 68) u116 116),(R u63 Z3139 63),(R u63 Z3139 63)⟩,⟨Z4012,Z7603,Z4012,Z4012⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4040,(R Z7625 u44 44),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4981,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2159 u44 44),Z5727,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3153 127),(R (R (R Z6774 u44 44) u68 68) u83 83),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4308 u86 86),Z7783,(R Z271 u38 38)⟩,⟨(R u90 Z1324 90),Z5117,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z5992 u68 68),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3291 127),(R Z6889 u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4624 u106 106),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5357 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2745 113),(R (R Z6276 u44 44) u83 83),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3540,(R Z7035 u116 116),Z3540,Z3540⟩⟩,⟨⟨Z669,Z4812,Z669,Z669⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5492 u106 106),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2976,(R Z6592 u116 116),Z2976,Z2976⟩,⟨Z3764,(R Z7354 u83 83),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4092,(R (R Z7657 u92 92) u116 116),(R u1 Z40 1)⟩,⟨Z1064,Z5007,Z1064,Z1064⟩,⟨Z2236,Z5752,Z2236,Z2236⟩,⟨(R u30 Z3196 30),(R Z6809 u68 68),(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩,⟨⟨(R u79 Z331 79),Z4360,(R Z7835 u44 44),(R u79 Z331 79)⟩,⟨Z1404,Z5142,Z1404,Z1404⟩,⟨(R u49 Z2522 49),Z6052,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3327,(R (R Z6927 u44 44) u83 83),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z531 15),Z4700,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1789,(R (R Z5390 u86 86) u106 106),Z1789,Z1789⟩,⟨(R u63 Z2811 63),(R Z6330 u44 44),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3613,(R Z7109 u92 92),Z3613,Z3613⟩⟩,⟨⟨Z715,Z4851,Z715,Z715⟩,⟨Z1977,Z5607,Z1977,Z1977⟩,⟨(R u63 Z3023 63),Z6670,(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨Z3817,(R Z7394 u83 83),Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z154,Z4160,(R (R Z7685 u92 92) u116 116),Z154⟩,⟨(R Z1154 u24 24),(R Z5041 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2302,Z5831,Z2302,Z2302⟩,⟨(R u63 Z3232 63),(R (R Z6828 u68 68) u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4472,(R Z7852 u116 116),(R u104 (R u88 Z389 88) 104)⟩,⟨(R Z1497 u94 94),(R Z5176 u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2596 49),Z6100,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3397,(R Z6972 u92 92),Z3397,Z3397⟩⟩,⟨⟨Z582,Z4746,Z582,Z582⟩,⟨Z1818,(R Z5416 u86 86),Z1818,Z1818⟩,⟨Z2855,(R Z6453 u92 92),Z2855,Z2855⟩,⟨Z3654,Z7137,Z3654,Z3654⟩⟩,⟨⟨(R u79 Z744 79),Z4901,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u102 Z2069 102) 104),Z5650,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨Z3071,(R Z6708 u116 116),Z3071,Z3071⟩,⟨Z3864,(R Z7458 u116 116),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4272 u86 86),Z7755,(R u65 Z225 65)⟩,⟨Z1247,(R Z5082 u86 86),Z1247,Z1247⟩,⟨Z2347,Z5922,Z2347,Z2347⟩,⟨(R u127 Z3257 127),(R (R Z6869 u44 44) u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4528 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5324 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2670 u20 20),Z6156,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3464,Z7000,Z3464,Z3464⟩⟩,⟨⟨(R u15 Z620 15),Z4767,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1886,Z5453,Z1886,Z1886⟩,⟨(R u49 Z2921 49),Z6534,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3708,Z7169,Z3708,Z3708⟩⟩,⟨⟨(R u15 Z761 15),(R Z4941 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2131 u106 106),(R Z5691 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z3121 u92 92) u116 116),(R Z6730 u68 68),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩,⟨(R Z3946 u106 106),(R Z7577 u92 92),(R Z3946 u106 106),(R Z3946 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4051,(R Z7631 u116 116),(R u1 Z12 1)⟩,⟨Z937,Z4988,Z937,Z937⟩,⟨Z2204,(R Z5732 u106 106),Z2204,Z2204⟩,⟨(R u127 Z3164 127),(R Z6780 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u102 Z282 102),Z4320,(R Z7790 u44 44),(R u102 Z282 102)⟩,⟨Z1343,Z5125,Z1343,Z1343⟩,⟨(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),(R Z6008 u68 68),(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48)⟩,⟨(R u127 Z3297 127),Z6895,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u90 Z488 90),Z4644,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1712,(R Z5363 u86 86),Z1712,Z1712⟩,⟨Z2768,(R Z6286 u83 83),Z2768,Z2768⟩,⟨Z3555,(R Z7060 u83 83),Z3555,Z3555⟩⟩,⟨⟨Z686,Z4830,Z686,Z686⟩,⟨(R u102 Z1959 102),Z5506,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2987 u26 26),(R Z6612 u44 44),(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3771,(R Z7360 u83 83),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4104,(R (R Z7673 u44 44) u92 92),(R u1 Z89 1)⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z5014 u106 106),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2241,(R Z5771 u106 106),Z2241,Z2241⟩,⟨Z3209,(R Z6814 u68 68),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z343 79),Z4368,(R Z7840 u116 116),(R u79 Z343 79)⟩,⟨(R (R Z1418 u20 20) u26 26),Z5147,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u113 Z2532 113),Z6064,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3353,(R Z6931 u83 83),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z545 79),Z4728,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1799,(R (R Z5397 u86 86) u106 106),Z1799,Z1799⟩,⟨(R u63 Z2821 63),Z6348,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3619,(R Z7114 u92 92),Z3619,Z3619⟩⟩,⟨⟨(R Z721 u94 94),Z4857,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R (R Z1999 u40 40) u47 47),Z5615,(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨(R u63 Z3031 63),(R (R Z6678 u44 44) u116 116),(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨Z3830,(R Z7424 u92 92),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4180,Z7735,(R Z164 u20 20)⟩,⟨(R u88 Z1165 88),Z5049,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2313,(R Z5840 u106 106),Z2313,Z2313⟩,⟨(R u63 Z3238 63),(R Z6844 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z406,Z4492,Z406,Z406⟩,⟨(R u30 Z1504 30),Z5185,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u49 Z2610 49),Z6112,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3417,(R (R Z6977 u44 44) u92 92),Z3417,Z3417⟩⟩,⟨⟨(R Z590 u44 44),(R Z4752 u86 86),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1834,Z5433,Z1834,Z1834⟩,⟨(R Z2880 u40 40),(R Z6470 u92 92),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3665,Z7144,Z3665,Z3665⟩⟩,⟨⟨(R u79 Z748 79),Z4906,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2084,Z5655,Z2084,Z2084⟩,⟨Z3086,(R (R Z6715 u68 68) u83 83),Z3086,Z3086⟩,⟨Z3874,(R Z7479 u44 44),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4283 u86 86),(R Z7759 u44 44),(R u65 Z237 65)⟩,⟨(R Z1259 u26 26),(R Z5087 u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u48 Z2352 48),(R Z5954 u68 68),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3261 127),(R Z6873 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4544,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5341 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2700,Z6164,Z2700,Z2700⟩,⟨Z3500,Z7015,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z631 15),(R Z4788 u86 86),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1896 u38 38),Z5461,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2946 113),Z6548,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3719,(R Z7298 u83 83),Z3719,Z3719⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z4949 u86 86),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z2141,Z5705,Z2141,Z2141⟩,⟨(R u63 Z3125 63),(R (R Z6736 u68 68) u92 92),(R u63 Z3125 63),(R u63 Z3125 63)⟩,⟨Z3976,(R Z7592 u44 44),Z3976,Z3976⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4060 u86 86),(R Z7646 u92 92),(R u65 Z27 65)⟩,⟨(R Z941 u20 20),(R Z4995 u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z2214 u44 44) u47 47),(R Z5737 u106 106),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨Z3177,(R Z6785 u68 68),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z302 15),Z4328,(R Z7795 u116 116),(R u15 Z302 15)⟩,⟨Z1366,Z5130,Z1366,Z1366⟩,⟨(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R (R Z6020 u68 68) u116 116),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48)⟩,⟨Z3318,Z6899,Z3318,Z3318⟩⟩,⟨⟨Z512,(R Z4656 u106 106),Z512,Z512⟩,⟨Z1736,(R Z5368 u86 86),Z1736,Z1736⟩,⟨(R Z2778 u38 38),(R Z6301 u92 92),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3572,(R Z7067 u83 83),Z3572,Z3572⟩⟩,⟨⟨(R u30 Z691 30),Z4836,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5595,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R Z2991 u26 26),(R Z6654 u44 44),(R Z2991 u26 26),(R Z2991 u26 26)⟩,⟨Z3794,(R (R Z7367 u83 83) u116 116),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4125 u86 86),(R Z7677 u92 92),(R u1 Z103 1)⟩,⟨(R u30 Z1084 30),Z5020,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2288,Z5786,Z2288,Z2288⟩,⟨Z3217,(R (R Z6819 u68 68) u92 92),Z3217,Z3217⟩⟩,⟨⟨Z354,Z4432,(R Z7844 u44 44),Z354⟩,⟨Z1464,Z5156,Z1464,Z1464⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z6080,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3372,(R Z6943 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z556 79),Z4736,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1809,(R (R Z5402 u86 86) u106 106),Z1809,Z1809⟩,⟨(R u127 Z2837 127),(R Z6430 u44 44),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3635,Z7128,Z3635,Z3635⟩⟩,⟨⟨(R u15 Z728 15),Z4867,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 Z2007 104),Z5631,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z3050 127),(R Z6686 u44 44),(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3847,(R (R Z7431 u92 92) u116 116),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z194,Z4188,Z7740,Z194⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5056,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R Z2318 u47 47),(R Z5846 u106 106),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3249 127),(R Z6852 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4512,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u30 Z1514 30),Z5192,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨Z2652,(R Z6124 u92 92),Z2652,Z2652⟩,⟨Z3437,(R Z6981 u92 92),Z3437,Z3437⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),Z4757,(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5441,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6476 u44 44) u92 92),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3683,Z7159,Z3683,Z3683⟩⟩,⟨⟨(R u79 Z752 79),(R Z4914 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2096,Z5661,Z2096,Z2096⟩,⟨(R Z3095 u44 44),(R Z6721 u68 68),(R Z3095 u44 44),(R Z3095 u44 44)⟩,⟨Z3881,(R Z7483 u116 116),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4288 u86 86) u106 106),(R Z7763 u116 116),Z247⟩,⟨(R u90 Z1264 90),Z5092,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u48 Z2361 48),(R (R Z5966 u68 68) u83 83),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u63 Z3266 63),(R (R Z6877 u44 44) u68 68),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z463,(R Z4564 u106 106),Z463,Z463⟩,⟨(R u30 Z1619 30),(R Z5346 u86 86),(R u30 Z1619 30),(R u30 Z1619 30)⟩,⟨(R u49 Z2717 49),(R Z6242 u83 83),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3506,(R Z7027 u44 44),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z646 79),(R Z4794 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u102 Z1901 102),Z5471,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2955 113),(R Z6558 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3745,(R (R Z7333 u83 83) u92 92),Z3745,Z3745⟩⟩,⟨⟨(R u79 Z785 79),Z4954,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2145,(R Z5710 u106 106),Z2145,Z2145⟩,⟨(R u63 Z3136 63),(R Z6742 u68 68),(R u63 Z3136 63),(R u63 Z3136 63)⟩,⟨Z4000,Z7596,Z4000,Z4000⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4072,(R Z7650 u92 92),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z1038,Z5001,Z1038,Z1038⟩,⟨Z2223,Z5745,Z2223,Z2223⟩,⟨(R u30 Z3186 30),(R (R Z6790 u68 68) u116 116),(R u30 Z3186 30),(R u30 Z3186 30)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4343 u106 106),(R Z7812 u116 116),(R u15 Z314 15)⟩,⟨(R Z1390 u92 92),Z5137,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u49 Z2514 49),Z6030,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3323,(R Z6922 u83 83),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z519 15),Z4676,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1770,(R (R Z5375 u86 86) u106 106),Z1770,Z1770⟩,⟨(R u102 Z2793 102),Z6312,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3581,Z7097,Z3581,Z3581⟩⟩,⟨⟨Z706,Z4846,Z706,Z706⟩,⟨(R u102 Z1967 102),Z5600,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u90 Z3004 90),(R Z6664 u116 116),(R u90 Z3004 90),(R u90 Z3004 90)⟩,⟨Z3810,(R Z7387 u83 83),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z4140,(R (R Z7681 u44 44) u92 92),(R (R Z139 u68 68) u83 83)⟩,⟨(R (R Z1099 u18 18) u24 24),Z5035,(R (R Z1099 u18 18) u24 24),(R (R Z1099 u18 18) u24 24)⟩,⟨(R Z2293 u112 112),(R Z5818 u106 106),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R Z3226 u94 94),(R (R (R Z6824 u44 44) u68 68) u92 92),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4452,(R Z7848 u44 44),(R (R Z377 u24 24) u40 40)⟩,⟨Z1493,Z5171,Z1493,Z1493⟩,⟨(R u49 Z2546 49),(R Z6090 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3380,Z6962,Z3380,Z3380⟩⟩,⟨⟨Z567,Z4741,Z567,Z567⟩,⟨Z1813,(R Z5409 u86 86),Z1813,Z1813⟩,⟨(R u127 Z2847 127),Z6442,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3642,Z7133,Z3642,Z3642⟩⟩,⟨⟨(R u15 Z736 15),(R Z4887 u106 106),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z5636 u106 106),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u127 Z3061 127),Z6700,(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z3858,(R Z7448 u44 44),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4264 u86 86),(R Z7745 u116 116),(R u1 Z211 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5077 u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2342,Z5856,Z2342,Z2342⟩,⟨(R u127 Z3253 127),(R (R Z6858 u44 44) u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4521,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u30 (R Z1525 u26 26) 30),(R Z5317 u86 86),(R u30 (R Z1525 u26 26) 30),(R u30 (R Z1525 u26 26) 30)⟩,⟨Z2659,Z6146,Z2659,Z2659⟩,⟨Z3458,(R Z6996 u44 44),Z3458,Z3458⟩⟩,⟨⟨(R (R Z616 u68 68) u92 92),Z4762,(R (R Z616 u68 68) u92 92),(R (R Z616 u68 68) u92 92)⟩,⟨(R u104 Z1855 104),Z5446,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6486 u92 92),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,⟨Z3697,(R (R Z7164 u44 44) u116 116),Z3697,Z3697⟩⟩,⟨⟨(R u79 Z757 79),Z4920,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2108,Z5671,Z2108,Z2108⟩,⟨Z3109,(R (R Z6726 u44 44) u68 68),Z3109,Z3109⟩,⟨Z3886,Z7488,Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z259,(R Z4301 u86 86),(R Z7767 u116 116),Z259⟩,⟨Z1280,Z5100,Z1280,Z1280⟩,⟨(R u102 Z2382 102),(R Z5980 u68 68),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3271 63),(R (R Z6881 u68 68) u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z477,Z4583,Z477,Z477⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5352 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2732 113),(R Z6256 u83 83),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3524,(R Z7031 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z657 79),Z4800,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1911,Z5487,Z1911,Z1911⟩,⟨Z2965,Z6568,Z2965,Z2965⟩,⟨Z3760,(R (R (R Z7340 u83 83) u92 92) u116 116),Z3760,Z3760⟩⟩,⟨⟨(R u79 Z790 79),Z4963,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2155,Z5715,Z2155,Z2155⟩,⟨(R u63 Z3140 63),(R Z6746 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩,⟨Z4020,Z7619,Z4020,Z4020⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4044,Z7628,(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4983,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2162 u44 44),Z5729,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3154 127),(R (R Z6775 u68 68) u83 83),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4309 u86 86),(R Z7787 u44 44),(R Z272 u38 38)⟩,⟨(R u90 (R u82 Z1334 82) 90),Z5119,(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5994 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3292 127),Z6891,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4628,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5360 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2750,(R Z6280 u83 83),Z2750,Z2750⟩,⟨Z3542,Z7036,Z3542,Z3542⟩⟩,⟨⟨Z671,Z4826,Z671,Z671⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5493 u106 106),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2977,Z6596,Z2977,Z2977⟩,⟨Z3765,(R Z7356 u83 83),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4093 u106 106),(R Z7658 u92 92),(R u1 Z42 1)⟩,⟨Z1065,Z5009,Z1065,Z1065⟩,⟨Z2237,Z5763,Z2237,Z2237⟩,⟨(R u30 Z3197 30),(R Z6810 u68 68),(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩,⟨⟨(R u79 Z335 79),Z4364,(R Z7836 u44 44),(R u79 Z335 79)⟩,⟨Z1413,Z5143,Z1413,Z1413⟩,⟨(R u49 Z2524 49),(R Z6054 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3328,(R Z6928 u83 83),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z539 79),Z4704,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1796,(R Z5394 u86 86),Z1796,Z1796⟩,⟨(R u63 Z2814 63),Z6336,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3616,(R Z7110 u92 92),Z3616,Z3616⟩⟩,⟨⟨(R Z718 u94 94),(R Z4852 u106 106),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1989,(R Z5610 u106 106),Z1989,Z1989⟩,⟨(R u63 Z3024 63),Z6672,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3823,(R (R Z7395 u83 83) u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z159,(R Z4164 u106 106),(R (R Z7686 u92 92) u116 116),Z159⟩,⟨Z1155,Z5042,Z1155,Z1155⟩,⟨Z2303,Z5836,Z2303,Z2303⟩,⟨(R u63 Z3233 63),(R Z6839 u68 68),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u88 Z393 88),Z4476,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1499,(R Z5177 u106 106),Z1499,Z1499⟩,⟨(R u49 Z2597 49),(R Z6106 u83 83),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3399,(R Z6973 u92 92),Z3399,Z3399⟩⟩,⟨⟨(R Z587 u44 44),Z4748,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1821,(R Z5417 u86 86),Z1821,Z1821⟩,⟨Z2859,(R Z6454 u92 92),Z2859,Z2859⟩,⟨Z3656,Z7141,Z3656,Z3656⟩⟩,⟨⟨(R u79 Z745 79),Z4902,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5651,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨Z3073,Z6710,Z3073,Z3073⟩,⟨Z3866,Z7459,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4273 u86 86),(R Z7756 u116 116),(R u65 Z226 65)⟩,⟨Z1254,(R Z5083 u86 86),Z1254,Z1254⟩,⟨Z2348,Z5930,Z2348,Z2348⟩,⟨(R u127 Z3258 127),(R Z6870 u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4532,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5325 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2671 u20 20),(R Z6158 u116 116),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3465,(R Z7006 u116 116),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z621 15),(R Z4784 u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1892 u38 38),Z5454,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2932 49),Z6538,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3710,(R Z7170 u116 116),Z3710,Z3710⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z4942 u86 86),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R Z2133 u106 106),(R Z5692 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z3122 u92 92) u116 116),(R (R Z6732 u68 68) u83 83),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩,⟨Z3950,Z7588,Z3950,Z3950⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4052,Z7632,(R u1 Z18 1)⟩,⟨(R Z938 u20 20),Z4990,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z2210 u44 44) u47 47),(R Z5733 u106 106),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R u127 Z3165 127),(R (R Z6781 u68 68) u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u102 Z288 102),Z4321,(R Z7791 u116 116),(R u102 Z288 102)⟩,⟨Z1349,Z5126,Z1349,Z1349⟩,⟨(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R (R Z6010 u44 44) u68 68),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48)⟩,⟨(R u127 Z3299 127),(R Z6896 u44 44),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u90 Z491 90),Z4648,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R Z1733 u38 38),(R Z5365 u86 86),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R Z2774 u38 38),(R Z6288 u83 83),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3557,(R Z7062 u83 83),Z3557,Z3557⟩⟩,⟨⟨(R u30 Z688 30),(R Z4831 u106 106),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u102 Z1960 102),Z5507,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2988 u26 26),Z6616,(R Z2988 u26 26),(R Z2988 u26 26)⟩,⟨Z3773,(R Z7361 u83 83),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4112,(R Z7674 u92 92),(R u1 Z90 1)⟩,⟨(R (R Z1072 u81 81) u86 86),Z5015,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2276,(R Z5772 u106 106),Z2276,Z2276⟩,⟨Z3211,(R (R Z6815 u68 68) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z344 79),Z4423,(R Z7841 u116 116),(R u79 Z344 79)⟩,⟨Z1447,(R Z5150 u106 106),Z1447,Z1447⟩,⟨(R u113 Z2534 113),Z6068,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3355,(R Z6934 u92 92),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z550 79),Z4732,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1800,(R (R Z5398 u86 86) u106 106),Z1800,Z1800⟩,⟨(R u63 Z2823 63),(R Z6404 u92 92),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3620,(R (R Z7115 u92 92) u116 116),Z3620,Z3620⟩⟩,⟨⟨(R Z722 u94 94),Z4858,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R (R Z2001 u40 40) u47 47),Z5616,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u63 Z3037 63),(R (R Z6680 u44 44) u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3831,(R Z7426 u92 92),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4181,(R Z7736 u44 44),(R Z165 u20 20)⟩,⟨(R Z1181 u83 83),Z5050,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2315,(R Z5842 u106 106),Z2315,Z2315⟩,⟨(R u63 Z3241 63),(R Z6846 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4496,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u30 Z1508 30),Z5186,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u113 Z2632 113),Z6120,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3418,(R Z6978 u92 92),Z3418,Z3418⟩⟩,⟨⟨(R Z591 u44 44),Z4753,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R Z1839 u40 40) u44 44),Z5435,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6472 u92 92),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3668,(R Z7147 u44 44),Z3668,Z3668⟩⟩,⟨⟨(R u79 Z749 79),Z4908,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2087,(R Z5656 u106 106),Z2087,Z2087⟩,⟨Z3089,(R Z6716 u68 68),Z3089,Z3089⟩,⟨Z3875,(R (R Z7480 u44 44) u116 116),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4284 u86 86),(R (R Z7760 u44 44) u116 116),(R u65 Z238 65)⟩,⟨(R Z1260 u26 26),Z5089,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2354,(R Z5956 u68 68),Z2354,Z2354⟩,⟨(R u127 Z3263 127),(R (R Z6874 u44 44) u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z455,Z4548,Z455,Z455⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5342 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2706 49),Z6166,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3501,Z7023,Z3501,Z3501⟩⟩,⟨⟨(R u15 Z634 15),(R Z4789 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1897,Z5462,Z1897,Z1897⟩,⟨(R u113 Z2947 113),(R Z6552 u44 44),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3722,(R Z7322 u83 83),Z3722,Z3722⟩⟩,⟨⟨(R u15 Z766 15),(R Z4950 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2142,Z5706,Z2142,Z2142⟩,⟨(R u63 Z3126 63),(R Z6738 u68 68),(R u63 Z3126 63),(R u63 Z3126 63)⟩,⟨Z3980,Z7593,Z3980,Z3980⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4061,(R (R Z7647 u44 44) u92 92),(R u65 Z28 65)⟩,⟨Z1023,Z4997,Z1023,Z1023⟩,⟨Z2217,Z5740,Z2217,Z2217⟩,⟨Z3182,(R Z6787 u68 68),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z305 15),Z4332,Z7796,(R u15 Z305 15)⟩,⟨Z1367,(R Z5131 u106 106),Z1367,Z1367⟩,⟨(R u49 Z2509 49),(R Z6022 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3319,Z6900,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z513 15),(R Z4664 u106 106),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1737 u38 38),(R Z5370 u86 86),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2779 u38 38),(R Z6302 u92 92),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3575,(R Z7070 u92 92),Z3575,Z3575⟩⟩,⟨⟨Z693,Z4837,Z693,Z693⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5596,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z2992,(R Z6656 u44 44),Z2992,Z2992⟩,⟨Z3797,(R Z7368 u83 83),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4127 u86 86),(R (R Z7678 u44 44) u92 92),(R u1 Z104 1)⟩,⟨(R u30 Z1085 30),(R Z5029 u106 106),(R u30 Z1085 30),(R u30 Z1085 30)⟩,⟨(R (R Z2289 u106 106) u112 112),Z5787,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3220,(R (R Z6820 u68 68) u92 92),Z3220,Z3220⟩⟩,⟨⟨Z364,Z4440,(R Z7845 u44 44),Z364⟩,⟨Z1467,Z5166,Z1467,Z1467⟩,⟨(R u49 Z2542 49),(R Z6082 u44 44),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3373,Z6945,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z557 79),Z4738,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1810,(R Z5405 u86 86),Z1810,Z1810⟩,⟨(R u127 Z2840 127),Z6436,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3637,Z7129,Z3637,Z3637⟩⟩,⟨⟨(R u15 Z731 15),Z4881,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 Z2009 104),(R Z5632 u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z3051 127),(R Z6688 u44 44),(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3848,(R Z7432 u92 92),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4253 u86 86),Z7742,(R u1 Z199 1)⟩,⟨(R u88 Z1217 88),(R Z5073 u86 86),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2319 u47 47),(R Z5850 u106 106),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3250 127),(R Z6854 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u1 Z421 1),Z4513,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u30 Z1515 30),(R Z5314 u86 86),(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2653,Z6130,Z2653,Z2653⟩,⟨Z3439,Z6992,Z3439,Z3439⟩⟩,⟨⟨(R Z613 u68 68),Z4758,(R Z613 u68 68),(R Z613 u68 68)⟩,⟨(R u104 Z1845 104),Z5442,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u88 Z2889 88),(R Z6480 u92 92),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3684,(R Z7160 u116 116),Z3684,Z3684⟩⟩,⟨⟨(R u79 Z753 79),Z4916,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2099,Z5662,Z2099,Z2099⟩,⟨(R Z3096 u44 44),(R Z6722 u68 68),(R Z3096 u44 44),(R Z3096 u44 44)⟩,⟨Z3882,Z7484,Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z249,(R Z4292 u86 86),Z7764,Z249⟩,⟨(R u90 Z1265 90),Z5094,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u48 Z2364 48),(R (R Z5968 u68 68) u83 83),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R Z6878 u68 68) u116 116),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨Z466,Z4572,Z466,Z466⟩,⟨(R Z1631 u24 24),(R Z5349 u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2719 49),(R Z6244 u83 83),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3517,(R (R Z7028 u44 44) u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z647 79),(R Z4796 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u102 Z1905 102),Z5472,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2956 113),(R Z6560 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3756,(R (R Z7334 u83 83) u92 92),Z3756,Z3756⟩⟩,⟨⟨(R u79 Z786 79),Z4955,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2146,Z5711,Z2146,Z2146⟩,⟨(R u63 Z3137 63),(R (R Z6743 u44 44) u68 68),(R u63 Z3137 63),(R u63 Z3137 63)⟩,⟨Z4004,Z7599,Z4004,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4076,(R Z7651 u92 92),(R u1 Z36 1)⟩,⟨Z1046,Z5002,Z1046,Z1046⟩,⟨Z2224,Z5746,Z2224,Z2224⟩,⟨Z3188,(R Z6791 u68 68),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z318 15),(R Z4344 u106 106),(R Z7815 u116 116),(R u15 Z318 15)⟩,⟨(R (R Z1392 u83 83) u92 92),Z5138,(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R u49 Z2515 49),Z6032,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3324,(R Z6923 u83 83),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z524 15),Z4684,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1782,(R Z5379 u86 86),Z1782,Z1782⟩,⟨(R (R Z2801 u86 86) u114 114),Z6316,(R (R Z2801 u86 86) u114 114),(R (R Z2801 u86 86) u114 114)⟩,⟨Z3582,Z7103,Z3582,Z3582⟩⟩,⟨⟨Z708,Z4847,Z708,Z708⟩,⟨(R u102 Z1968 102),(R Z5601 u106 106),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z3012 u106 106) u114 114),Z6666,(R (R Z3012 u106 106) u114 114),(R (R Z3012 u106 106) u114 114)⟩,⟨Z3811,(R (R Z7388 u44 44) u83 83),Z3811,Z3811⟩⟩⟩,⟨⟨⟨Z146,Z4144,(R (R Z7682 u92 92) u116 116),Z146⟩,⟨Z1129,(R Z5037 u106 106),Z1129,Z1129⟩,⟨(R (R Z2294 u106 106) u112 112),(R Z5820 u106 106),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨(R Z3227 u94 94),(R (R Z6825 u68 68) u92 92),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4460,(R Z7849 u116 116),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1494 u94 94),(R Z5172 u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2547 49),(R Z6092 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3392,(R Z6966 u44 44),Z3392,Z3392⟩⟩,⟨⟨Z573,Z4743,Z573,Z573⟩,⟨Z1814,(R Z5410 u86 86),Z1814,Z1814⟩,⟨(R u127 Z2849 127),Z6444,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3644,(R Z7134 u116 116),Z3644,Z3644⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4888 u106 106),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z5637 u106 106),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u127 Z3062 127),(R Z6702 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z3860,Z7449,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4268 u86 86),Z7746,(R u1 Z212 1)⟩,⟨(R u88 Z1228 88),(R Z5078 u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2343,Z5868,Z2343,Z2343⟩,⟨(R u127 Z3254 127),(R Z6859 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4523,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1553,(R Z5319 u86 86),Z1553,Z1553⟩,⟨Z2664,Z6148,Z2664,Z2664⟩,⟨Z3460,Z6997,Z3460,Z3460⟩⟩,⟨⟨(R (R Z617 u68 68) u92 92),Z4763,(R (R Z617 u68 68) u92 92),(R (R Z617 u68 68) u92 92)⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z5447 u106 106),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6488 u92 92),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3701,(R Z7165 u44 44),Z3701,Z3701⟩⟩,⟨⟨Z758,(R Z4937 u86 86),Z758,Z758⟩,⟨Z2121,Z5686,Z2121,Z2121⟩,⟨(R Z3118 u116 116),(R Z6727 u68 68),(R Z3118 u116 116),(R Z3118 u116 116)⟩,⟨Z3922,(R Z7572 u92 92),Z3922,Z3922⟩⟩⟩,⟨⟨⟨Z261,(R Z4303 u86 86),Z7768,Z261⟩,⟨(R Z1287 u81 81),Z5101,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u102 Z2383 102),(R (R Z5981 u68 68) u92 92),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R Z6882 u68 68) u116 116),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R Z480 u26 26),Z4584,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5353 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2733 113),(R Z6260 u83 83),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3528,Z7032,Z3528,Z3528⟩⟩,⟨⟨(R u79 Z658 79),Z4801,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1923,(R Z5488 u106 106),Z1923,Z1923⟩,⟨Z2966,Z6572,Z2966,Z2966⟩,⟨Z3761,(R (R Z7341 u83 83) u92 92),Z3761,Z3761⟩⟩,⟨⟨(R u79 Z792 79),Z4964,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2156,Z5716,Z2156,Z2156⟩,⟨Z3149,(R Z6747 u68 68),Z3149,Z3149⟩,⟨(R Z4024 u106 106),(R Z7620 u116 116),(R Z4024 u106 106),(R Z4024 u106 106)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35592 ok35592)
