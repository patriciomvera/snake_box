import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s32116 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107212047581200) (lf 7748515306650433257508) (lf 57349)) (node (lf 30239724216359) (lf 8265096187314162008080) (lf 30239724216359) (lf 30239724216359)) (node (lf 62128917192781) (lf 7822320302841473335342) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007157) (lf 8117197971152999383048) (lf 2007157) (lf 2007157))) (node (node (lf 40134926082057) (lf 117660831105052) (lf 891806190077001770) (lf 40134926082057)) (node (lf 130853629149350) (lf 123151745237016) (lf 130853629149350) (lf 130853629149350)) (node (lf 121510733439179) (lf 1080963974449463350) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056863) (lf 8707745983091911983112) (lf 1056863) (lf 1056863))) (node (node (lf 26939175837705) (lf 981894680869027912) (lf 134152767569976) (lf 26939175837705)) (node (lf 136351858475176) (lf 963870381587218460) (lf 136351858475176) (lf 136351858475176)) (node (lf 1876131) (lf 1117009263874179148) (lf 1876131) (lf 1876131)) (node (lf 3522845) (lf 101164465455116) (lf 3522845) (lf 3522845))) (node (node (lf 1269787) (lf 981863889643995152) (lf 1269787) (lf 1269787)) (node (lf 50033081294923) (lf 8264961092519480180776) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315742763) (lf 909808494965243924) (lf 7315742763) (lf 7315742763)) (node (lf 3457359) (lf 7231925398996240449556) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1335435) (lf 963877532305375248) (lf 115459727441956) (lf 1335435)) (node (lf 31338833174565) (lf 1116971880747565072) (lf 31338833174565) (lf 31338833174565)) (node (lf 118211795902611) (lf 8855392014166615818286) (lf 118211795902611) (lf 118211795902611)) (node (lf 2023543) (lf 9002677715489687502856) (lf 2023543) (lf 2023543))) (node (node (lf 900812294115631238) (lf 900812295390167080) (lf 12348489776) (lf 900812294115631238)) (node (lf 100067571941522) (lf 954876376337989656) (lf 100067571941522) (lf 100067571941522)) (node (lf 68725987057755) (lf 8322121786) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153058960071049438) (lf 134149546344456) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 1543675923) (lf 1008919577168183374) (lf 9002956971651933814852) (lf 1543675923)) (node (lf 1614019) (lf 1008916274136809500) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 8855392031758801862734) (lf 7852564549) (lf 7852564549)) (node (lf 3162411) (lf 8117477196528920117260) (lf 3162411) (lf 3162411))) (node (node (lf 10478164982626875817996) (lf 6715398548333900709904) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 51132727140427) (lf 7896107275837910876200) (lf 51132727140427) (lf 51132727140427)) (node (lf 13429734148749317144652) (lf 882798991828877354) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3514795) (lf 9002902902068126203924) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9463472261) (lf 10939219992) (lf 6789203551122010554406) (lf 9463472261)) (node (lf 12416524425) (lf 819747494782369816) (lf 12416524425) (lf 12416524425)) (node (lf 64327672045637) (lf 900819985864540214) (lf 64327672045637) (lf 64327672045637)) (node (lf 2039929) (lf 9002758780282980319240) (lf 2039929) (lf 2039929))) (node (node (lf 13624369291) (lf 1116988376039227438) (lf 14764703792) (lf 13624369291)) (node (lf 1387172460663029780) (lf 123153624596504) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 123709890978005) (lf 963880277192048712) (lf 123709890978005) (lf 123709890978005)) (node (lf 3227907) (lf 7453223273088327909388) (lf 3227907) (lf 3227907))) (node (node (lf 1946329107) (lf 1008926176385433690) (lf 134153707094086) (lf 1946329107)) (node (lf 1026937276495052932) (lf 113258019799068) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2023655) (lf 8265123247394833252438) (lf 2023655) (lf 2023655)) (node (lf 3359031) (lf 6567779561946705330196) (lf 3359031) (lf 3359031))) (node (node (lf 1319055) (lf 8264961079325340647440) (lf 1319055) (lf 1319055)) (node (lf 51132458639373) (lf 9150539916047970631720) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194287) (lf 945863680263340100) (lf 16175194287) (lf 16175194287)) (node (lf 3441009) (lf 6789149506826970382372) (lf 3441009) (lf 3441009)))) (node (node (node (lf 4765048839) (lf 13087244312) (lf 8707755006783841157158) (lf 4765048839)) (node (lf 15906201741) (lf 1080959575597105176) (lf 15906201741) (lf 15906201741)) (node (lf 1098999269653364884) (lf 1008906378532192310) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8389615707) (lf 7453286321284087955464) (lf 8389615707) (lf 8389615707))) (node (node (lf 5301985295) (lf 113260637044794) (lf 134152364916786) (lf 5301985295)) (node (lf 1107986675685179542) (lf 95661404307484) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 12987084341976450695200) (lf 963880279742267464) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3457297) (lf 828739301008605196) (lf 3457297) (lf 3457297))) (node (node (lf 3691175955) (lf 954842291477086224) (lf 134154512400466) (lf 3691175955)) (node (lf 7896134315035445444742) (lf 123153624596508) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16711983305) (lf 945830694914506760) (lf 16711983305) (lf 16711983305)) (node (lf 3260741) (lf 7748380189865518874644) (lf 3260741) (lf 3260741))) (node (node (lf 1843361) (lf 8265042144118633463824) (lf 1843361) (lf 1843361)) (node (lf 1071978770998050958) (lf 7822239238048180518958) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 17248952557) (lf 14093639762) (lf 17248952557) (lf 17248952557)) (node (lf 3375485) (lf 1098968476816900132) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 155659) (lf 878294295977984016) (lf 9002893903664964468772) (lf 155659)) (node (lf 100617059377319) (lf 8265105194513416765456) (lf 100617059377319) (lf 100617059377319)) (node (lf 53331750363153) (lf 9150485876150976970798) (lf 53331750363153) (lf 53331750363153)) (node (lf 8121131093) (lf 6124985639985762959368) (lf 8121131093) (lf 8121131093))) (node (node (lf 79791760605869320014209028) (lf 123151745310748) (lf 120957688315946) (lf 79791760605869320014209028)) (node (lf 26941189333009) (lf 109956263641112) (lf 26941189333009) (lf 26941189333009)) (node (lf 121510733373595) (lf 954873077803057210) (lf 121510733373595) (lf 121510733373595)) (node (lf 974959) (lf 909801896888844296) (lf 974959) (lf 974959))) (node (node (lf 82209907356971112272592904) (lf 1117002669690388552) (lf 108864805060676) (lf 82209907356971112272592904)) (node (lf 11585104751532957843482) (lf 1116992771199516700) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1892515) (lf 117656066375756) (lf 1892515) (lf 1892515)) (node (lf 3473695) (lf 7453367388276404027404) (lf 3473695) (lf 3473695))) (node (node (lf 6107389979) (lf 79173158928400) (lf 6107389979) (lf 6107389979)) (node (lf 99740291233316286277107722) (lf 900812289283145768) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15906726091) (lf 1098959680724262932) (lf 15906726091) (lf 15906726091)) (node (lf 3162451) (lf 97866467393556) (lf 3162451) (lf 3162451)))) (node (node (node (lf 7158066364012550996100) (lf 1080953530431176720) (lf 129753378816036) (lf 7158066364012550996100)) (node (lf 31338833174537) (lf 3892543512) (lf 31338833174537) (lf 31338833174537)) (node (lf 120410953375891) (lf 8855401021365870575662) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986798647) (lf 738665111048454152) (lf 7986798647) (lf 7986798647))) (node (node (lf 2885787659) (lf 954870334661230632) (lf 107757508788272) (lf 2885787659)) (node (lf 1089971177395601554) (lf 113258019799064) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 68725718605853) (lf 116556554731578) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658034801) (lf 6124985642184786214924) (lf 8658034801) (lf 8658034801))) (node (node (lf 5570453523) (lf 963886881576763476) (lf 8707854102468317904964) (lf 5570453523)) (node (lf 1613893) (lf 113254932774940) (lf 1613893) (lf 1613893)) (node (lf 2007269) (lf 9150593980134220103758) (lf 2007269) (lf 2007269)) (node (lf 3359023) (lf 990868890010124300) (lf 3359023) (lf 3359023))) (node (node (lf 270359) (lf 7600842263873569800208) (lf 270359) (lf 270359)) (node (lf 59928551710789) (lf 900812292772921384) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175177963) (lf 97860763140144) (lf 16175177963) (lf 16175177963)) (node (lf 3260771) (lf 990873288056635412) (lf 3260771) (lf 3260771)))) (node (node (node (lf 10000375941) (lf 10939367448) (lf 7453313359374526644262) (lf 10000375941)) (node (lf 58827831894059) (lf 954855485616750616) (lf 58827831894059) (lf 58827831894059)) (node (lf 121510330785989) (lf 1080963973643714614) (lf 121510330785989) (lf 121510330785989)) (node (lf 1693419988264583224) (lf 93467615510536) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 15944059559947) (lf 900827140072210486) (lf 828760193340211250) (lf 15944059559947)) (node (lf 93696104730989123407855638) (lf 783718697226534940) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1826911) (lf 1117002666804346952) (lf 1826911) (lf 1826911)) (node (lf 3326211) (lf 9002749775282748817420) (lf 3326211) (lf 3326211))) (node (node (lf 5704458261) (lf 123158389555296) (lf 120959835799626) (lf 5704458261)) (node (lf 47834057990151) (lf 1117009263874179100) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040911015) (lf 1080981566635507798) (lf 16040911015) (lf 16040911015)) (node (lf 3522871) (lf 738671708118220820) (lf 3522871) (lf 3522871))) (node (node (lf 1237135) (lf 900799095143612432) (lf 1237135) (lf 1237135)) (node (lf 100344827939109294114897932) (lf 963862687556223016) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040911023) (lf 909835982755938374) (lf 16040911023) (lf 16040911023)) (node (lf 3539313) (lf 9002758795676143108132) (lf 3539313) (lf 3539313)))) (node (node (node (lf 13355786375) (lf 100066497314844) (lf 9002920926362240368678) (lf 13355786375)) (node (lf 1941645) (lf 900819985864507416) (lf 1941645) (lf 1941645)) (node (lf 12618104422856248573974) (lf 8265069186607118663734) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846250203) (lf 9002812823478508863496) (lf 16846250203) (lf 16846250203))) (node (node (lf 13892722831) (lf 119859854393402) (lf 8117450199120411656248) (lf 13892722831)) (node (lf 3825655833) (lf 954858784151683100) (lf 3825655833) (lf 3825655833)) (node (lf 123709958095008) (lf 9150593976835685220424) (lf 123709958095008) (lf 123709958095008)) (node (lf 3375385) (lf 9395634188) (lf 3375385) (lf 3375385))) (node (node (lf 14429642899) (lf 1080943082922508304) (lf 134156257230956) (lf 14429642899)) (node (lf 1646665) (lf 6715398561528040243240) (lf 1646665) (lf 1646665)) (node (lf 16712081577) (lf 738667311078342668) (lf 16712081577) (lf 16712081577)) (node (lf 3211591) (lf 6567806583544469602324) (lf 3211591) (lf 3211591))) (node (node (lf 352291) (lf 927820693310636048) (lf 352291) (lf 352291)) (node (lf 53331750412365) (lf 9150404811357684154414) (lf 53331750412365) (lf 53331750412365)) (node (lf 7852679219) (lf 15838576735) (lf 7852679219) (lf 7852679219)) (node (lf 3473789) (lf 801730898994544676) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1204357) (lf 107212047859728) (lf 909817290051633188) (lf 1204357)) (node (lf 127005875364007) (lf 8265123208911926280208) (lf 127005875364007) (lf 127005875364007)) (node (lf 101553310987325458780586000) (lf 963865983540887598) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 136905641320661) (lf 6789068426640514777096) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 92918464454789) (lf 136350381572124) (lf 882803388063301680) (lf 92918464454789)) (node (lf 1369155862660497448) (lf 1117002666804314136) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 138003407790235) (lf 1117002666804314170) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105595) (lf 9127460872) (lf 2105595) (lf 2105595))) (node (node (lf 82209907429036952849055752) (lf 116559171977292) (lf 8707773037675025088580) (lf 82209907429036952849055752)) (node (lf 1515681) (lf 116553870163996) (lf 1515681) (lf 1515681)) (node (lf 1990851) (lf 119855089664076) (lf 1990851) (lf 1990851)) (node (lf 3227941) (lf 8117450174931155845132) (lf 3227941) (lf 3227941))) (node (node (lf 119857170497674) (lf 7379454313390888255504) (lf 119857170497674) (lf 119857170497674)) (node (lf 129206509461643) (lf 981877083783774248) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846250187) (lf 945846088077295652) (lf 16846250187) (lf 16846250187)) (node (lf 3490139) (lf 9002839851673342902292) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2483101701) (lf 89619862355984) (lf 765703201487142950) (lf 2483101701)) (node (lf 31339370061833) (lf 116553869918232) (lf 31339370061833) (lf 31339370061833)) (node (lf 8929206034056095482002) (lf 8855419035764380090414) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130775) (lf 9002749773083725561864) (lf 16712130775) (lf 16712130775))) (node (node (lf 80396297311661228071944203) (lf 1116999921246863400) (lf 1098986069003108400) (lf 80396297311661228071944203)) (node (lf 3422855189) (lf 1117009263874179096) (lf 3422855189) (lf 3422855189)) (node (lf 68725987057741) (lf 1080987063388209210) (lf 68725987057741) (lf 68725987057741)) (node (lf 17249018081) (lf 7748299120674179547148) (lf 17249018081) (lf 17249018081))) (node (node (lf 12013707411) (lf 1080980469741125716) (lf 111063962566726) (lf 12013707411)) (node (lf 97926681079912863791333380) (lf 123151745384476) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 1117005965608026190) (lf 15906676933) (lf 15906676933)) (node (lf 3211569) (lf 120955675049996) (lf 3211569) (lf 3211569))) (node (node (lf 221199) (lf 8264925050528321617936) (lf 221199) (lf 221199)) (node (lf 59928551710733) (lf 1008898681950797864) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584211051) (lf 134148203995184) (lf 7584211051) (lf 7584211051)) (node (lf 3506535) (lf 8117513229723985657876) (lf 3506535) (lf 3506535)))) (node (node (node (lf 13221666949) (lf 116559171977240) (lf 9002839861568947552294) (lf 13221666949)) (node (lf 11745452171) (lf 92367298560024) (lf 11745452171) (lf 11745452171)) (node (lf 117112149942421) (lf 7822320307239519846454) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905775554745) (lf 882780298319101960) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 9887797112474236461066) (lf 1008906383028650038) (lf 9002893911361545863218) (lf 9887797112474236461066)) (node (lf 135802102669491) (lf 92364077334556) (lf 135802102669491) (lf 135802102669491)) (node (lf 778319) (lf 927851482723237960) (lf 778319) (lf 778319)) (node (lf 3326217) (lf 7453232280287582666764) (lf 3326217) (lf 3326217))) (node (node (lf 116558232961156) (lf 79166716444688) (lf 14093533264) (lf 116558232961156)) (node (lf 118211393167559) (lf 1080981565829988380) (lf 118211393167559) (lf 118211393167559)) (node (lf 16175128777) (lf 9150666047623862812768) (lf 16175128777) (lf 16175128777)) (node (lf 3473723) (lf 9002749779680795328532) (lf 3473723) (lf 3473723))) (node (node (lf 2214830105) (lf 1008885487811117072) (lf 2214830105) (lf 2214830105)) (node (lf 100949364644900102929465358) (lf 9150593959243499175976) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 70926084186161) (lf 1062958370959122502) (lf 70926084186161) (lf 70926084186161)) (node (lf 3375481) (lf 828752495148138532) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13355901063) (lf 109962102112284) (lf 9002956955159259398182) (lf 13355901063)) (node (lf 61026184060971) (lf 1080963973643681816) (lf 61026184060971) (lf 61026184060971)) (node (lf 1108007568553951430) (lf 8265105215404137693238) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 14020102025499227619436) (lf 101164197019656) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 13892706439) (lf 136350381572154) (lf 111063023042616) (lf 13892706439)) (node (lf 3825541145) (lf 1080959575597105180) (lf 3825541145) (lf 3825541145)) (node (lf 876645) (lf 1117002667073142856) (lf 876645) (lf 876645)) (node (lf 3490073) (lf 6789203536828359393292) (lf 3490073) (lf 3490073))) (node (node (lf 963870385950048390) (lf 783705503086903312) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 44535120437257) (lf 7822203205952626606120) (lf 44535120437257) (lf 44535120437257)) (node (lf 1117024664420122792) (lf 9396019212) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3162443) (lf 828743699055116308) (lf 3162443) (lf 3162443))) (node (node (lf 1400995) (lf 1008885487811264528) (lf 1400995) (lf 1400995)) (node (lf 62127843434569) (lf 954858784151781422) (lf 62127843434569) (lf 62127843434569)) (node (lf 16443662547) (lf 5460866824533992112136) (lf 16443662547) (lf 16443662547)) (node (lf 3383707) (lf 828752496758816804) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204359) (lf 927831143100301328) (lf 11006509092) (lf 1204359)) (node (lf 8486322021408760414342) (lf 9150593946049359642640) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 102158438020455122562727954) (lf 95665833738286) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 136355885498580) (lf 666607517010395144) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 756683911430455428) (lf 783718705078321192) (lf 882806686598234160) (lf 756683911430455428)) (node (lf 3959873587) (lf 123151745384472) (lf 3959873587) (lf 3959873587)) (node (lf 9224371956933029609626) (lf 119852807847994) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056431) (lf 115457848393736) (lf 2056431) (lf 2056431))) (node (node (lf 720655664502898824) (lf 131952334995532) (lf 1062957271447371844) (lf 720655664502898824)) (node (lf 565315) (lf 109956263641116) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 1117024657037197388) (lf 1876069) (lf 1876069)) (node (lf 3211559) (lf 108861046964236) (lf 3211559) (lf 3211559))) (node (node (lf 51129237020685) (lf 8264898028930557345808) (lf 51129237020685) (lf 51129237020685)) (node (lf 1053955576127045770) (lf 92367298707496) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1941613) (lf 882796792805621798) (lf 1941613) (lf 1941613)) (node (lf 3408225) (lf 8117450179329202356244) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630618117) (lf 92369915805720) (lf 91264834207782) (lf 4630618117)) (node (lf 11342766217) (lf 131948911755288) (lf 11342766217) (lf 11342766217)) (node (lf 51132995624981) (lf 1008901982364893230) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577781975) (lf 7453232278088559411208) (lf 16577781975) (lf 16577781975))) (node (node (lf 13624254603) (lf 95668450836526) (lf 120952453726256) (lf 13624254603)) (node (lf 7852204069) (lf 1080983764853276696) (lf 7852204069) (lf 7852204069)) (node (lf 51132995575837) (lf 131949717749818) (lf 51132995575837) (lf 51132995575837)) (node (lf 2105569) (lf 738667307924226060) (lf 2105569) (lf 2105569))) (node (node (lf 12013756563) (lf 1008923977362178134) (lf 1098987168514834502) (lf 12013756563)) (node (lf 1026937276696404162) (lf 963883575726948380) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15369543845) (lf 8855446078252865290324) (lf 15369543845) (lf 15369543845)) (node (lf 3375413) (lf 9003074034455920082956) (lf 3375413) (lf 3375413))) (node (node (lf 778255) (lf 7379517363785671557136) (lf 778255) (lf 778255)) (node (lf 59929625501773) (lf 8265069178910537269288) (lf 59929625501773) (lf 59929625501773)) (node (lf 7449731119) (lf 882806688410271800) (lf 7449731119) (lf 7449731119)) (node (lf 3342701) (lf 134150351650836) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1543577607) (lf 117660831105048) (lf 107763280150566) (lf 1543577607)) (node (lf 11476967565) (lf 95662612267032) (lf 11476967565) (lf 11476967565)) (node (lf 134705007206549) (lf 9150485880549023481910) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712114361) (lf 1098953083654111240) (lf 16712114361) (lf 16712114361))) (node (node (lf 9731940485) (lf 107214598537270) (lf 1098976173398556722) (lf 9731940485)) (node (lf 135801968418983) (lf 1080956277062172700) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827023) (lf 9150539933640156676168) (lf 1827023) (lf 1827023)) (node (lf 3293453) (lf 9002758782482003574796) (lf 3293453) (lf 3293453))) (node (node (lf 14228299908) (lf 79168729710608) (lf 1062970465587003472) (lf 14228299908)) (node (lf 118210990497927) (lf 1117012562409111580) (lf 118210990497927) (lf 118210990497927)) (node (lf 15503794345) (lf 666607518017028104) (lf 15503794345) (lf 15503794345)) (node (lf 3547567) (lf 6789149498030877360148) (lf 3547567) (lf 3547567))) (node (node (lf 6509830169) (lf 900799095412162576) (lf 6509830169) (lf 6509830169)) (node (lf 131405532717199) (lf 1116985074887098408) (lf 131405532717199) (lf 131405532717199)) (node (lf 111225898279995991998988336) (lf 990902975072010314) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3506553) (lf 945846087204601892) (lf 3506553) (lf 3506553)))) (node (node (node (lf 22541129293831) (lf 113260637044764) (lf 11408900138) (lf 22541129293831)) (node (lf 96218744414351) (lf 5100748824) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076798001593970114710) (lf 8855446061760190873654) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020102025498824900700) (lf 7453367386077380771848) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 9346855575561) (lf 109962102145096) (lf 990893079265935416) (lf 9346855575561)) (node (lf 12416639145) (lf 900819985864507420) (lf 12416639145) (lf 12416639145)) (node (lf 1892581) (lf 1117005965339246668) (lf 1892581) (lf 1892581)) (node (lf 3391773) (lf 7231952416195958210572) (lf 3391773) (lf 3391773))) (node (node (lf 10330428900450345598996) (lf 79169937702928) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 13490512009) (lf 819747495050919976) (lf 13490512009) (lf 13490512009)) (node (lf 1117024664285675688) (lf 81370236190740) (lf 1117024664285675688) (lf 1117024664285675688)) (node (lf 3490125) (lf 990873288056373268) (lf 3490125) (lf 3490125))) (node (node (lf 11342749829) (lf 7822347307946563190800) (lf 11342749829) (lf 11342749829)) (node (lf 62127843434513) (lf 1080959575597203502) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846315731) (lf 6789032397843495747592) (lf 16846315731) (lf 16846315731)) (node (lf 10939293724) (lf 8707691955289546227748) (lf 10939293724) (lf 10939293724)))))) (node (node (node (node (node (lf 90117) (lf 89619861569552) (lf 107763145932836) (lf 90117)) (node (lf 88858040197222780681601030) (lf 8855391997673941401616) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 53331750395921) (lf 8043681231726390607918) (lf 53331750395921) (lf 53331750395921)) (node (lf 8389566579) (lf 8707493781512778776584) (lf 8389566579) (lf 8389566579))) (node (node (lf 79791760605864921497911300) (lf 119859854393372) (lf 909820588586516522) (lf 79791760605864921497911300)) (node (lf 130853629149326) (lf 131948912001048) (lf 130853629149326) (lf 130853629149326)) (node (lf 138003542139091) (lf 1116992771468492854) (lf 138003542139091) (lf 138003542139091)) (node (lf 1007735) (lf 9002893888271801679880) (lf 1007735) (lf 1007735))) (node (node (lf 44531361882121) (lf 1008916278633300040) (lf 9003002001051137835064) (lf 44531361882121)) (node (lf 67623924883483) (lf 981884780365135900) (lf 67623924883483) (lf 67623924883483)) (node (lf 1925351) (lf 116556554731596) (lf 1925351) (lf 1925351)) (node (lf 3359007) (lf 8117396131735627300876) (lf 3359007) (lf 3359007))) (node (node (lf 1946378259) (lf 1008885487810871312) (lf 1946378259) (lf 1946378259)) (node (lf 99740291233317385855918146) (lf 8855256902879259574312) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7181262891) (lf 945837291984273428) (lf 7181262891) (lf 7181262891)) (node (lf 3490127) (lf 7305712375291212873748) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1597579) (lf 981891930814890000) (lf 8117513238520078680100) (lf 1597579)) (node (lf 22542605918217) (lf 92361661317144) (lf 22542605918217) (lf 22542605918217)) (node (lf 133605361361107) (lf 9150539919346505515054) (lf 133605361361107) (lf 133605361361107)) (node (lf 8121147479) (lf 738665108900970504) (lf 8121147479) (lf 8121147479))) (node (node (lf 900812294115631236) (lf 900827139132686376) (lf 1062950674377408560) (lf 900812294115631236)) (node (lf 133053122240674) (lf 1008919572671741976) (lf 133053122240674) (lf 133053122240674)) (node (lf 53332555816989) (lf 1008919572671742010) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658067577) (lf 8707854069482969071624) (lf 8658067577) (lf 8658067577))) (node (node (lf 1812111379) (lf 1008919579315667022) (lf 120959433146436) (lf 1812111379)) (node (lf 1630403) (lf 1080973869248479260) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 8265105228598277226574) (lf 7852564517) (lf 7852564517)) (node (lf 3195179) (lf 8707773006888699510796) (lf 3195179) (lf 3195179))) (node (node (lf 10478164980977407000588) (lf 783705503892357136) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 59928820162635) (lf 8265042157312772997160) (lf 59928820162635) (lf 59928820162635)) (node (lf 13429788193594314408012) (lf 11409285162) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3539297) (lf 8707773011286746021908) (lf 3539297) (lf 3539297)))) (node (node (node (lf 10000343173) (lf 13086703640) (lf 7453286337776762372134) (lf 10000343173)) (node (lf 828755251310133384) (lf 92362869375000) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 51132995510293) (lf 100060658876470) (lf 51132995510293) (lf 51132995510293)) (node (lf 1693423836756623476) (lf 6567806576947399835656) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 13624500363) (lf 95668451377198) (lf 15838576688) (lf 13624500363)) (node (lf 1499191) (lf 1117024657037197336) (lf 1499191) (lf 1499191)) (node (lf 123160135155924) (lf 981894675969966152) (lf 123160135155924) (lf 123160135155924)) (node (lf 3285391) (lf 738667310071709708) (lf 3285391) (lf 3285391))) (node (node (lf 1946361877) (lf 1080987066810892384) (lf 13556645962) (lf 1946361877)) (node (lf 1630279) (lf 963886874261880860) (lf 1630279) (lf 1630279)) (node (lf 1892551) (lf 8855446079352376918102) (lf 1892551) (lf 1892551)) (node (lf 3408183) (lf 6789140490831622602772) (lf 3408183) (lf 3408183))) (node (node (lf 1826977) (lf 8855256889685120040976) (lf 1826977) (lf 1826977)) (node (lf 59928551661581) (lf 954855488301465640) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943823) (lf 13154115652) (lf 16040943823) (lf 16040943823)) (node (lf 3457393) (lf 747687703466000420) (lf 3457393) (lf 3457393)))) (node (node (node (lf 9597689991) (lf 92369915805724) (lf 909818389563260966) (lf 9597689991)) (node (lf 1351821) (lf 1116988373152940056) (lf 1351821) (lf 1351821)) (node (lf 1098995421161226388) (lf 1080963973643862070) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8389615675) (lf 801715505831755784) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731956875) (lf 113262784528442) (lf 7453367412465659838520) (lf 9731956875)) (node (lf 1107986125593821334) (lf 900815587817930780) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 106390194929471084095471648) (lf 8265123239698251857992) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3490065) (lf 882782497342357516) (lf 3490065) (lf 3490065))) (node (node (lf 3691175943) (lf 963849490866044944) (lf 9003002015344788996178) (lf 3691175943)) (node (lf 8486430125394151096454) (lf 1117024657037197340) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16711983273) (lf 9127583752) (lf 16711983273) (lf 16711983273)) (node (lf 3293509) (lf 91269397528596) (lf 3293509) (lf 3293509))) (node (node (lf 1335331) (lf 8855337954478412857360) (lf 1335331) (lf 1335331)) (node (lf 1071978770998018190) (lf 7896026214343152943150) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 140753663541484) (lf 1062964968028889170) (lf 140753663541484) (lf 140753663541484)) (node (lf 3391869) (lf 6789203550022498926628) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 77978150488493595035746308) (lf 819744752043212816) (lf 891802891542118436) (lf 77978150488493595035746308)) (node (lf 127005338443943) (lf 8855401004873196158992) (lf 127005338443943) (lf 127005338443943)) (node (lf 62127843385361) (lf 900815591307804718) (lf 62127843385361) (lf 62127843385361)) (node (lf 68727329300565) (lf 6272559592575707807752) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 92918464454791) (lf 123158389325852) (lf 129753781469226) (lf 92918464454791)) (node (lf 62125695688745) (lf 927851479636181016) (lf 62125695688745) (lf 62125695688745)) (node (lf 138003542139035) (lf 981894675969933370) (lf 138003542139035) (lf 138003542139035)) (node (lf 974943) (lf 111059801817096) (lf 974943) (lf 974943))) (node (node (lf 82209907429028706310520840) (lf 109964250021960) (lf 909834882237677636) (lf 82209907429028706310520840)) (node (lf 516155) (lf 100063880069148) (lf 516155) (lf 516155)) (node (lf 1990891) (lf 1008926169741606988) (lf 1990891) (lf 1990891)) (node (lf 3490079) (lf 882782498147827724) (lf 3490079) (lf 3490079))) (node (node (lf 85232590957988797898440714) (lf 6420223621556246741008) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 99740291233317385788735498) (lf 92364077482024) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726059) (lf 90166329212964) (lf 15906726059) (lf 15906726059)) (node (lf 3227987) (lf 9002812830075578630164) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1089541) (lf 1080971122617221136) (lf 134151425392676) (lf 1089541)) (node (lf 31339370061861) (lf 109955994845208) (lf 31339370061861) (lf 31339370061861)) (node (lf 133605092909203) (lf 9150548926545760272430) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986667575) (lf 90169080578056) (lf 7986667575) (lf 7986667575))) (node (node (lf 5033271307) (lf 963877533915988008) (lf 13153894448) (lf 5033271307)) (node (lf 3825623077) (lf 963886874261880856) (lf 3825623077) (lf 3825623077)) (node (lf 53332555767885) (lf 1008923970718318650) (lf 53332555767885) (lf 53332555767885)) (node (lf 8658034785) (lf 666609713886167052) (lf 8658034785) (lf 8658034785))) (node (node (lf 82814444134824463330082835) (lf 981901280086278228) (lf 9003002007648207601732) (lf 82814444134824463330082835)) (node (lf 46734412161093) (lf 116553870311452) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876165) (lf 1008919574550937678) (lf 1876165) (lf 1876165)) (node (lf 3440943) (lf 1062926485121794060) (lf 3440943) (lf 3440943))) (node (node (lf 270351) (lf 7822203192758487072784) (lf 270351) (lf 270351)) (node (lf 42336231399437) (lf 927833887450169384) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177957) (lf 107758515421232) (lf 16175177957) (lf 16175177957)) (node (lf 3309923) (lf 1062930883168305172) (lf 3309923) (lf 3309923)))) (node (node (node (lf 11074117765) (lf 13086851096) (lf 828753596270444582) (lf 11074117765)) (node (lf 10994736881380318601250) (lf 1008898681950502936) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 134705007206611) (lf 1116992771199549494) (lf 134705007206611) (lf 134705007206611)) (node (lf 1693423836756623416) (lf 8707628889501600137224) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 15944059559941) (lf 927848737836482614) (lf 101167015591986) (lf 15944059559941)) (node (lf 93696104730989123407757334) (lf 819747494782369820) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 794719) (lf 109959484899400) (lf 794719) (lf 794719)) (node (lf 3178761) (lf 6272640659568023879692) (lf 3178761) (lf 3178761))) (node (node (lf 1946329093) (lf 131952335093872) (lf 129755928952906) (lf 1946329093)) (node (lf 98530627489893313900199942) (lf 116556554731548) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577781927) (lf 8855446081551400173658) (lf 16577781927) (lf 16577781927)) (node (lf 3359035) (lf 7748371182666264117268) (lf 3359035) (lf 3359035))) (node (node (lf 1826959) (lf 79169937948688) (lf 1826959) (lf 1826959)) (node (lf 1695823) (lf 8265123222106065813544) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 945864779774967878) (lf 16040714415) (lf 16040714415)) (node (lf 3277173) (lf 765702101975515172) (lf 3277173) (lf 3277173)))) (node (node (node (lf 11208351879) (lf 107214597963804) (lf 11140726822) (lf 11208351879)) (node (lf 129753781928076) (lf 100060658843672) (lf 129753781928076) (lf 129753781928076)) (node (lf 135804116164807) (lf 7896161326730020814902) (lf 135804116164807) (lf 135804116164807)) (node (lf 138004951548122) (lf 7231952413996934955016) (lf 138004951548122) (lf 138004951548122))) (node (node (lf 11745222795) (lf 123156241842234) (lf 8707746009480191049784) (lf 11745222795)) (node (lf 8120639543) (lf 963865983540641820) (lf 8120639543) (lf 8120639543)) (node (lf 1153045214564941984) (lf 1008916276016054344) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3408153) (lf 990868890009862156) (lf 3408153) (lf 3408153))) (node (node (lf 12282159239) (lf 1116971880478343184) (lf 12282159239) (lf 12282159239)) (node (lf 44535120453701) (lf 783718698031890472) (lf 44535120453701) (lf 44535120453701)) (node (lf 16174882985) (lf 828739303625916428) (lf 16174882985) (lf 16174882985)) (node (lf 3227975) (lf 93468420816916) (lf 3227975) (lf 3227975))) (node (node (lf 417827) (lf 954842291477512208) (lf 417827) (lf 417827)) (node (lf 62127843434573) (lf 819750798014988334) (lf 62127843434573) (lf 62127843434573)) (node (lf 7718199347) (lf 15839518828) (lf 7718199347) (lf 7718199347)) (node (lf 3506557) (lf 97867541135396) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1335429) (lf 900827137522073616) (lf 111061680865316) (lf 1335429)) (node (lf 6715398561535624495238) (lf 8855419019271705673744) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 101553901283135817486237712) (lf 1008901980485681198) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 136905641205973) (lf 7231790284410349322248) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 110510650499205) (lf 136352529055772) (lf 97861903990832) (lf 110510650499205)) (node (lf 11216124826914795094032) (lf 109959484866584) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9224371956933029675210) (lf 109959484866618) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105591) (lf 990866690986868744) (lf 2105591) (lf 2105591))) (node (node (lf 79724190736521) (lf 116561319460940) (lf 9002920942854914785348) (lf 79724190736521)) (node (lf 2105529) (lf 131948912001052) (lf 2105529) (lf 2105529)) (node (lf 1990819) (lf 1080987063388209228) (lf 1990819) (lf 1990819)) (node (lf 3309861) (lf 8707745985290935238668) (lf 3309861) (lf 3309861))) (node (node (lf 15944730714125) (lf 756683907336044560) (lf 15944730714125) (lf 15944730714125)) (node (lf 129207314768011) (lf 1008898681950650408) (lf 129207314768011) (lf 129207314768011)) (node (lf 16846250155) (lf 11006631972) (lf 16846250155) (lf 16846250155)) (node (lf 3277149) (lf 7453367392674450538516) (lf 3277149) (lf 3277149)))) (node (node (node (lf 4630585349) (lf 107212048400400) (lf 801731996492890150) (lf 4630585349)) (node (lf 10920724719606218129416) (lf 117653515763736) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1744981) (lf 981880384600621102) (lf 1744981) (lf 1744981)) (node (lf 16712130743) (lf 747672308155727880) (lf 16712130743) (lf 16712130743))) (node (node (lf 9597722763) (lf 92369916493864) (lf 13288128560) (lf 9597722763)) (node (lf 7852154917) (lf 116556554731544) (lf 7852154917) (lf 7852154917)) (node (lf 53332555702301) (lf 1117015860944044090) (lf 53332555702301) (lf 53332555702301)) (node (lf 2105593) (lf 81373255860236) (lf 2105593) (lf 2105593))) (node (node (lf 14161191059) (lf 1117009268907638868) (lf 13288210502) (lf 14161191059)) (node (lf 97926681115941660810297348) (lf 131948912148508) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 8265105231896812109908) (lf 15906676901) (lf 15906676901)) (node (lf 3244337) (lf 129751768203276) (lf 3244337) (lf 3244337))) (node (node (lf 778267) (lf 8855220860888101011472) (lf 778267) (lf 778267)) (node (lf 51132727140421) (lf 1080956277062467624) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584211047) (lf 828760194346844210) (lf 7584211047) (lf 7584211047)) (node (lf 3244397) (lf 9002956945263654748180) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13221798021) (lf 116553870237720) (lf 7453367402570055188518) (lf 13221798021)) (node (lf 15772016811) (lf 819750793317302296) (lf 15772016811) (lf 15772016811)) (node (lf 134704470319253) (lf 8043681236124437119030) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712130745) (lf 74772159791112) (lf 16712130745) (lf 16712130745))) (node (node (lf 9887797112474035109892) (lf 1080963977066709046) (lf 108863597101106) (lf 9887797112474035109892)) (node (lf 101717107859607) (lf 954855485616750620) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843423) (lf 8043735289215570313288) (lf 1843423) (lf 1843423)) (node (lf 3440907) (lf 747674509326467084) (lf 3440907) (lf 3440907))) (node (node (lf 14228299922) (lf 756683904919994384) (lf 14764703824) (lf 14228299922)) (node (lf 127007486189767) (lf 1117010363385823260) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175128745) (lf 1080987064193646688) (lf 16175128745) (lf 16175128745)) (node (lf 3506491) (lf 6272640663966070390804) (lf 3506491) (lf 3506491))) (node (node (lf 2214830097) (lf 1080943082922786832) (lf 2214830097) (lf 2214830097)) (node (lf 100949364644900102929432590) (lf 1008898683830009896) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722499121) (lf 945866978798223434) (lf 62129722499121) (lf 62129722499121)) (node (lf 3408249) (lf 882795691481890852) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13356032135) (lf 109964249595932) (lf 120957419880486) (lf 13356032135)) (node (lf 91277957943850287122169870) (lf 1116992771199516696) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 999917328870719638) (lf 8855401025763917086774) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 14020102025499227619420) (lf 8707691939896383438856) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 13892968591) (lf 136352529055802) (lf 8707773031077955321912) (lf 13892968591)) (node (lf 8120639529) (lf 1116988373152940060) (lf 8120639529) (lf 8120639529)) (node (lf 876647) (lf 954876376337989708) (lf 876647) (lf 876647)) (node (lf 3522841) (lf 7231925394598193938444) (lf 3522841) (lf 3522841))) (node (node (lf 31337759285257) (lf 819734300642738192) (lf 31337759285257) (lf 31337759285257)) (node (lf 1477224663142154248) (lf 8264925063722461151272) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1080990369708572840) (lf 14966423564) (lf 1080990369708572840) (lf 1080990369708572840)) (node (lf 3195211) (lf 882786895388868628) (lf 3195211) (lf 3195211))) (node (node (lf 1466531) (lf 1080943082922934288) (lf 1466531) (lf 1466531)) (node (lf 44535523123217) (lf 963865983540740142) (lf 44535523123217) (lf 44535523123217)) (node (lf 16443662515) (lf 6051162634893771505672) (lf 16443662515) (lf 16443662515)) (node (lf 3408255) (lf 7748461263454904713252) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1335431) (lf 927848735286345744) (lf 990882084149657636) (lf 1335431)) (node (lf 8486322024707295297670) (lf 1008885489690476560) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102158438020456222074355730) (lf 7822347324439237607470) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1117027414004498644) (lf 7748299118475156291592) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 900799099506311300) (lf 819747502097350696) (lf 891813885987192880) (lf 900799099506311300)) (node (lf 3959840787) (lf 131948912148504) (lf 3959840787) (lf 3959840787)) (node (lf 9224371956382669815962) (lf 123151745384506) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056415) (lf 9002956938666584981512) (lf 2056415) (lf 2056415))) (node (node (lf 87970662170764) (lf 131954482479180) (lf 1098986069003206724) (lf 87970662170764)) (node (lf 581699) (lf 927851479636181020) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 131949717749836) (lf 7852630117) (lf 7852630117)) (node (lf 3227943) (lf 9002902897670079692812) (lf 3227943) (lf 3227943))) (node (node (lf 10477894764999764770828) (lf 8855193839290336739344) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1053962173196812426) (lf 900812289551695912) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 68727060930667) (lf 11140849702) (lf 68727060930667) (lf 68727060930667)) (node (lf 3440993) (lf 8707745989688981749780) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2483200005) (lf 95668450738200) (lf 11140464678) (lf 2483200005)) (node (lf 101716168319113) (lf 136347495137304) (lf 101716168319113) (lf 101716168319113)) (node (lf 64327135158341) (lf 9150666020136072118318) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577781943) (lf 91268592222216) (lf 16577781943) (lf 16577781943))) (node (node (lf 11476787339) (lf 900827139535339566) (lf 129749620490288) (lf 11476787339)) (node (lf 7852204053) (lf 119855089664024) (lf 7852204053) (lf 7852204053)) (node (lf 68725718556701) (lf 136347764326458) (lf 68725718556701) (lf 68725718556701)) (node (lf 3162371) (lf 6567779557548658819084) (lf 3162371) (lf 3162371))) (node (node (lf 14161240211) (lf 1117010368419266646) (lf 115462009143366) (lf 14161240211)) (node (lf 954873085387358340) (lf 1008919572671741980) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 6912794663) (lf 1008922873085821012) (lf 6912794663) (lf 6912794663)) (node (lf 3391797) (lf 6125057704176870785044) (lf 3391797) (lf 3391797))) (node (node (lf 86441664369572614215221262) (lf 819734302119346192) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 51132727140365) (lf 8855364989270316662824) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175194347) (lf 909828286174543928) (lf 16175194347) (lf 16175194347)) (node (lf 3285391) (lf 9003001981259928535060) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617319431) (lf 123156241842200) (lf 8707745999584586399782) (lf 2617319431)) (node (lf 15906201765) (lf 927837185984806936) (lf 15906201765) (lf 15906201765)) (node (lf 134704470204565) (lf 900819989354315830) (lf 134704470204565) (lf 134704470204565)) (node (lf 17249018041) (lf 6789203534629336137736) (lf 17249018041) (lf 17249018041))) (node (node (lf 79174300680324) (lf 109962102112314) (lf 9002956961756329164850) (lf 79174300680324)) (node (lf 828762948696850582) (lf 1116985074618007580) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1843297) (lf 954873080487510088) (lf 1843297) (lf 1843297)) (node (lf 3326221) (lf 765688907835981836) (lf 3326221) (lf 3326221))) (node (node (lf 1237015) (lf 900799095143333904) (lf 1098999263142838352) (lf 1237015)) (node (lf 127008023109831) (lf 119855089664028) (lf 127008023109831) (lf 127008023109831)) (node (lf 16712081637) (lf 738665112055087112) (lf 16712081637) (lf 16712081637)) (node (lf 3178821) (lf 7231871355800711905300) (lf 3178821) (lf 3178821))) (node (node (lf 6509830161) (lf 7600959357463881646096) (lf 6509830161) (lf 6509830161)) (node (lf 131405532684431) (lf 819750793585803310) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577380161132323012656) (lf 1062960569982378058) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3539321) (lf 11006246948) (lf 3539321) (lf 3539321)))) (node (node (node (lf 22541666230281) (lf 113262784528412) (lf 101166478721066) (lf 22541666230281)) (node (lf 131403384971431) (lf 113254932627480) (lf 131403384971431) (lf 131403384971431)) (node (lf 1794139) (lf 9150593966940080570422) (lf 1794139) (lf 1794139)) (node (lf 1056891) (lf 882780299124572168) (lf 1056891) (lf 1056891))) (node (node (lf 26939175854093) (lf 109964249628744) (lf 1098979471933440056) (lf 26939175854093)) (node (lf 16711622839) (lf 100060658843676) (lf 16711622839) (lf 16711622839)) (node (lf 1925349) (lf 113258019799116) (lf 1925349) (lf 1925349)) (node (lf 3440925) (lf 7305739392490930634764) (lf 3440925) (lf 3440925))) (node (node (lf 10330428896601853558792) (lf 927820693310242832) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 13490495625) (lf 7379517376979811090472) (lf 13490495625) (lf 13490495625)) (node (lf 1925227) (lf 828743701672427540) (lf 1925227) (lf 1925227)) (node (lf 3359055) (lf 1062930883168043028) (lf 3359055) (lf 3359055))) (node (node (lf 15369314469) (lf 8265069165716397735952) (lf 15369314469) (lf 15369314469)) (node (lf 53331750395977) (lf 1116988373153038382) (lf 53331750395977) (lf 53331750395977)) (node (lf 16846315699) (lf 7231754255613330292744) (lf 16846315699) (lf 16846315699)) (node (lf 10939293754) (lf 9002839860469435924516) (lf 10939293754) (lf 10939293754)))))) (node (node (node (node (node (lf 155653) (lf 107212047613968) (lf 8117450188125295378468) (lf 155653)) (node (lf 88859811084653856798556166) (lf 9150539902853831098384) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 62127843418129) (lf 8265042160611307880494) (lf 62127843418129) (lf 62127843418129)) (node (lf 68727597867093) (lf 9002641686692668473352) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 79791760605869319544422404) (lf 123151745048604) (lf 11409162282) (lf 79791760605869319544422404)) (node (lf 130853629116558) (lf 136347495383064) (lf 130853629116558) (lf 130853629116558)) (node (lf 121510733439131) (lf 109956263641146) (lf 121510733439131) (lf 121510733439131)) (node (lf 1007727) (lf 108860778528776) (lf 1007727) (lf 1007727))) (node (node (lf 44533509398541) (lf 1008916280780783688) (lf 9003074058645175894072) (lf 44533509398541)) (node (lf 11585104751532957909034) (lf 1008906378532012060) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1990887) (lf 1008923970718318668) (lf 1990887) (lf 1990887)) (node (lf 3408159) (lf 8707691942095406694412) (lf 3408159) (lf 3408159))) (node (node (lf 3959660571) (lf 1080943082922541072) (lf 3959660571) (lf 3959660571)) (node (lf 99739700883462732043010058) (lf 9150404808059149271080) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040960235) (lf 9932890132) (lf 16040960235) (lf 16040960235)) (node (lf 3211601) (lf 801722102901522452) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1335443) (lf 1008895936393117712) (lf 9002956954059747770404) (lf 1335443)) (node (lf 31339370061863) (lf 95660598853656) (lf 31339370061863) (lf 31339370061863)) (node (lf 120410819158163) (lf 954858786836348974) (lf 120410819158163) (lf 120410819158163)) (node (lf 8121147447) (lf 6567779555349635563528) (lf 8121147447) (lf 8121147447))) (node (node (lf 1138699) (lf 92369916100648) (lf 1098979471933243440) (lf 1138699)) (node (lf 1089971177395601554) (lf 1080977167783411736) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 68725718605901) (lf 1008922871206674490) (lf 68725718605901) (lf 68725718605901)) (node (lf 8658067569) (lf 9003074032256896827400) (lf 8658067569) (lf 8658067569))) (node (node (lf 3422724115) (lf 1117005970372755534) (lf 129755526299716) (lf 3422724115)) (node (lf 1663171) (lf 1117002666804314140) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 8265123242996786741326) (lf 6778560549) (lf 6778560549)) (node (lf 3309867) (lf 9002920912068589207564) (lf 3309867) (lf 3309867))) (node (node (lf 10478164982626875768844) (lf 7379481334988652527632) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 44535388921869) (lf 8855337967672552390696) (lf 44535388921869) (lf 44535388921869)) (node (lf 13429788191944845590604) (lf 990885382885965866) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3162467) (lf 9002920916466635718676) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11074084997) (lf 109962102112280) (lf 9002812839971183280166) (lf 11074084997)) (node (lf 1400875) (lf 900812289282998296) (lf 1400875) (lf 1400875)) (node (lf 64327672045589) (lf 954863182198292534) (lf 64327672045589) (lf 64327672045589)) (node (lf 13872528070710259515448) (lf 6789167505832317108232) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 7453250302387237781643) (lf 107214597996598) (lf 16375513136) (lf 7453250302387237781643)) (node (lf 93694038668630720082395158) (lf 131949717749784) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15034196186) (lf 1008916274136842312) (lf 15034196186) (lf 15034196186)) (node (lf 3293443) (lf 90169349013516) (lf 3293443) (lf 3293443))) (node (node (lf 46731190542357) (lf 1117015863829921888) (lf 990902974870585418) (lf 46731190542357)) (node (lf 47834058006599) (lf 1008922871206674460) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892519) (lf 9150593984532266614870) (lf 1892519) (lf 1892519)) (node (lf 3424567) (lf 7231862348601457147924) (lf 3424567) (lf 3424567))) (node (node (lf 1269911) (lf 9150404794865009737744) (lf 1269911) (lf 1269911)) (node (lf 59929625468941) (lf 8265105207707556298792) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040943791) (lf 990899676537126980) (lf 16040943791) (lf 16040943791)) (node (lf 3482023) (lf 91270471270436) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10134560903) (lf 107213658325020) (lf 111061815083046) (lf 10134560903)) (node (lf 1941669) (lf 95665833492504) (lf 1941669) (lf 1941669)) (node (lf 9003002017000365523092) (lf 1116992771199696950) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8255135803) (lf 97865662087176) (lf 8255135803) (lf 8255135803))) (node (node (lf 9731956871) (lf 116561319460922) (lf 882806687403638840) (lf 9731956871)) (node (lf 1515577) (lf 95662612267036) (lf 1515577) (lf 1515577)) (node (lf 12987084341976450596896) (lf 8855419050058031251528) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3522833) (lf 909804095509233676) (lf 3522833) (lf 3522833))) (node (node (lf 5838921751) (lf 981863889643962384) (lf 129757136912476) (lf 5838921751)) (node (lf 8486466154191170060422) (lf 131949717749788) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15369576617) (lf 990866691188293640) (lf 15369576617) (lf 15369576617)) (node (lf 3342661) (lf 9002758786880050085908) (lf 3342661) (lf 3342661))) (node (node (lf 303139) (lf 9150485859658302554128) (lf 303139) (lf 303139)) (node (lf 8781650092016033906830) (lf 8043600166933097791534) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990771) (lf 14764728412) (lf 1990771) (lf 1990771)) (node (lf 3416479) (lf 7231925407792333471780) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1106053) (lf 878301992559493136) (lf 108862657576996) (lf 1106053)) (node (lf 100616656707719) (lf 9150548910053085855760) (lf 100616656707719) (lf 100616656707719)) (node (lf 62128917192721) (lf 927837185985052718) (lf 62128917192721) (lf 62128917192721)) (node (lf 8389566549) (lf 666607514862911496) (lf 8389566549) (lf 8389566549))) (node (node (lf 110510650499207) (lf 131952334995484) (lf 8707854088174666743850) (lf 110510650499207)) (node (lf 62125695688721) (lf 1008916274136809496) (lf 62125695688721) (lf 62125695688721)) (node (lf 138003407855819) (lf 1008916274136809530) (lf 138003407855819) (lf 138003407855819)) (node (lf 909407) (lf 8707773004689676255240) (lf 909407) (lf 909407))) (node (node (lf 82209907429036952849072140) (lf 113260637044812) (lf 111063828348996) (lf 82209907429036952849072140)) (node (lf 516151) (lf 109955995090972) (lf 516151) (lf 516151)) (node (lf 1925315) (lf 1080983764853276748) (lf 1925315) (lf 1925315)) (node (lf 3178789) (lf 7748515293456293724172) (lf 3178789) (lf 3178789))) (node (node (lf 14698111123) (lf 6715371526736136437776) (lf 14698111123) (lf 14698111123)) (node (lf 129207314800843) (lf 954855485616898088) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943819) (lf 828752495617966116) (lf 16040943819) (lf 16040943819)) (node (lf 3277139) (lf 828743700665794580) (lf 3277139) (lf 3277139)))) (node (node (node (lf 872488965) (lf 1116982327450206224) (lf 8707854084876131860516) (lf 872488965)) (node (lf 26940786647049) (lf 5100503064) (lf 26940786647049) (lf 26940786647049)) (node (lf 8929188018558074372242) (lf 963865986091106350) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130803) (lf 8117306057544056471560) (lf 16712130803) (lf 16712130803))) (node (node (lf 5033385995) (lf 1008898686447255592) (lf 990899676335603760) (lf 5033385995)) (node (lf 3825623061) (lf 1008922871206674456) (lf 3825623061) (lf 3825623061)) (node (lf 68725987057749) (lf 1008926169741606970) (lf 68725987057749) (lf 68725987057749)) (node (lf 8657969249) (lf 7231790286609372577804) (lf 8657969249) (lf 8657969249))) (node (node (lf 10134659219) (lf 1008922875703066708) (lf 9003074065242245660740) (lf 10134659219)) (node (lf 97926681115943860034904130) (lf 117653516156956) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876133) (lf 9150666037728258162766) (lf 1876133) (lf 1876133)) (node (lf 3457327) (lf 1098955282677628940) (lf 3457327) (lf 3457327))) (node (node (lf 778273) (lf 7895990169053459496976) (lf 778273) (lf 778273)) (node (lf 59929625469003) (lf 954855485617045544) (lf 59929625469003) (lf 59929625469003)) (node (lf 131957302051044) (lf 120952655151152) (lf 131957302051044) (lf 131957302051044)) (node (lf 3342691) (lf 1098959680724140052) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13221601413) (lf 113262784528408) (lf 101166210285606) (lf 13221601413)) (node (lf 10994736874783047434250) (lf 1080956277062172696) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 121510330785941) (lf 900819986133090358) (lf 121510330785941) (lf 121510330785941)) (node (lf 1693423836756607032) (lf 801715503818473480) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 42333143965709) (lf 954870335600754742) (lf 8117396152626348228658) (lf 42333143965709)) (node (lf 101717107957927) (lf 92362869375004) (lf 101717107957927) (lf 101717107957927)) (node (lf 778331) (lf 8265069196502723313736) (lf 778331) (lf 778331)) (node (lf 3211529) (lf 6789149493632830849036) (lf 3211529) (lf 3211529))) (node (node (lf 5704491029) (lf 136350381604984) (lf 8707854105766852788298) (lf 5704491029)) (node (lf 98531217785703672605851654) (lf 981902372551442460) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15503777959) (lf 9150593986731289870426) (lf 15503777959) (lf 15503777959)) (node (lf 3391803) (lf 90169885884436) (lf 3391803) (lf 3391803))) (node (node (lf 999887088542466190) (lf 954842291477364752) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 44535523139655) (lf 8855419032465845207080) (lf 44535523139655) (lf 44535523139655)) (node (lf 8855513644349823500462) (lf 13288333382) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3309941) (lf 93469494558756) (lf 3309941) (lf 3309941)))) (node (node (node (lf 13355835527) (lf 10939219996) (lf 990883183661285414) (lf 13355835527)) (node (lf 1433647) (lf 954863182198259736) (lf 1433647) (lf 1433647)) (node (lf 118211661586583) (lf 8265096208204882935862) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329366109) (lf 7453313342881852227592) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 13892706443) (lf 123158389325882) (lf 891813886658396216) (lf 13892706443)) (node (lf 31339772715033) (lf 981880382318559260) (lf 31339772715033) (lf 31339772715033)) (node (lf 140752589668512) (lf 9150666034429723279432) (lf 140752589668512) (lf 140752589668512)) (node (lf 3424537) (lf 1062926485121531916) (lf 3424537) (lf 3424537))) (node (node (lf 14429642887) (lf 79173158895632) (lf 14429642887) (lf 14429642887)) (node (lf 40136939708425) (lf 7379481348182792060968) (lf 40136939708425) (lf 40136939708425)) (node (lf 16711753897) (lf 882782499154460684) (lf 16711753897) (lf 16711753897)) (node (lf 3260743) (lf 9002776801278559600660) (lf 3260743) (lf 3260743))) (node (node (lf 1351843) (lf 963849490866470928) (lf 1351843) (lf 1351843)) (node (lf 44535523155985) (lf 900815587818029102) (lf 44535523155985) (lf 44535523155985)) (node (lf 16577896691) (lf 16375513183) (lf 16577896691) (lf 16577896691)) (node (lf 3539325) (lf 7231952429390097743908) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1597573) (lf 89619861962768) (lf 8117477209723059650596) (lf 1597573)) (node (lf 8486322024707362447522) (lf 981863891926204432) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 102158438020456222141603906) (lf 1080959575597350958) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1117027414004498644) (lf 7305577260705321746440) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 110512261111941) (lf 10939760668) (lf 11945787440) (lf 110512261111941)) (node (lf 1369155862660448272) (lf 113254932774936) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 8191345281055680184474) (lf 113254932774970) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105583) (lf 1062924286098538504) (lf 2105583) (lf 2105583))) (node (node (lf 88520417976457) (lf 123156241842252) (lf 13153992772) (lf 88520417976457)) (node (lf 17181376672) (lf 136347495383068) (lf 17181376672) (lf 17181376672)) (node (lf 1597603) (lf 1117015860944044108) (lf 1597603) (lf 1597603)) (node (lf 3326245) (lf 9002893890470824935436) (lf 3326245) (lf 3326245))) (node (node (lf 18143888187405) (lf 7600815242275805528080) (lf 18143888187405) (lf 18143888187405)) (node (lf 1053962173398212802) (lf 1080956277062320168) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15772246187) (lf 1062939679261450276) (lf 15772246187) (lf 15772246187)) (node (lf 3318163) (lf 7748515297854340235284) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409392645) (lf 10938974232) (lf 828753594659766310) (lf 1409392645)) (node (lf 11342766245) (lf 119852807454744) (lf 11342766245) (lf 11342766245)) (node (lf 51132995625029) (lf 8855446057362144362542) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880279) (lf 6567788562548890320904) (lf 16577880279) (lf 16577880279))) (node (node (lf 10403029131) (lf 107213659013160) (lf 13556596784) (lf 10403029131)) (node (lf 7852154901) (lf 1008923970718318616) (lf 7852154901) (lf 7852154901)) (node (lf 68725987057693) (lf 123153624596538) (lf 68725987057693) (lf 68725987057693)) (node (lf 17248952545) (lf 8707529812508821061644) (lf 17248952545) (lf 17248952545))) (node (node (lf 12013723795) (lf 116561319788628) (lf 990900775847329862) (lf 12013723795)) (node (lf 97926681115943859833552900) (lf 136347495530524) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 8855401042256591503444) (lf 16443547845) (lf 16443547845)) (node (lf 3326257) (lf 134149814779916) (lf 3326257) (lf 3326257))) (node (node (lf 188431) (lf 9150368766067990708240) (lf 188431) (lf 188431)) (node (lf 59928820162629) (lf 1116985074618302504) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584211023) (lf 11946156082) (lf 7584211023) (lf 7584211023)) (node (lf 3260781) (lf 120956211920916) (lf 3260781) (lf 3260781)))) (node (node (node (lf 7231862348606289805445) (lf 116561319460888) (lf 882796791798988838) (lf 7231862348606289805445)) (node (lf 1053937981793255562) (lf 95661404307480) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 134705007206597) (lf 8265042165009354391606) (lf 134705007206597) (lf 134705007206597)) (node (lf 17249018101) (lf 9127198728) (lf 17249018101) (lf 17249018101))) (node (node (lf 9887797112474236461060) (lf 1116999922186387510) (lf 9002902918560800620594) (lf 9887797112474236461060)) (node (lf 135802102669479) (lf 963862685005709340) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827035) (lf 8265096218100487585864) (lf 1827035) (lf 1827035)) (node (lf 3178765) (lf 91268860657676) (lf 3178765) (lf 3178765))) (node (node (lf 116558232961156) (lf 783705503086870544) (lf 15838576720) (lf 116558232961156)) (node (lf 113812943986823) (lf 1008926169741606940) (lf 113812943986823) (lf 113812943986823)) (node (lf 16711999689) (lf 1117015861212676192) (lf 16711999689) (lf 16711999689)) (node (lf 3522875) (lf 747678905225494548) (lf 3522875) (lf 3522875))) (node (node (lf 6509830173) (lf 1116971880478621712) (lf 6509830173) (lf 6509830173)) (node (lf 131405532717255) (lf 9150666016837537234984) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577380161132323242064) (lf 13556768842) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3424633) (lf 909817289648767012) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1122313) (lf 10939367452) (lf 129753513033766) (lf 1122313)) (node (lf 91277957943850287122137102) (lf 100063880069144) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1108007568553951382) (lf 8265123229802647207990) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 14020102025499227553884) (lf 9002839845076273135624) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 7600842263877932630150) (lf 10939760698) (lf 945857082321141816) (lf 7600842263877932630150)) (node (lf 8120639513) (lf 95665833492508) (lf 8120639513) (lf 8120639513)) (node (lf 942187) (lf 1008919572671742028) (lf 942187) (lf 942187)) (node (lf 3244315) (lf 801717704855011340) (lf 3244315) (lf 3244315))) (node (node (lf 84626873552489231146975240) (lf 79168729743376) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 13490512069) (lf 9150368779262130241576) (lf 13490512069) (lf 13490512069)) (node (lf 1117019166727536808) (lf 1062926485121916940) (lf 1117019166727536808) (lf 1117019166727536808)) (node (lf 3244363) (lf 909808493555744788) (lf 3244363) (lf 3244363))) (node (node (lf 1351717) (lf 1116971880478769168) (lf 1351717) (lf 1351717)) (node (lf 62128917192783) (lf 981880382318657582) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880275) (lf 630578717843881992) (lf 16577880275) (lf 16577880275)) (node (lf 3441023) (lf 101166076067876) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1597575) (lf 954870333050617872) (lf 1062939679261327396) (lf 1597575)) (node (lf 1384489) (lf 9150666003643397701648) (lf 1384489) (lf 1384489)) (node (lf 120410953392339) (lf 8265069182209072152622) (lf 120410953392339) (lf 120410953392339)) (node (lf 134706416615636) (lf 81372987424776) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 7379454313395251101828) (lf 92369915953192) (lf 909828284765110320) (lf 7379454313395251101828)) (node (lf 92487031319406406267060242) (lf 136347495530520) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1810525) (lf 131948912148538) (lf 1810525) (lf 1810525)) (node (lf 2023663) (lf 120955406614536) (lf 2023663) (lf 2023663))) (node (node (lf 87970662170760) (lf 10939760716) (lf 115461874925636) (lf 87970662170760)) (node (lf 614467) (lf 954873077803057180) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 136347764326476) (lf 7315693637) (lf 7315693637)) (node (lf 3309863) (lf 909804095912099852) (lf 3309863) (lf 3309863))) (node (node (lf 85837127537679366701088780) (lf 9150341744470226436112) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8634058124478159274122) (lf 7600959370658021179432) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930637) (lf 990883183862710310) (lf 68727060930637) (lf 68727060930637)) (node (lf 3473761) (lf 9002893894868871446548) (lf 3473761) (lf 3473761)))) (node (node (node (lf 4630683653) (lf 100066497314840) (lf 990883183661023270) (lf 4630683653)) (node (lf 12416524453) (lf 8321728536) (lf 12416524453) (lf 12416524453)) (node (lf 46734814781461) (lf 1080959576402952238) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577650871) (lf 8117315064743311228936) (lf 16577650871) (lf 16577650871))) (node (node (lf 13624270987) (lf 963865988708352046) (lf 134148203872304) (lf 13624270987)) (node (lf 7852040213) (lf 1080987063388209176) (lf 7852040213) (lf 7852040213)) (node (lf 68725718491165) (lf 927851479636213832) (lf 68725718491165) (lf 68725718491165)) (node (lf 3187075) (lf 6789140486433576091660) (lf 3187075) (lf 3187075))) (node (node (lf 14161436819) (lf 117660831416406) (lf 120959567364166) (lf 14161436819)) (node (lf 1026930679425286276) (lf 1080977167783411740) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13208400242012120989734) (lf 9150666041026793046100) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3424565) (lf 6272631656766815633428) (lf 3424565) (lf 3424565))) (node (node (lf 1319067) (lf 7822239221555506102288) (lf 1319067) (lf 1319067)) (node (lf 59928820162573) (lf 7896161319033439420456) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175194343) (lf 12348809272) (lf 16175194343) (lf 16175194343)) (node (lf 3375473) (lf 747687701318516772) (lf 3375473) (lf 3375473)))) (node (node (node (lf 4764803079) (lf 136350381572120) (lf 9002893904764476096550) (lf 4764803079)) (node (lf 1400973) (lf 954858784151683096) (lf 1400973) (lf 1400973)) (node (lf 1098999269653364932) (lf 954863182198439990) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1153058410315284664) (lf 7231925392399170682888) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3154255887) (lf 109964249595962) (lf 120958225186866) (lf 3154255887)) (node (lf 1107986675685277862) (lf 92367298560028) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 12987084341976450695248) (lf 8265105225299742343240) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3375377) (lf 93467883945996) (lf 3375377) (lf 3375377))) (node (node (lf 3691192343) (lf 79169937670160) (lf 1099008059235991632) (lf 3691192343)) (node (lf 118211393151111) (lf 1080987063388209180) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175112393) (lf 882780300131205128) (lf 16175112393) (lf 16175112393)) (node (lf 3195205) (lf 7453232284685629177876) (lf 3195205) (lf 3195205))) (node (node (lf 1319057) (lf 7822320286348798918672) (lf 1319057) (lf 1319057)) (node (lf 1071978770998051014) (lf 7379517380278345973806) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13577380161132188794928) (lf 778320) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3187075) (lf 990882084149395492) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40133852274697) (lf 116561319460892) (lf 882798990822244394) (lf 40133852274697)) (node (lf 131403384971407) (lf 116553870163992) (lf 131403384971407) (lf 131403384971407)) (node (lf 51133398278219) (lf 1008906380411404342) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056887) (lf 7748515291257270468616) (lf 1056887) (lf 1056887))) (node (node (lf 26939175854089) (lf 927851487487967304) (lf 115461069619256) (lf 26939175854089)) (node (lf 136901614297257) (lf 927841584031383580) (lf 136901614297257) (lf 136901614297257)) (node (lf 1990885) (lf 1008922871206674508) (lf 1990885) (lf 1990885)) (node (lf 3473693) (lf 7453313345080875483148) (lf 3473693) (lf 3473693))) (node (node (lf 10330428900450345598984) (lf 954842291477118992) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 110514207752328) (lf 819747496258879528) (lf 110514207752328) (lf 110514207752328)) (node (lf 8255283307) (lf 882786897200971796) (lf 8255283307) (lf 8255283307)) (node (lf 3408207) (lf 1098959680723877908) (lf 3408207) (lf 3408207))) (node (node (lf 1026913085091496068) (lf 8855364976076177129488) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 62127843418185) (lf 95665833590830) (lf 62127843418185) (lf 62127843418185)) (node (lf 16309182643) (lf 630578719991365640) (lf 16309182643) (lf 16309182643)) (node (lf 123156241842243) (lf 7453367401470543560740) (lf 123156241842243) (lf 123156241842243)))))) (node (node (node (node (node (lf 90119) (lf 756694357259911184) (lf 8707745998485074772004) (lf 90119)) (node (lf 88859811120682653817520134) (lf 954842294161932304) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 62128917192777) (lf 8855337970971087274030) (lf 62128917192777) (lf 62128917192777)) (node (lf 8389599349) (lf 6051198663690790535176) (lf 8389599349) (lf 8389599349))) (node (node (lf 79791760605869320014209030) (lf 123156241842204) (lf 1062942977796210730) (lf 79791760605869320014209030)) (node (lf 1071952929991475342) (lf 8321974296) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 138003542139083) (lf 927851479636181050) (lf 138003542139083) (lf 138003542139083)) (node (lf 1007711) (lf 9002902895471056437256) (lf 1007711) (lf 1007711))) (node (node (lf 44533509398537) (lf 1080973874818842696) (lf 7453376426261984362564) (lf 44533509398537)) (node (lf 11585104751532957909018) (lf 1080963973643681820) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1892547) (lf 1080981565829988428) (lf 1892547) (lf 1892547)) (node (lf 3440927) (lf 9002839847275296391180) (lf 3440927) (lf 3440927))) (node (node (lf 6107144219) (lf 1116971880478375952) (lf 6107144219) (lf 6107144219)) (node (lf 99740291179273090748661770) (lf 819747499480105000) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846266603) (lf 1062930883168428052) (lf 16846266603) (lf 16846266603)) (node (lf 3244369) (lf 7748434233061047418900) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597587) (lf 1008913528579162128) (lf 120957285662756) (lf 1597587)) (node (lf 26940786663433) (lf 100059182235672) (lf 26940786663433) (lf 26940786663433)) (node (lf 133605361377491) (lf 8265105211006091182126) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986896951) (lf 6789140484234552836104) (lf 7986896951) (lf 7986896951))) (node (node (lf 1006739467) (lf 927848736896958504) (lf 909834881834975280) (lf 1006739467)) (node (lf 133052920774802) (lf 1117005965339246616) (lf 133052920774802) (lf 133052920774802)) (node (lf 51133398229021) (lf 1080980466318344250) (lf 51133398229021) (lf 51133398229021)) (node (lf 8658067553) (lf 6051198665889813790732) (lf 8658067553) (lf 8658067553))) (node (node (lf 5570207763) (lf 113262784905294) (lf 134153572876356) (lf 5570207763)) (node (lf 1728707) (lf 109959484866588) (lf 1728707) (lf 1728707)) (node (lf 1941733) (lf 8855446074954330406990) (lf 1941733) (lf 1941733)) (node (lf 3326251) (lf 9395896332) (lf 3326251) (lf 3326251))) (node (node (lf 270363) (lf 783705505100316688) (lf 270363) (lf 270363)) (node (lf 51132458688581) (lf 9150485872852442087464) (lf 51132458688581) (lf 51132458688581)) (node (lf 13429788193594314358860) (lf 1062942977796333610) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3228003) (lf 9932767252) (lf 3228003) (lf 3228003)))) (node (node (node (lf 13221568645) (lf 109964249595928) (lf 7231952430489609371686) (lf 13221568645)) (node (lf 32438747488267) (lf 92364077334552) (lf 32438747488267) (lf 32438747488267)) (node (lf 64327135043605) (lf 1008906378532044854) (lf 64327135043605) (lf 64327135043605)) (node (lf 13872528070710259515448) (lf 765686708812726280) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1155085) (lf 900819991971561526) (lf 1062970465587003440) (lf 1155085)) (node (lf 93696104730989123407855654) (lf 136347764326424) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15034196180) (lf 1080973869248512072) (lf 15034196180) (lf 15034196180)) (node (lf 3318163) (lf 8707601870102859120652) (lf 3318163) (lf 3318163))) (node (node (lf 1677893637) (lf 123156242071648) (lf 1062960569982255178) (lf 1677893637)) (node (lf 56630687948871) (lf 1080980466318344220) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911047) (lf 1008923972597448790) (lf 16040911047) (lf 16040911047)) (node (lf 3506487) (lf 7305649324896429572116) (lf 3506487) (lf 3506487))) (node (node (lf 1269903) (lf 819734305340571664) (lf 1269903) (lf 1269903)) (node (lf 100344827939109294114947140) (lf 8855401018067335692328) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911055) (lf 1062957271447494724) (lf 16040911055) (lf 16040911055)) (node (lf 3506545) (lf 8117315080136474017828) (lf 3506545) (lf 3506545)))) (node (node (node (lf 11208302727) (lf 95668450738204) (lf 8707773021182350671910) (lf 11208302727)) (node (lf 15906152589) (lf 100059450884120) (lf 15906152589) (lf 15906152589)) (node (lf 1098999269653250196) (lf 100063880249398) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16846315739) (lf 8707664918298619166728) (lf 16846315739) (lf 16846315739))) (node (node (lf 11745239183) (lf 117660831105082) (lf 107764488110136) (lf 11745239183)) (node (lf 3825655849) (lf 927837185984806940) (lf 3825655849) (lf 3825655849)) (node (lf 140752589668572) (lf 8855446071655795523656) (lf 140752589668572) (lf 140752589668572)) (node (lf 3490067) (lf 76971183046668) (lf 3490067) (lf 3490067))) (node (node (lf 12282159251) (lf 1008885487810838544) (lf 134155183489116) (lf 12282159251)) (node (lf 8486466157489704943750) (lf 136347764326428) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712081609) (lf 1062924286098661384) (lf 16712081609) (lf 16712081609)) (node (lf 3162439) (lf 765693303735009300) (lf 3162439) (lf 3162439))) (node (node (lf 319523) (lf 900799098633388048) (lf 319523) (lf 319523)) (node (lf 44535523156041) (lf 8264961095818015064110) (lf 44535523156041) (lf 44535523156041)) (node (lf 7852679251) (lf 14967079004) (lf 7852679251) (lf 7852679251)) (node (lf 3441021) (lf 7305712384087305895972) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1138821) (lf 89619861815312) (lf 9002902910864219226148) (lf 1138821)) (node (lf 100617059360903) (lf 963849493416689680) (lf 100617059360903) (lf 100617059360903)) (node (lf 101553901350691461298487368) (lf 954858784151928878) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 112434676557187077582389332) (lf 6567707497755597504520) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 110512261111943) (lf 131954482479132) (lf 828760191729549360) (lf 110512261111943)) (node (lf 62125695639569) (lf 1080973869248479256) (lf 62125695639569) (lf 62125695639569)) (node (lf 120410684874907) (lf 1080973869248479290) (lf 120410684874907) (lf 120410684874907)) (node (lf 115457138689183988937637950) (lf 9002920909869565952008) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 82209907429036952849072136) (lf 113262784528460) (lf 8117477227315245695044) (lf 82209907429036952849072136)) (node (lf 516143) (lf 5100748828) (lf 516143) (lf 516143)) (node (lf 1925283) (lf 1117012562409111628) (lf 1925283) (lf 1925283)) (node (lf 3195173) (lf 107761535320076) (lf 3195173) (lf 3195173))) (node (node (lf 14698111115) (lf 756683906128085008) (lf 14698111115) (lf 14698111115)) (node (lf 120410416439435) (lf 963862685005856808) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943787) (lf 909817291058266148) (lf 16040943787) (lf 16040943787)) (node (lf 3424599) (lf 101165002326036) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1409359877) (lf 1116999919636250640) (lf 9003074047650059616292) (lf 1409359877)) (node (lf 31338833158153) (lf 113254932381720) (lf 31338833158153) (lf 31338833158153)) (node (lf 8929206032956583854226) (lf 8265123225404600696878) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130791) (lf 8707601867903835865096) (lf 16712130791) (lf 16712130791))) (node (node (lf 5033517067) (lf 1080956280485314600) (lf 1062957271447273520) (lf 5033517067)) (node (lf 7852204083) (lf 1080980466318344216) (lf 7852204083) (lf 7852204083)) (node (lf 53332555767837) (lf 1080983764853276730) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249018097) (lf 7453151215494289850380) (lf 17249018097) (lf 17249018097))) (node (node (lf 10403094675) (lf 1008922877850550356) (lf 909835981749305414) (lf 10403094675)) (node (lf 97926090784102505085681668) (lf 119852807847964) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443613413) (lf 1080977168588996686) (lf 16443613413) (lf 16443613413)) (node (lf 3506479) (lf 9002956940865608237068) (lf 3506479) (lf 3506479))) (node (node (lf 221207) (lf 8043564121643404345360) (lf 221207) (lf 221207)) (node (lf 51132458688525) (lf 981877083783921704) (lf 51132458688525) (lf 51132458688525)) (node (lf 1957999) (lf 129749620613168) (lf 1957999) (lf 1957999)) (node (lf 3424615) (lf 115458653700116) (lf 3424615) (lf 3424615)))) (node (node (node (lf 11074183301) (lf 116553869975576) (lf 8707691956389057855526) (lf 11074183301)) (node (lf 10994736881380117200906) (lf 1116985074618007576) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 134704470319301) (lf 7600959378354602573878) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712130805) (lf 828737101985349640) (lf 16712130805) (lf 16712130805))) (node (node (lf 9887797105876965343236) (lf 963877534855512118) (lf 107764085456946) (lf 9887797105876965343236)) (node (lf 101717107957911) (lf 900812289282998300) (lf 101717107957911) (lf 101717107957911)) (node (lf 778327) (lf 8855365006862502707272) (lf 778327) (lf 778327)) (node (lf 3227913) (lf 7231871351402665394188) (lf 3227913) (lf 3227913))) (node (node (lf 10000416900) (lf 136352529088632) (lf 9003074068540780544074) (lf 10000416900)) (node (lf 98531217821732469624815622) (lf 1008923970718318620) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16712081639) (lf 1008926171620704346) (lf 16712081639) (lf 16712081639)) (node (lf 3440955) (lf 8117306064141126238228) (lf 3440955) (lf 3440955))) (node (node (lf 1318945) (lf 963849490866323472) (lf 1318945) (lf 1318945)) (node (lf 43435743043599) (lf 8855446054063609479208) (lf 43435743043599) (lf 43435743043599)) (node (lf 1974385) (lf 990900776048754758) (lf 1974385) (lf 1974385)) (node (lf 3252619) (lf 801730896981262372) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208417415) (lf 13086703644) (lf 1062940778772955174) (lf 11208417415)) (node (lf 26941189349415) (lf 1008906378532012056) (lf 26941189349415) (lf 26941189349415)) (node (lf 135804116066455) (lf 8855392018564662329398) (lf 135804116066455) (lf 135804116066455)) (node (lf 114852675792889672658419804) (lf 828737103596027912) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 11745222791) (lf 131952334995514) (lf 108863999754296) (lf 11745222791)) (node (lf 66524279136281) (lf 1008901980485435420) (lf 66524279136281) (lf 66524279136281)) (node (lf 843877) (lf 1080973870054113352) (lf 843877) (lf 843877)) (node (lf 3473689) (lf 1098955282677366796) (lf 3473689) (lf 3473689))) (node (node (lf 14429905047) (lf 756683904920027152) (lf 14429905047) (lf 14429905047)) (node (lf 44535120453641) (lf 783718699239850024) (lf 44535120453641) (lf 44535120453641)) (node (lf 1117024664420122824) (lf 909804096918732812) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3490121) (lf 801722100888240148) (lf 3490121) (lf 3490121))) (node (node (lf 1368227) (lf 981863889644388368) (lf 1368227) (lf 1368227)) (node (lf 53331750412361) (lf 95662612365358) (lf 53331750412361) (lf 53331750412361)) (node (lf 16846332147) (lf 1062970465587028060) (lf 16846332147) (lf 16846332147)) (node (lf 3359103) (lf 7305739405685070168100) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1138823) (lf 107212048007184) (lf 8707773020082839044132) (lf 1138823)) (node (lf 8486285992611741450374) (lf 8855446040869469945872) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 102158438002440724053245970) (lf 1116988373153185838) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 136355885498596) (lf 7453151213295266594824) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 110512261177481) (lf 13087244316) (lf 1098976173398310960) (lf 110512261177481)) (node (lf 1466419) (lf 116553870311448) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675162) (lf 116553870311482) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056439) (lf 1098953083654373384) (lf 2056439) (lf 2056439))) (node (node (lf 720655664502898824) (lf 123158389325900) (lf 990899676335702084) (lf 720655664502898824)) (node (lf 1597507) (lf 8321974300) (lf 1597507) (lf 1597507)) (node (lf 8929278100447367282850) (lf 123153624596556) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162407) (lf 891789697402585100) (lf 3162407) (lf 3162407))) (node (node (lf 51129505521677) (lf 7822176171160722800656) (lf 51129505521677) (lf 51129505521677)) (node (lf 981897982089117834) (lf 1116985074618155048) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 9224444023324234301610) (lf 828753597277077542) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3375457) (lf 107762072190996) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2483134469) (lf 13086457880) (lf 882796790993518630) (lf 2483134469)) (node (lf 12416524455) (lf 123151744991256) (lf 12416524455) (lf 12416524455)) (node (lf 64327672045651) (lf 9150593962542034059310) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880247) (lf 7231871349203642138632) (lf 16577880247) (lf 16577880247))) (node (node (lf 11476770955) (lf 819750800632234030) (lf 655408) (lf 11476770955)) (node (lf 3825508373) (lf 1008926169741606936) (lf 3825508373) (lf 3825508373)) (node (lf 68725718556749) (lf 1117024657037197370) (lf 68725718556749) (lf 68725718556749)) (node (lf 2105585) (lf 9002677717688710758412) (lf 2105585) (lf 2105585))) (node (node (lf 14161207443) (lf 1008923975214694486) (lf 1062958370958999622) (lf 14161207443)) (node (lf 117111478853765) (lf 8322121756) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547813) (lf 8265123246295321624660) (lf 16443547813) (lf 16443547813)) (node (lf 3162419) (lf 8707854071681992327180) (lf 3162419) (lf 3162419))) (node (node (lf 778263) (lf 783705508321542160) (lf 778263) (lf 778263)) (node (lf 44535388872717) (lf 92367298854952) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584210991) (lf 990889780932476978) (lf 7584210991) (lf 7584210991)) (node (lf 3309933) (lf 129752305074196) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1105927) (lf 117658683621400) (lf 7748515307749944885286) (lf 1105927)) (node (lf 1400997) (lf 900815587817930776) (lf 1400997) (lf 1400997)) (node (lf 121510330671253) (lf 8855337975369133785142) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303956283577) (lf 990866690986606600) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 9731940491) (lf 100066497888310) (lf 11946033202) (lf 9731940491)) (node (lf 100617327796375) (lf 1008898681950502940) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827031) (lf 8855392028460266979400) (lf 1827031) (lf 1827031)) (node (lf 3244301) (lf 8707610877302113878028) (lf 3244301) (lf 3244301))) (node (node (lf 116558232961156) (lf 819734300642705424) (lf 16375513168) (lf 116558232961156)) (node (lf 127008023060679) (lf 1080983764853276700) (lf 127008023060679) (lf 127008023060679)) (node (lf 16711999657) (lf 1117024657305698416) (lf 16711999657) (lf 16711999657)) (node (lf 3350935) (lf 6567788569145960087572) (lf 3350935) (lf 3350935))) (node (node (lf 2214797329) (lf 79173159174160) (lf 2214797329) (lf 2214797329)) (node (lf 113813078204559) (lf 1080956277868068904) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577312605488510795824) (lf 14966931530) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3449251) (lf 90165322580004) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13745036271623) (lf 13086851100) (lf 801734195516145706) (lf 13745036271623)) (node (lf 91277957943849737030778894) (lf 109955995090968) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1108007568553853078) (lf 8855419040162426601526) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 14020088513050675347548) (lf 7305793433487435923464) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1187857) (lf 13087244346) (lf 12348686392) (lf 1187857)) (node (lf 66524279021593) (lf 100059450884124) (lf 66524279021593) (lf 66524279021593)) (node (lf 106994141370981130044981282) (lf 1080977167783411788) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375389) (lf 97865930522636) (lf 3375389) (lf 3375389))) (node (node (lf 10330320810210796666888) (lf 900799095143366672) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 110514274869385) (lf 783718702461075496) (lf 110514274869385) (lf 110514274869385)) (node (lf 1117024664419893416) (lf 738671709124853780) (lf 1117024664419893416) (lf 1117024664419893416)) (node (lf 3293515) (lf 9932505108) (lf 3293515) (lf 3293515))) (node (node (lf 10773348921001831055364) (lf 79173159321616) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 53331750412305) (lf 1008901980485533742) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880243) (lf 6567671468958578475016) (lf 16577880243) (lf 16577880243)) (node (lf 3539327) (lf 8117396144929766834212) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1204363) (lf 963859940119330832) (lf 1098968476817162276) (lf 1204363)) (node (lf 26940786663461) (lf 1080943083728535568) (lf 26940786663461) (lf 26940786663461)) (node (lf 133605092925651) (lf 8265096203806836424750) (lf 133605092925651) (lf 133605092925651)) (node (lf 136355885383892) (lf 8707529810309797806088) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 900812293645844612) (lf 107213658472488) (lf 101160438923312) (lf 900812293645844612)) (node (lf 133602945163411) (lf 8322121752) (lf 133602945163411) (lf 133602945163411)) (node (lf 53332555817037) (lf 136347495530554) (lf 53332555817037) (lf 53332555817037)) (node (lf 1958111) (lf 129751499767816) (lf 1958111) (lf 1958111))) (node (node (lf 87970662154376) (lf 13087244364) (lf 8117513256112264724548) (lf 87970662154376)) (node (lf 680003) (lf 963880277192015900) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 8265096221399022469198) (lf 7315693605) (lf 7315693605)) (node (lf 3424553) (lf 111060070252556) (lf 3424553) (lf 3424553))) (node (node (lf 10478164982626875818004) (lf 756683910557270032) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 44535388921925) (lf 7822320299542938452008) (lf 44535388921925) (lf 44535388921925)) (node (lf 68726792429645) (lf 1062940778773078054) (lf 68726792429645) (lf 68726792429645)) (node (lf 3490145) (lf 108861583835156) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630814725) (lf 107214597963800) (lf 1098969576328527910) (lf 4630814725)) (node (lf 11342749833) (lf 783718697226534936) (lf 11342749833) (lf 11342749833)) (node (lf 64327135158293) (lf 1116988373421981742) (lf 64327135158293) (lf 64327135158293)) (node (lf 9150697582724241866934) (lf 8707610875103090622472) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11476885643) (lf 1008901984982138926) (lf 14093533232) (lf 11476885643)) (node (lf 1387172460663029796) (lf 1117015860944044056) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 105181121531399715726983244) (lf 954873077803089992) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 3219847) (lf 7231862344203410636812) (lf 3219847) (lf 3219847))) (node (node (lf 1220629) (lf 1008926174237950042) (lf 129755660517446) (lf 1220629)) (node (lf 8412670170696942895236) (lf 1117005965339246620) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1958119) (lf 1080980467123880020) (lf 1958119) (lf 1958119)) (node (lf 3506485) (lf 738671705970737172) (lf 3506485) (lf 3506485))) (node (node (lf 1319063) (lf 8043600150440423374864) (lf 1319063) (lf 1319063)) (node (lf 59929625468997) (lf 8265096200508301541416) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194319) (lf 909834883244310596) (lf 16175194319) (lf 16175194319)) (node (lf 3408241) (lf 6567788577942053109796) (lf 3408241) (lf 3408241)))) (node (node (node (lf 2617434119) (lf 136352529055768) (lf 108862791794726) (lf 2617434119)) (node (lf 1941675) (lf 1008901980485435416) (lf 1941675) (lf 1941675)) (node (lf 990909030104334484) (lf 981884780365316150) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2056315) (lf 7305712368694143107080) (lf 2056315) (lf 2056315))) (node (node (lf 5301739535) (lf 13086851130) (lf 129754318340146) (lf 5301739535)) (node (lf 1107986675685277846) (lf 819750793317302300) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 12986944728738600452128) (lf 8855401035659521736776) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3408145) (lf 801717702841729036) (lf 3408145) (lf 3408145))) (node (node (lf 5838675991) (lf 927820693310210064) (lf 120960372670546) (lf 5838675991)) (node (lf 8486466157489772093634) (lf 1117015860944044060) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16175112361) (lf 909801897895477256) (lf 16175112361) (lf 16175112361)) (node (lf 3227973) (lf 747678907372978196) (lf 3227973) (lf 3227973))) (node (node (lf 15100813457) (lf 8043681215233716191248) (lf 15100813457) (lf 15100813457)) (node (lf 999912930287337614) (lf 819750794793762862) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194349) (lf 1826896) (lf 16175194349) (lf 16175194349)) (node (lf 3219847) (lf 1062939679261065252) (lf 3219847) (lf 3219847)))) (node (node (node (lf 40134926016521) (lf 117658683621404) (lf 107763548586026) (lf 40134926016521)) (node (lf 96218677297294) (lf 119852807700504) (lf 96218677297294) (lf 96218677297294)) (node (lf 104576584825608357357895706) (lf 9150666024534118629430) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056879) (lf 107761266884616) (lf 1056879) (lf 1056879))) (node (node (lf 18143082815497) (lf 954873085252239432) (lf 129754720993336) (lf 18143082815497)) (node (lf 16711622825) (lf 954863182198259740) (lf 16711622825) (lf 16711622825)) (node (lf 1876163) (lf 1080980466318344268) (lf 1876163) (lf 1876163)) (node (lf 3490077) (lf 828739302619283468) (lf 3490077) (lf 3490077))) (node (node (lf 10330428900450345582600) (lf 963849490866077712) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1663051) (lf 7822239234749645635624) (lf 1663051) (lf 1663051)) (node (lf 7315742795) (lf 891794096455729172) (lf 7315742795) (lf 7315742795)) (node (lf 3440975) (lf 6789203541226405904404) (lf 3440975) (lf 3440975))) (node (node (lf 1368103) (lf 927820696397660176) (lf 1368103) (lf 1368103)) (node (lf 44535388905489) (lf 900815588086579246) (lf 44535388905489) (lf 44535388905489)) (node (lf 9224480056519836713138) (lf 76974940848136) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 89619861536784) (lf 882795692287361060) (lf 89619861536784) (lf 89619861536784)))))))
set_option maxRecDepth 524288 in
private def p32116 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd7e191835e86c30c8c1b04399864a0e621cdc325073510be193842e88e3135c238447389ae11ca24dc4d50935125e26a8496892b135424a449989aa1262274c4d309d1139e26984e689d7134c275527386464a3a28ac51524e54a9629b923483fb07b40fe51b989ae46e2152c1f30549169e0f785a68e47014439152a38a52185a950c11d00d6085a94fc1dd06294a760bc929b8f361bb63eb86eca533084c10c854905054a5e0998156a52b170414147058e0a06ea949c03d06654a46294857120e3141430b471f8fae1c7a3a2c7d70e891f363b187cc9ec33d84838528f80e615341b3528d81de03ac014433386320cca90fc401243d4a2e945843f08763e5a945cfaf088e4472216c3270859415e82c84471ec53d869458f61088e415a945c43f08763d6a944c0e702b14a1e0c2819ea23f10fc88f52858a4e15d2800c1d50f46067c380c7590e013d2e7a590011e8a10e480244e589961392941c5450ae94a062de85bb0a2d49fe3cd87d58fae1f5293ec4cb03aa12bc27051638a8a15c2792c3a907863c92895cfbb225610f48b1442d8bfa10b293dc3270642118a93cc4d70c720d5c23b50719eca41c421e905c885b04f421652779162217c03d882ea4eb0c942ca8516a4e7141c00e82188e4f1d5c3935271826610ba937c015003a0262936c0190131408e03382189e9f152c2a486a09e97408c7a584351e9d408e221843d204549ae193842c9e373c6c79283cd1e5949a60f785450429499e06e8274a4cb1a8c3038672a4c70a04930c5c90b8a145a197c319065d093e0f480a9049d13b635a84eca4bf3c040b98eb2a4bb1ae418a525b85d20bac54e5259a4b2496c78883a91e6d496e92c925b074e3c4a92dc3ad24b33c8c79083bf1e11495e92b8e4f02063b8292bc105020e37e292ac04f029d494e6868d1b0942344a928c3af075644a2927c039249549360f480af049d492e28e83348ec71e543b141fd8a72014c0fe52498a6e185a923c52f0c2d461e2a691868d371a6434d835107b949160a6819ea48716dc187828d01ba09ca920c0e7023548fe26586ad081a138a91ec319076a1474198523b81524762919c6b9246548e6329865b0d4148de057824c8e6f1f7439b523583da013c0fe523389a607842765231a462148c28f912ca463401c28d9008a45f48bc88c852122b948be28d851d22350b2618682c8a45b1b343ae522b80660cc2914c32300da03cc1b35227a22a0efc8a952258052462c14f82dea44744541e18f26a44302e41cb521f881a0fd44f447298fe21ca290ecf3f04463d520cec4cb09c6067490dc79924331f9437c521783ba039c08e52159fae40e41118e52a42716342e6421783de085a908c0b90731461e0f79186a4071acc17d83149e3b3c7488c920322153c7678e83ab07523caa78ed14707863c72907c59107320e5401086670a2d4836111901ca41739ec74a83a91d11482629486590ae1481e0d8810ca40b0c8c0ee811d00da03a41b3411f83ba047a901c3b107523c2a900c5b70516176a1f0c4d901e60f828ffc0b9073547f63338423092d37f673d8e95078637f28fdd1fb22320f0479551fb877e0f1478551f99e5245641e191168f3f1e843cf51f783ba04728fac30d040216dc13a81b5059547ce3328189060d47c6028833ca3df078418a42a58bfa04f415251ed81ce47ae0ee8116869f14ec030834ea3d3088c8f3d17f01061c3c366c7df0d9947962e085e2a39b14b429491cca3c704c48ef51e183be1ae48d051df8092053a8eec7b30e21476e33683c50b49476601683bd0206033a8ebc6bd0eb547562bf85a0a3a70eac87851d18b0216828e7c3310b4a470e3af87b38f9e1eca390d1c30e4147367fa91010a0213f48e682bd21963e3c09882a6a39b14b429491cb9fea47261599100a38f18f40b782dea38b040406747718ee2470e3ee875aa383005c007809a83ef00e40f4852503ed46fe290803d088e0cd28dec5e10bbe1a828ddc5fb054d46e631e816f08e946de18f85e7024e10628dac7710fba1b528d9c64f0caa1a828d8c04d067946be0cc83c501a946b60af8623235705f48d4c64b234f1bc43d087d8a34b16fc2f151a3838206fc142869d05c105662e0828482a70c340ae86250596192c3a087f10fa1028e0ac801102a50286051800d0141468626984eca33b0c948ce45a78a8a08dc169806f0431168e2d384f10b45467e8cc814ea33b16540618398a337145c2e685ef0d414666097812d03990f862e583e0a1e707cc879478d89b20f823b3c7dd0ee11af635e87668ee707b40fe472386421c8a3b4c7dd0e411afe35f87728d871b0c3c646bf8d7e1da28cbc031005a3b0a3bbc6a50bb51c8e29a845b06811b1e36387768e331c643ef8722a32b1aa432347178fba1c5a8c9c64b0c1d4646088918f8f3a1b863e286e0a31b05a40b68028a31705ac0b38028a313149c2f1518780e608628c2c74b0fe21f828c1c1310549460604580910051187e12882828c33187c27e8618a1e704c42f982a4a1d743ac87983c321c543ae1d883ab21d545fe0f281f6a2f345e48b9917b22fb331420689d8a2f7101c1f88cf4a2f345e468989f30812331a8bcd17522ef339c20189e2a2eb0fec1ff83e713f545ce1fe840107d633328b8c06b00de07328b7c04d068145b60248156a2d700bc01a803b1be5) (ReplayFast.packedGroup 6 0x4d8e0798284a6c306d4087535f8c560b2299cc40926714d7600c814ea59718340a68fba8eff4b2c0cd446988d21dfa9adc18d03994d6637f819ea6af1a4434a849926ab071c3c6534385f20c54349869526854d4e38081a0a6a31bfc3a9534f8b6e07fc3e147ed830a198c3f681a0a69b1bb436947f78f3a1a143fb53478e0219ca37cc4b50df111fe184934708fd4d2e185874b0d920c1c0ad9349852e0b7a9a3c76f0ea54d160e3849886e70d0c1b9534384120a140e482e0a68310748dc533f84020b9c81a52bb81e64aea99ec0cf26771b6c3b241838d8a1c920a0c14103054ce61749316a66f02340145335808648ac014533380864cc69158098a65f493c954532d838e0472907c59d241d4cae0e091a08dcf1b84373532989ca4a6c0bf53278db61ee2992c6350d414c8e2dc83d08bef17dc35042738b7209ca990c03901a54c7e2c98254a41f03742db920ea63b17b430d531b896a1a9c271478f830a198c18444698f1e11a298cc07d021d4c5e0ed807d262b139494d817ca4a31ab4928923ea6270614988c1a124321e6426f530f8e2a1d92986d18f09c94c2e39486dc8123024406c811ea613025c08f530781c20f4a0c1c183033d4c16134811ea60716ac28b530181b2035c01452ff8476047a97ec04901b54bee072811ca5f31bec37681788e0b486438247ed8cea1c0638087eca5ef03a408e52f5831211fa979c25504d54bc61a98516a5df019c10b52eda4a2138a903d20703414bae2a28216a5d314c419c52e78a9a0d9208cc1c702314b968ee85a4a5c705140cf52e186a20f8c33fc69d08ed177618482450505175e2ee867f0bad4b7e0ea84e2a5bb01143b952dba436068296cc0e725294b5e3d785daa5ab06140d052d3a15a0edc77552d1876a3b8a967c1a12436138a966c045246d4b2e90c86eaa59303340d252c783be4682962d2bf09c94b0e2da85daa583138c95fc79f0f8d4af68fd810ea577172c14152b98b7209d295bc54520454ad62cc826aa56714ac19c52b1821e47ec2ed52af8dc21bf294cc6c30ec1499e1d58ffea4a319d4927c7ad0f311c9e3938702a497013c91bc52d0ee548ae031806503991bd636286f4a32310348c8923ea41f04342ec91fb8dca1f228fcc5bf07c547d600b8098a3df18f48f4c35108ed476e06f810ea39f1a9c25a92a8a35f1d4c35384b50f3e4aa23fbc7af0bb11e8e2e082808eab1d543d147f5827a17f415347f38ce6146c33a47f18a5e16b23f7c319239d1f960f79298833b07540ce47e3851647d23efc03123d1138635584e08fbb00d48d747d78a36476a0a9c2ef02a51f3e8fd91f88f970ec492847c58786493a3e1c30f24cd1eee18c924a8f630c6491547a18b0648da3cac6b70bc51e4635a91ee8eb30c949074273861e09ca125c1e9049509360f4824c87170c741c544e38996138a165c30d0595081e0f38206840b079c102420383ce080a13ac30f04e90e1e18e8386858f0c3416342c5861a0b12182c30b060909de1878276853b07ac14e433186320cc2196c31906590cd618c8334882f0c7c20b434b86360d2a1a6c31b0699105618f841488370c7c20d447f899a11fa1e8c4d107a11d563ac87548e931d643a446f38eb21bca372c7590dc906ee3d081ba82571e8409546ff8f421bfa3bcc7a10ef11e0e3d087828edf1e843c846e38f421b8a3abc7a10edd1bc63d086f080171d5c00547358eae1cd238ac7570e291b6e3ab86da8da31d5c36846c58f2a1b1236cc7950db11ebe3e287c28f031f143c0472d8f8a1cb229ec7d70a791cf63eb873c8f1f1f5c3c747ad8fca1f8a3a6c7e50e991cee3f2873a8f4b1fc43d246c98fe21b223bdc7f10ef51d2e3f8874a8e831fc43a047ab8f761f2a3c9c7bb0f25062e3e7818a8f0f1f3c3c347758f9e1dd2399c7cf0e651b5e3e786d68f0b1f7c3c247318fbe1cc2383c7dd0e0d1aee3ee86ba8f131f743c4468f8fee1a3a3d4c7f30d1d1e9e3fa868e8f4b1fbc347453d8f5e14f2385c7b10a7913de3d484f68e131e9c27b47078f4a13da381c7ad09ed1bd63d584f683771c2c0dd46e78e1206ea369c70703751b2638181ba83171bd40c5412b8dce04aa058c6d30161002e364800a8d8b1b1400546c18d82002a35dc6bb00151be60ea84cb09c61e643f286f9030a067c3f186630ce61e5c956c7f10e960ad418352ab80a2115c1a0430786160c1a184c30b061111a6267846887a713441e9517b87fa45ea1c2c31d07090e2618e838887070c741c14419863e1062954c4cb09c1137626584dc89bf132c26f44ed89a613b2953c1e124b9408e0f79022a2df0c848b7527583e249d2938c32724e148fe0ed923ea49b160c926524183ba4902910c325244147fe19291fea37f0c648df51bb83e646ea8f9c30b23e548461929210869f0c6c1a751f1864247c28d8c321236147f626a91fc87cb13641f2528f864a45ba19fc321067d0cf6190833c89271354249433b86420cea1a0c32106810ce61908338873b0c941ce4397864a0e5a1cac3250729460e0f9918287bf13641ef43dd89b20f721f1c4d907c508660f78218842b07bc10a421b83de086a150c1f3054110c61938430842707bc109436586460d9223cc4d708f111de26b847688eb135c23a42a983e60aa2151c1f305450a9e0f982a684ab07c412a436786460d9a1b1c32306c5)) (q (ReplayFast.packedGroup 6 0x170c28b54c18d321e329c7c28d01ba10349c7923ea97f0304244839aa6b713549ad45dd8302071c2ee54bd83aa067aa5dc1d5034152e6355914ca96f0e8c1e68cf6a96b0a3c08754b38be6185a96dc6ab25b552c66908d3907ee280aa57c3eb177152b6006833ea95714c48d8519183b64642a54c21d03f9183e336860ea94f0c64220943923861f12a52c6091a7d1c6e137871aa947007c0a747df80b61f7aa50c7650db65082a4fc2c10e7a1d3aa4ec131029d526e26984d5098952661e6948c81a70cd499d80d2a92f17cc22c9444a92b4cec198549387ee037c986549180ce027aa47c131054d43ce16690f2847708ec96e548d80c214ec1a6548ba4fe192aa44c15f03b21a9ca43d29d2551521617b91aca907030c2ca839ca90317cc153547f87d20fd454d547d952a1004552547b8faa192aa3cc03f261e0cd251aca3528f22adc25a8abaa8f3128c2548ac084e70384139547785c20a8aa3ad2bf09c551ce356840d247e4afe95f85daa77b19949de9370a8e304c492a45338a664b72a37c4d509b251b62c48394a8d715fca1fc51d287d51a6258864724fe4aa2973c07325cd519e26584ad0c0a13849d7d27f0c8d28d651a93af146d04660de8118a8cb018410254638ae615d42df9238a8c31514a29545f8e9a0c1a707ce0f05660ad47034e0f9c1e0af4712545d8a860d8aa2dc505043151662c48398a8af16541cd545581560ec4067424f8b02093aa29c2cd0431514616682a8a89f0f0c19853b18c7a4ec2a26c037006237ea38dc20505261ccc38d544b843e45faa24c48124e1511e09485eb08315116297861c8f6b1eac3da54438e2e0812a09c04128255106008801f01b550fe19a91c30b4150be1b8942ea87b007c150543b8a160a8aa1cc5810fad50de8ee85a0a86750cc38654358daa50ce3b383868d7f1afc1c35431851a1682a17c033066648b404147218e420cc2369c7450da550b628185aca857057c8a69429a34e05e2a13c52f0c2950962d694238a16185aa10c0a9019d507e2ca80c304a950762c18386a83700341a0476d8d861db24edc9db22ea33341f689e0a8331534039821aa82f005c10d54158b1247faa09c09b2823005c06d540f8a564aaaa06c48123fd502e0348364a81302bc2c18388a80f14d422a916ea80b16242d65403808e0cf2a00c52b22dd4ffe2f982a2a7fb02a406953fb88b2028a9fcc6d70e214fde2a18364882f17ac0948416a7eb114c94b53f3808e0dec19e53f1808a14dc3b953ef8616198c3d2530fa61e45fa9f6c50506c64fa29f5c1f103de0a029f4c42b08f117de2fd85f6a7cf198c33a53e59f1a43ec15e8ff08c3f00a4946861ea7c703340e981a0a7c30a0c14282530416145a9efc6230c854f760e2849aa647038499152f18f1a0f8c1c692f0a7b7128433086a703aa1d2498d537383b6037c9b984e4a7b3188c0af86ab03b246a68d48178a6d31a9c9b453d78d6219729eac1d900fa102499453d381c6039401453d1830a198c18353cf83c213a29e6c63b05c54f2e35891a0a793076c20484e4a78f18ac0b282caa78b07749e1c2ff276d4f0625a81a0a77f12f43f653bd8e9a1ea29ddc59d148d4ee656387ed1509493e9278678a76f1acc18a53b5a31a11da37ec7af0df94ece31282ef0c894b6e0ea818709464b6c954510f85de443a9d8c16f08f14ebe2508a3ca75b198497653ab83b205f28a6c6230c8d443e0ae939e827749643e5910f0786453209bc13b026e07329d4d14b1e660eac89253a7896212cc24f8b5aa74b107423853a3a74612c425a8a2ca7472a7c2598a3ca743107423144ab896212cc2558b4aa73f1aac98ac1d926294e7617c87909a6328841fb8d30a73710041fa8cf89a5b34b46a853998b9603cc1f147cd8f9a183a9afc16526bd4e5e04b811ca72b276c4fa84091991276e1f4840307f6276a696cd1907d234b29c9d3931432287420089f4a7274e4c201840d1a314e4e6a884051a29483e2f9861a8fef12f42ce86a503aa100498d87f725d915e60e986a5019a483a2bbc57709f215e29c8c0df03a60fdc98d938fa31e04329c6c0ef041e0a12373c6e702194c360ed930d021d03f620e847481f7061418581d301fa066c07d81010da61bb40ba40fd8df61bdc37686c901fa05d29b1c5cb26c54dee03e817c98974dec625898713ea275425e859d0d4a198c0c286750fd61bfc4b5938b828607440cf538983aa100498d53878cc219d29c2c28d15e54e0e0be93818de21d1a97cd2f903494dfe0a1937d85324de63318185060e4d440cf4c4b98964dea928c2b31cb1312e9198c4b240f481c5af84bd1a29481e25a84b11669312e352937903b6103491f920726fa1e6c3cc8c4b193e2c543a292190f5a167406692510cf206940d0868305760ad40d782c8a6f31a945af8cb31a2a074c2ce80cd0fd9481e0ed840d247e1e643ce92190dc24de49be8c9f162a0334903537d8d4a198c37c92ed0b3a2cd29bcc40d0d4a0a3c146937d26862ed456d9379172d4df657986f917f54dee50e8b631a3232dc9bc92331aa14de620193778d4e1be29bac04301354dce1e887818f021e729b8c29923e54dbe25681d926d11a3e0b2868ea6db04c4150536b82de11da9b4d2a90e93493c339468f899e0c2c315829905921d2434752ed8d4e4bb29b3c697092d4d9619383250929) (ReplayFast.packedGroup 6 0xfa44bd542982863aca323d4290c8d575e0a18976a77b13349de55d5abaa304c1f68c1cabab0fdc2018c0caba72f9c14c8bf6aba31aac27255cf8d464fbaae5c7412b95573600f801901e9572e3a582c504de0c12ae4c1e109d9571e94e84deab8b075c0a180cd2ad1570e0b782e2a55b198c0ec86a709624ca4272931526d21e5c0d792acab83050c98d84b50f361e64376921902ee06bca5e550189b6100ca80524f8d56181c25a924f263556fe0a18149168d56f60ec84e50f3248640a1951f265206bcaddc10103354ef618693bca003400427155b9a4364aa286ad0d5203e3d2415a8fe8aa97383caa555b7aade19c2adac6070cf156ce0c2877eab631bc43ec9014aa23101ca884c8782862d22627cc4f1636321cad7c1852b4d56b60de849688d311a41e9551183b25442ad5c169085d56a60ae94f0ab4f05743bfc1430efd56963d687d2ab471ab427255a182ba05e27d0c6ad09b93d1e7d08f468eff07443bf8178a59f12cc9675581ab021ba2acfc03f066944de89b8e94ab3b1894177864aaa231ab4a8884e4ab371f448a6534da69a05e2accd1a702f9443e3568407262943ae1fa910e9e0b43ac7828ef907523bf2acbc7110e660a52acac695253d564eac98e8d0756380aac9c3a91d155646899836d2229563e13787a0ab1b1f7c83a5433807e0ea4a19917ea8cb1aac0be91a70c8d1c5e38b946485230a448bf538382ba4e0aac5c16f05c10a463888733052156260a19568a887510c38655878c4a057403b557b807e55ea89bd11906da44da8c7c1db09ca463c08454658a765192ac2d0e51cde0db48765583a0fa42041b68e46ab031d04165557f9eae0acc7b2557d82720a9aabdd30f2a0955e601b94212aef4fe48bf4e0f83ea383c71082b11cd155d615e8e40834b55cc0d1c1a3034e0692ab9c6070d4a1bec37f87d50fd655c6932956f8d0619120bfc49d279d05ee0bf81a902f555b60d7819eaad70a5c1605569896a4c6c90d81a4aacf49cc914827eaacb0d8c077827eaac711d49395561aac20bd41758956aac32714174896aaabf0bd45ea555d933a0bd44a9555baab60bd41758a70aab731fc1748ac2aab3266c4ca955187ea2662a97cbbb2aa22f3a807c06f04313f9e294952e9e8f403c7a382b51fcd405e26093cea00f1fd41714ec7a00e3b1c1d59016aaaf339caa28c56aaab30146048a572a8a2f72aa9ce2b20320dc4801502d81d247da802d005202e401c1d3902caaa30fa45d9554f80e6085aa96d52d1c55553639d8742aa97383c718554993fa285c1f489f2a01738a48058ffea94b18249d7c1491f71312e0af815d18e5062e30393af09c9051e303914c8247181ca5240ad9896355a03bc6070d46037c26881d70c8e1f643e886f10f0606ec9f787a502f205f41e88123015a19840a1814700ee062c360554583b25512aa3c15d26715516312815d0d5613943cd95418dda1d143ea9540aa87198c3475541a9e205e415a8646aa7f1a8c3038646aa7b0414762553b801e005c04f553980ce019417155379d86040471455358d5654ce0ec84e4aa63407c1578fe8aa5f19742bb552d844e3f12a95c2b51f7d54a61d487b0aa4f057498a42058e320812a92ce2b20060db4806500b86da402aa17c107285d548e3559516aa43050ca8fd29d09c954760bc81af0335546e72082b51c6954660e48116a5f3074497c5517a9161392a3dc0d509c94056312864aa00b405480283ad1ff940561d483bf202903563cd862528f5034606a800301a148b6019922caa2b0de4034945ca45b020c91687b0aa27039c13f55118f3a543e3d785d4a29f09ec2e6512da25a3ff41d88ebea25b0f0c1d48ec09e7344b48a783ab1e714fae03483628c3f4fac30f53e1a4c24f82994c1d92651489628892248fdf14743f754fb8c6a53ea307c51b0c1d519e3519466a8d70ea4a3553ad89424eb29b9c3f726e54f060ea93c0a6df1a9c9b74579880a15e2965c4bb25954c5e2049316a9bf14fca6f54d78812535a9c7c1db271d543601b917e89c3132c270550b8d56054aa82c5252a09542635b8314841b05ac106544d807e51329f4c63527d14c6e0ea931a8f8b0c643e247a183d21e82a83c0e923f1541601f8330aa0706f40e3811a992b272c64d83f7192954065d583f7176153fe0548581049953f6240839aa9f7144c288918d00520d6423b54f9a332055aa7bc0ed07bd4dae31e936aa9eb14fc2a086a0a7e714ac9f954f38a5646c2a78c625059153be2968242a9db02dc0598282a9d7138c3c083d2a7131ab42ce924f271153a615b82bb1c61539e04082ed2755539634e86990bfe4a02a71c50709fe15baa70c07106c13a16742837106de4422742ce8506d639fa9f6c01902d24fb2a6fc5850a4e145aa6ec54706c5536e03681cca2eb45d4a6d89f107e633d2a6dc40907de27a2a6cd4d90812101c1fd89f2a9b3536450b83fd13e1536620583ff1a25083610682e0a9af100c2068cc6a9a7534ca6ad4d50206041c77454d59bfe041472a54d3a16e534674881011e4d435686a82b1057a436286acfad05663e127d0d0d505660ac47d050d59f060af486a54cf847e4b32a66c5f7054d216626c80e90399215e42b88590a2d532e26584cf1a892d2651d8149169153262578fb4a98f30dc06e8a18a98b0a64160515b9f52406c15e915aa987))) (q (q (ReplayFast.packedGroup 6 0x5922ae5c6632b961f42b34c299096a5a3a9f7c1d12cd14f7e311860727de1f449ef56c5817e5a9a048c0910d2a5b0e120929ead7b0d941ef4091a60a0242b5dc54706cd3e6e1d58f9aad6316749d647358e6a126ab4dc59d25d956e607483deaac735445618b632c52355a5a4d69b1691494e1f58b3a99a314943ef47358932109426345cd830a56e2048c73506465ac434e8565023e58f404881ef046e01ccb3a930105be5b0c09e956281231a54b5d96b10e6a4cb4b1e809106ea15942a383230d2a4b1c1b48cd101ee1a7412182e52d7a56342e981dd23ee481442c84752c8e173469686170a1e4f4c2108429098e494c0919166ad87151c19185c306aa0a7a929c3b924a5563681491250a4a563239ac6952d761a54b5496b106d203dc10e8735046e3fd487f90ef1ce25b0628f94b780ba1ee601891e68e6b03dcb5883692d7a58f499685650d2a1a7c34c94f519a2087407b81dd10b2591c2e692130c2e15ecb5f85d3052a1cd439887b90e1e52dc28f917f0b4200c41d18e8aa96f404ca5b900cad7f40a48b485232b195af67489155203243dc28f87df046e41aab5dc23d253d5a4e7158e8b1d3e39fc28f9692ad7301bcb3a505f80ba016c82f56b7a22a45548a1857f286602bcb5ac25d21095ace17a9630ad6333448169686ab1b3a7cac69028ad5f4734b0d56ada0ea09bc8455089a11209bc83956aba24e0acc86756a985ca4a7ab53c58f04a9564674295911d215a960b98fa6ad3f5a7c19e56a38a52586a988c4b326215a86295961aad3f003c0fc92f2ad3b151c1af5519837e54629b8ca75150e4dc455d569b990e053455856998c12181c559569780e65372668c21d0d2a16fc2de85bb0ad6047c063921124664a7cb0c826305ca47dca7996772d2a3a146688a8d164233a462a966119d53346adb8cd1189e0fa4664963116315a5680c91552266450c74891150a3e0db4b49c3a92af55a461069224a76b57ec9da429f83e6145c14f9300ac7b06fcb1e568f82864de2b39ca912ce62a4ab46c1f103da09aab45c3f508023032b44c5272c355a1e34c869f0d2a53d4b0d84fb0b995a161f783e911f55a0e48b892307ce2412b40c4bd0952342a916c51d245959d634c869f0d2a59d2b3fc58d073149262f99248acfb1a7cb3dc0b501660732a80d501132a0fa44c9567993320fbc4ca567780da0d8a9afc29926bd59d67a7821aaad30754ab45673ac6228aab38d63114560fbc517532d837a4cb2b37c133029d4c5659f8b67164a2c245af815d07de4c52b36c1d92cd70bd4ab8566982865912b33c6a72ad958e60df9638accb46149f355c7895e571ab31c9b912ee59860a181d10d46181c323565f97d659145f255d9abb225e29cbc0e9272d591633084a9030e5912ab8c6070d5655c2b2ed2a105c551960ae862503b2181caa2810728c956e625a95b9278131cea158be28e770bd4b0046eb989631cc37581d713a6287c50586630d461a3a375c1790c8e1bac351873b298a32e2639c9c3190231cc0eb86a32855596e35181d1028a18143234a8b87ea2a2aa90c6ad2a410676259819caa8305743129540a9175744311948aacb31a7410691c702de5374afb8478acaf406410f906aacab08049e3478187de0d143c084e4ac2314fc2b955df895e05140eb807d0812137cb088799035e577a3c0c781260d594e00d8362aca307bc0f68242ac9f109c2ff564d83b60fdc272564b845a38eab24c15d298a0a64ae58738ac8f141428585ccac8b067c380c70124c9590e0ae80fa9ecb09bc7b2464782ba18943235641837e11d2b1fc2df05ba05ac10b54878d4e521ab14c6a7028658a2b1ec1c9023958ee0af934cac73072408d5637883e11d2b1ac1012b81577625d95dcac631a8cb1856338436090ab18c1d52c41521e0ec8149095a521ab17c143053205e49c094f0ac5b0514323562b83b2057435481432b6356c40bc5629896a55b2b13c1ef03e60b72b12d27f0c91588e3fa91b8aadb0744954879b0f321bb490c956d02f1588625a86072ae355c4954561fa7de198c3f08672ac3b14fc2b8561b8a7e15bab0cc2f9253d585e1a895f0ac2b0bbcaa254c38b8e530ab09c2e5254d5846257814509be583e94d8176ac1b3e5cb05cf9f06da3872a7cc69f29f158260f093c2ac0f05340668eb6ac0b43fcb01d0e707863c02b00c1490c12191aa90c15d03b20ba4a9055ffabee4ec2afec47508e205b41b155fb864e0c8c23855f982de0b8c8dc95f783e60c9c2fe8516a68706fc33f51a385f24d0c10491a2abeb010404f529d856a3faa93ec1d9028a4a7493e55f383e207bca89464d852e17fa324c64d0cfa1922af8c41f08e157be3048607178557b63f09264aae31e6c3cc87d50f5a55c2ad5c4772b5611c2af5c6091a3957a6835826f2109334666883fb07de33ea668cccb07d23342164d38105912c2e5b395451615579e24d81c508f157960a48ad2a9cf0574a7355e3987230fcaa28beaabc307640ae95c6abbf4864a5e446981c2059423455dd8ce6576e380819eab6f56dc1f483fb151556de54483ef15290c163318304a65f4cbc9f3547b896e183433c462b8c0e56da234c3450c5611a2a34c74505914c563539314a8cf0754a3d52ef8d4612c40ec93690d0651a2950d2ef25410f2625b832b07914dbe0ec94670c0a1a0c9b755d99306) (ReplayFast.packedGroup 6 0x17421acc47706f20d64b1945d1ab7a2bca2e6c6950b3e0c540e792a7018e02442d785d10ad616fc7c885cd12ce274450d82f50d464f7ca9095171411173604880c70d2a167c9538315039e17442b585bf1f22157c0df82630d3a173480a820d05be0b84a8b95af29664894a6893e52ce225b280ac0910b3e17442b582630a7e59627c8c96b1432261c51093952b11174634a859f062a06fc0e792a7018e02442e885651f2240542e682f52d11173635582f512a225b42e68958a02b031c34a92a7062a073c7c890152d12285c4d8898313a2286c0a186a9030a181c331819b2856592437d8a0913821cf4ab591c6a02b031c34a92a7062a073c7c886ab202a2614b108a1ea02b031c34a8315039e4a9c7c881bf0ba206f4134853f0d3a405416f87f52d8e1aaca4584e528ce1e6cb568988a8cf1a6496d9631142a283c24d95ff242540560638695062a073c9538f9104d25b1c80a89512a8a25ca80ad63128ce271a7c8d5e9143a28644c389d514425a1435695890ba61fb22e8c53f0b5e1a74b51856f0ba23e4417a967d12d2259c4a8896d12b2585c35486f89f234054b4489831436050c30395211f22478c16f501589fa5abc80a45d1abd2279450e8a19130e275451095110ba2101c37c548b8d56522ab69d44123bd5b1e2e990fead7f0d449b556ad8faa181c32455ff8b860d44aff56a1827a10ba89cc2f5231d402e80582b9223644e41b68e96ad2b276c8ba89d8acb35044a099632ab5f010404d55178a7e157c2dd85bf2cb153ae35394eaa8cf5514a334c7383b61aac20495168dd731ccad7828d0dd62d72639c1d70d565634639828d0dd62d42639cc7315d556beb4a8aee98971a8c9ef46eb9896050c3bf86eb030a181c65c4c73828656bc303966118e556be5f595af17f94f7e26793deaa3b07440a1951cad2b2f9cb308c389aa330dc1468d50acc733b41468c08a31f1aac03e8409262e06d48c755219436259c4e0966113054056a9096632cfa585c80a566383b21aacb699663080e545c31289732c62271aa90d5e9143a261c50c89e5138a101ca90514186da45022cfd2330b3d578e30396c68b3f09a42cf558d8d5607648d68623020e545aaabca3b157e2a14563939526ed167e2cf823d046e09041728091043a555c1b4856b05f25a24af490152b1a578cb4a8107081a38ec724826f14c15a564aa89690ba65ab2ac6d6df2b1a25a408384032db14056355946703b613943cd87d5202a5a4e538828d14a5519e355895128ce255aaf4cac314c60a344b555578b3e08f4120853f01220874aab853f2d0e5a842b785192bd259f2b44ca5f157a0a344b3567d92b62a3c1468a56ac2f101c2048968abab1a74b0b94c28b3f08f4120853f012208742cf856b2aaf157c2dd85bf24215556715836f20194846a0891b124220d8cb4a959113b65b744ec459f85f21a742cf95fb047a08dc12082e501225104b5e955706d21594b448375009a0d04af18471029e57c422796d7298659f408395552ba95a26aab836905f2167c11e823704820b9429f8091043a0df41a892132d265afcb698107222a4554b4496daad7f5afcb705557812208f412082e50a7e0874b4396a10ade1464af49556ad7f5b7cb5bd11522aa5a261d49142abd30f2cb5b459f8482024417c859f009a0c44af4567dada6174cb5f55e9a882504406d81712cf9578e02680b701b5167e17c823d046e0b9412e83110b3d50ce099845c8b3f53442b2856b0d2a1a7c34c94f506d2024410e9441282205c4b3e80db002a5a24b2383cb06fa0f54b49859f2b1a041c2e996d28b3f4214af49155222a4064b6d9143015e1604af1859f28655b86b6d96df8ba65632b44d4112d7a036ca61804d2d115af6009802101b55a261b3837ca9a31a6434f869d2d1246f4a6854d5a9aa0404aaace4904de38eaa6aced504de3b72a68c09129aa5554a6896bcaaab5354b44855f0122098caaa8243244a5a94b5e81071c5639c415b8e1cad7b27944bb89e12d66279a912c1ef0d3a01240a7801f004e006494092252ce9555612e80c729aa5a242df809105ca08dc17c8c4f2aaa598c08383f71c9238ec1378c04ad3f0c540df82e0a9ab5a242df969d2b22157c2dd94d52d3d5a9674896a521ed5356b4485bf2d3a5af2a68d4d529a15b7690896dcadb339fcb6c8e2aadbb5a4c0839694adb744548aa90192db31474abd56d7a0325b567d382bd22ad5af6a799590acc7598c4f35555abd25552b44d6d50d321a7c34a94f52c365a1cb4481fb04d6507cb53801701765af2b6ad6892da950460069410adab5a8413180910d2a1a74b0d84fd2dae555c17296d5062a06fcb57c2df28820a9aaabc0912d5e08dc17c95572b1a174cab189e319ce33bca328c56ab1b3a7c083958cadaf0244b4383cb2c36146413196d6ada75b4c50e56d7843a5adeac8955307aa5364b5b555786220be4aab56d5aac2556c1468bdd05de3022b69c985143e59844e156d19aa2355c25a8b62ad0b286451084b5130d555eaaa96852aae0a34b31d66313c9555eaab80acad0b279c1468ceead0728446a5828d185d23f6b41968511fa0fec48755e78d321a74af355b7ab6e2a3455183e715315b3e9bb8a84ad9b2c1463e93ef18e92a2eb668a8b15195b3620383f115455b2e2c285acad9358a4677532f896a4cbab63c1430cc6)) (q (ReplayFast.packedGroup 6 0x764ae887970ef61aac3cd87d505ea181c8a68b012ae24dbc2508aff141e2c0a15fc607229a16bc34e8ae715fa2ce406e82f92b16471c0ff829704ee0afc315824503ea4ad2584c7810d5626fc0ec8695015a16fc34c85af0d3a2c54ae88b090f2e2d043a5937305ea0dfc58582f9062a06f40df8b1705be0a5c3fa91f309362d6a58ac40307ee33ea584c7810d5626fc17a95bc8f0326fc0ec8695015a16fc34c85af0d3a31dc35383590dd62bcc59f84e526e61e043cb837f05ca0ba43a58315161206f40df8b1505be0a5c3fa91f309362d623c0c5bf0dd62cfc35381d90b5e13943cb877b260e0d0c2b585bf167e07642d78b2500fa1e0498a936b16a51bae0ec86ea98ef16fc0488b671a6232ec0ec8d1d019a320a507c41d130126fe05685bf012226fc50796b30c0e57645abc2f516a30764b1295d095db1f543244a0f8b7e26dc4c489ff0286038480a82f50d5607642d7869d2ba25514a8f8797138e056c0af877b05f20b7c50783d306861fd49d849bf83b21a54048869d130e2884b4281432cce0b94ab08315037e4d244df49818b5e0f4c1e8834306fe579a103c061040d1baeb1a95888cff057cacc914c815b024434c86950d3a02b417c8315254e073c0de81bf05be0a5c3fa89810cfe57a4b4486ab16a21bac0828a3915061be4562467f8cfe31dc576828d16ca2c4c5ae86070cc64da424e84a1092e2d5a576caef15ea0bd4ab8849d0942125c5764c77a70a2d8a33fcc77196e050c33f8cb11aa64de4b22849d092e5a0a33fc2f50d5656f4201867e996f0a3417a8143196e30e45fb8607293e4f4265bc2f50d521034ade4c779aa2050c63b8cb72782355a63bc28d0d5a10345fd86f9187d26064c095e912a225644b696890c0e198c25a9368930326044df8c77143e5acc50b4981930e26244c182f52ae212742508497130131de4df86a905ea050c63b849d092e3e4450d964514213e46b1484a3142932be4eb96b313a131deab68a1b26f227424dfc9d514425a14b4745d189764b8a056c109012216bc2e880ad18ee5a4c186862505d632bc51c8a83158a0a6433186a3137d32be354828d0dd6289452a8a652d120a6433193d1279e1d2c24e95ec98ef075c6578f91160e32040a186072d66591463c8c77202e028c30c8c6f2c0e318a7c8c1d7051a2b7c5ed8beb02860bd40c2965f2d662f9c80b8be1097655cc9224caf8b5e0c3417786251f2232bc5b28b130d460a6433195a90e861d143a687a703660c1a657c2ef03ae050c63f8cb92cb65194b228ca71962405c6574c7f828605741778c7e9f23057431282ef03ae16bc354828d1f222bd4570960128ca2ba45779017277a2bb27c8c28d05de075c7c8965b2c56050c3039645272a4f3c24e9573033e06145f884c117e94e561778bf72ba65314aa695a89f2305741778bfd028631fe14c818501f656a4343945f0e8502b6af480ad1f2231fa056c1d7272a0a345b180ad196e355c0a181e105324f06b689378a72b05741748bfb15e630fc14c814327a203ec3a7868b28d117462d79561272a17444b4895712a225644b686a9061a189414c8663137f4f443a7874d0e8a1ea40db94f08ba34e54ab093c1138625cc4e381d10ba2050c4e09645137e405c0518619294a26f2a33c59d27cd4f7e50d89d11306578c4d853c182ba4e543129561278225c44c489752a7e0a64ae553c1acc207440ae962f13ad4e56af489c5130e275451081d102860a649bc849d279e5a127b5d6650f1d3d8e7b1826f1ed54c4e06f80dd18391fb62cc87eca55f0fb46935225851a307a908c6191f71463e0e8937ea27312f44f8501593fe0fa44fb4d4987d22572641c4b3262519fe17a86ab2c42346a2e8c1d90d565884b1589c68b9b12cc9f1459fad9e28ea1acc40307ee33e2084c0c701221a542d7853f0b3e4a9c18a8263039e06fc2e683590ad616fc2e8810919062a0456086a327be2ad433f969727d6090a084d4c7157e2d7c6598ce91a52050c0c2807d07e6066c95781088ba30d642b585cd0b3e09a413192a7012217443558d49202a0bac8c79139144d463e2df85bb0abe15ac29f821d0d3a0834ad79210a27329a453a8a6708121be280ac59f06b235242e6856b2ce6102487b4d498ba20d642df856b0b9a167c0638d4905ea44e462783f721ed320e1ac856b0b3e098c29f80911a9259622e8c3590b7e15ac2e686950b3e0c540e792a70122555c9ca85d105d2352462c8c83161201f4ae04d4986b215ac2cf92a701221a7410695172b5e53422e8c3590ad616fc04893950b3e43da1acc5cd0d2a167c18a81bf039e4a9c06380910d3a0d64b448d5105ea174461a8cb116ba354c0c281430c0e198c0cd96490df631e439e956b05bd174617a828d15de2fdc61c8143030a066cab984bd18250d662e686950b3e0c540df81cf04c64a9c06385d116a20bd41ac4b518d561bac51c8a83158a061425a86630e024f02375c28d081a289452a86f914c90d6635580910d3a463cac69015244a0d6416f87f523723524b108b5086b314fc2d7869d06b21baa912d6c916454056355828d081a568cade879b2d5a2bd22e8c5cd0d2a167c18a81bf039e4a9c06380910d3a57a42e882e9202a0b7c14b9225196e355c5b196d12d1d4896146840d15e6562461f5015aab63e461468be88ba3558c356828d081a) (q (ReplayFast.packedGroup 6 0xf041d98efea223004400c809ea0cf12140c84f239e460e941db91109e473c4c1cf8f229f332e945d1840117353c367cc917b1e1a0fbc67b5061a22a40961e08f26a02b004c00d809e9fab3c9c8a183ab22293ec67ed90c5057a3dda7ccd17b1e1a344a7c8c3fd179d3d4602194f89e1b45ec1fd83e71a4d3c1e0338cb09d831a6434e84791d37071424b4e8d887e3c3273ecec3073e3b02641cc831ea12eae1dd83c121511526a978bab080252ba10ac54904291c9e2c187270f41176635692c10bb138ce2a4914e9c4314fc29685729c3714b4b0e4d5783aa0514ae34d51a0de483474a4bab97620fd45d54d49877a0e8c78f4d3187d634a267dc441066933ce5458a8e911322246634ccf815e507265dccff19fa0fd46794cb7845e38ca65ad20b073e0ed47464cb3873e419a658c549042d32be80e83a9202132b61d48fd4992b32547098e1b0876388264acc95088e10f474d4c959d0610fc73e4c83887a409263ed0c5088e3dda63bc049089a4a5a623ce5520762d7e1118fda96b742cc855836d1ca92c1658290b696b314fc5a9c5270ae52d36b1e932d023a2164b3b4b4197362e941f58b9c967f39c47fa8223209928be5178cc496732ce41fd840712312ce648a83fd12852c5e7489019044641aa58ac5c323fe56e2585c3f117552c261f48cce960b39541b890aa96073d340b98ff496030f549094afd80ba016c83045fd8bfa5a82573c51d24612aee34e95fb08e2109c9304aa98d5a4afa323c2ef0c8d29ee2008a9694cf4afcad14a2fa2e6339a507cfb108763e624dfc187094652f24c0c5252af522261fa8cbc910b0514a64481786460c841be413d827a118a3e5c663030a1ea6aed86748f070c9c00a8321004e117e0a7845e8eab4c6c3aa878e8f0303f42624735831a1cd23bed39b1a591cfe21184c68e7b1cf4a6247399cea0404783418b8d56062a315c4b109c50f467c78ff50562432a1bfc69f0b1e0954b6280bb03990d66a7881af060d0afe0ed82be8277496409d87cb078a0f0488842c190360fa440b42bf819a4b3a048d2330121042614c81bb0ea64f4206aceff020239ba056c61708c5024605685bf012203540848abf12ce28dc5518a5f2626074c268830f158228dc34c86950b5e1a7454081850cc60afc53782f9062a4d2c0de81bf0fc20b7c93287f5093a125c51a42bf8cc61a8c31282990f521d349e8410981aa02b42df835926260dfc1e882c105ea042459d83ed1661042605682c10abe0d6408280d506fe04242df931307a21a8c0eb8091057e0fb40a186072856341431582f91e0e52cc8e3462b992a31fc63042c1815a03541ac85bf26260dfc1e886950b5e1a741608b3b15de2224442830f0c562c1417c8315037e0b7c3fa807723722d3a03bc2f50c46057c03b462b85ea16fc59d8885111216bcac342c1815a03541ac85bf26260dfc1e882f5015a03541ac837f0b7e4c4c1e886a303ae1a542d7869d057e050c303942b0c560be418a81bf05be0a5c3fa82c10e7e1ce43c1874b07a64f441a193b1195518ae05680d506b20dfc2df931307a21a8c0eb82bf0286181ca1584d10d3a18acb668c71188e03ec0ad8475083a028c30c94a518d918ae0eb81432c8a1a8c303942b0d321a74b2d8c7f0c5632946558cad038a107424b8981093a1df464d9219259118ae0eb81432c8a1a8c303942b2cb631fc6528cab01fa32b215fc6a303ae1a5434c81430c0e50acb228d231a4a18ac63482f9062a471c0de82970fea0afc651462b98fe328a1e8c1d70b7e2d7c694862b07a20fb468a462b82861a6434a869d05ca0ba418a8c7b037a06fc65982df052e1fd49bc849d0952125c6a643d18b7e34a426886950286075c34e83d105f20c540df8cb305be061433180fb052e1fd4183815f26f21d4c6a284a90f0626046a643d18b7e34a4268814318f6057407d8cb286ff16fc6aa8b611a560bd4268837f02860bd463e815d01f632d21bfcd2b09a22d8434a81430d3a0be418a81bf196a0b7c07d87f502be46e46a3435981aa024450c8a1b13061a8c17a81430c0e0744b22942b142228241ac93df13810d660e881430d2a1a6417c8315238e06f414b87f5195e0afe9bc849d092d035605685bf057e18ac06a835906fe100c1fb8a9486ff1a9c34a85bf0d3216bc34e83d1145e181cb2693730f021e641bf82e505d61eb418a8a27037a06fc51482df0cc61fd4339849b14691e0630380df0d4e16bcb26879b0f2e1f543bd94b92a7e0f4c51986250686289c17c86f9a762167e3fa91c687a31a9c34a86990b5e1a7498d87970ef6181c37c93db14f6037c1e8837f2c620b941758315037a06fc53f8a6705be1fd424d4359815a16fc1ac859e81ab18ac34a80ad0b7e1a642d7869d158e2aa4355964d26e603543cb837f05ca0bac3a583150f0229d206ac6ab0d2a1a642d7869d2c9a4dcc3cb837f0e96035453a82f9062a1e060de81bf150e0b7c14b87f523e6126c55d40d58d560354b26462b815a16fc048895112d625b44af86ab1a921be44ac42bf815a16fc0ec89bf0f021aac58482bf08060fdc17a962116510afe35581d90d2a02b42df81090d3216bc34e95d10f361e5c3cc873d0faa1ca43bd87ad2d660bd43039465229a0afc06f937307a60dfc1a1862b05f20c540de81bf2ae20b7c24e84a10fea12649d88b4c8c57) (ReplayFast.packedGroup 6 0x34146918cdd07fa0ffc6a1950714111dc668583fd1a951d86b0d856f0e17150c1f140c181820e6a346c68b035a06dc34091aa8c071a741ea84788b37166c25f918d02a211e409885430bfe145a2cdc013004a054229ecb39120512fe2a086350a2d021602680848823012c3b9400389a21334001438581e200a2196c6b109cd09d62228d848497162428b41f78f0e1daa0f2c03900f21dc419841b989a213340578583071504ae26884cd099e132c6a083511a4902c61369418810b02e406d40578a56015c6e140038ed61af43ba875b070a000c198407989a21334ade40579bda4a5c27e80570a4e14b425f875b065a1d9c03c8d671ab60ed4ae3803f0f76357c6b084811b4e0af46ac40798eba1e143ad876709f6146426884cb00664a640fb83b52b8e10442078103020e01e46b48d91281a363a03cc519010a01e4abd4085857a1d6c28c80330ec21eac3b286d10a7a180c15c808504460acc39581b90d1a09d43a784cf0d7a13441a581e50ece571c28c92990ed20c6434381b3036e0c1c2cd812b001602c42c0824a8b371a3434587d90e16166a301c07b2af514f60d681b70dda14f415c81788a7b1f5426786bd09a20d2c01986d10d1a1a2c15c8085044614f42cdc1e50ece571c28c9299063213f46ba86030e0e166c6c5868b0d02464a301c4f50c061fba25fc519097e00cc3d89299247a576225fcd671ab600fc91e432d8ec21e4c1968d671aca0ed422084be865b0cb42208de4865b1d843c98519065a0ed425f94f1020e36b2196c51900664a640fbcd952bb256940838dae80af37b494b81f7076a13f428c84d1099e35e402b80691b260cb43ad87610d7a1d9c3c487930696571c20a84bf1b9637246e78d871aed369e22692709b2714b40fb83b509fa10ec6c9875b0ece35dcae38d8a9b270ed4a828d929af356646bb80431af1362e21984411bca3784a248dd49b0f1134a244d798132159404d4d7783ee0ed429684d1099635e46bb91bf0eba1e1420785d31b1512fe26684cb097d35e60fb83b52aae174c6bac2bd1af107deacc85191b2a00fc94c95d92a0a1d6c3b287670e2a1af42938de31ba207dc15e8d8683ef140427f84d1099a010c0998029014a0e146ed80b9018635d46d381f7043a02626e8c4d1099e015c034834b1ba157661d995daa53310ec94c559981ee578c220843b2b320ed4ad2852d1b25566607b851909a2132caec95db2b320cc2aedc3b7073e576aaf1c0f70a3253c41db83b3076a0e7caec95db25330ccc94c8414abb713ec2938def1aea376ca068de2882b133426785e70829576601f8d958a4e14b46ca54f189a2132c20894f10659574e05c8028a52f370c296852706d214641b8836b2ba257646b18dcd1b26545401f87bb1bc2574c19a91bf086636140219296aba713e404480690a0213fc26684c909961d6c3b395c71baa0f5c15e8d85008604cc01480c1071e073468581df01351eee26684cf0876179cae987ba897f19b425f55d98a4e37a2ae9d299082957461da8de88a7314e419e55cb816602e43c655c789a213342bf8382ab7b02ac1c255af8d6a139aad4c069013d569626884cb2a0a5666a788410aaaf13442659556871315fc1c4544b8a4a512a8f3c03101b603dc8f3472783d21c9aa12c52f28495636b4a89db198a0fdc65e539783ba4e5aac5c6330d41561e310869d059607fc14253038b524c0aa42c1d700f65212a2bc0c328ad55ce0399572a2e3156c2a785169f0345c410d4f459e8a0af41598f80aae715341b14fe58c7211da7a2cf45056a3f92ab8c50309f615d2ab6c5f705454d460c2878f26a24f8a499c933126a18244a749338c1a181c49940eb802e03ac10c8158aad701ecaa545f58bf217d43504d019a06181c6805563a8b246740758282aaaf5414a78840eaa9f51742a1967700e60562aa6c545043155160e881d312b954bead29264aa43028c7dc55178d46198c3c791850ce55446331878f230a4992a7cc9d9173601ec54454f18f0e1d7aa68c5ef0bda1a82a64c2372505531e29b861ca98b01ec55a47498d5e479226ec6a7095a1834331874909b94ae607092b8a97b1a2432554b98a4e15baa57c62f0c5a145aa50c63d200d49760ef925ca93f18c4a45c35123d251d60e483e2a8d31acc94f537b83ae4dea887c081221d518e3569462a8cb0d449cc546383b610342724ea79d4e0ad475d545f80420e6a8e5d1cb21950226236807106c9021e318847680030224000808686770da4ac8804d06755076a7a856ea72b4e542bb53dfabde4f7a8a0d12722823a829f6d2e7050a172cb4e53e98d6213aa9efcbc10c1a2f629e0c01300360272036c06d06c14ef635485daa73756943385395848615142b74c7d98fa42aa9c2c5092ca54dce282967680c70274031806907c54dbe1b2806d0f194d2e028833aa693588c8e34a678d52101c533500782de4dac8dc920d200d4c5634c86910bc54c4e29385030b0e48e42b853078d5a0754a3a4f1d86463c722bcc28d0af138ce2c78e3295cf166457352e38c6a58da967c2ef2b514b2631a95f0a58318d49f652b58a3e543292cc6b1258d491631e958aa41b1534aa751f382d24fa2791c4d928c52aa655495a296b3177c5ac4f1d8a8e145a784cf1d1e460ed41de83a31e1145268918f31075645228bdd4a1066145ce0ec960ea29f))))) (q (q (q (ReplayFast.packedGroup 6 0xdd43c3418d831a00a21a7c057012610cc947800309a2132c4918921099e348c237812b1bda0ddc1c9941b069d0e4e26784cb09a2348c93c85592a322a8c5dc89fb00f6358a1bbc05708de024c1ba8433251e000c26884cb099e348c239951913f6358c0818d70869f10a421384810a2e0e4c014805104ea37920f2cdc3087611046f084811bc9024e26884cb1bda04ac0498d1f0c1a34aa04acbb90ada34a2049c4cb09a2133c69181ad2682107422e846318d2127409f8b3b1a564df46514047801e528a001c4d10996248c49084cf1a4611bc0958057008e000c20e846300860de43c340039bda015c095846f008e134426589231242133c69184c91a3e54541a7800308e611c46b781c5037e05a425f849b07264cd2001c4cf09961344691812b1a3e37b402b846f008e24841b484c926d631a41a7800301260254021804113f62a8c5dc92b704ea415c1768de50402120460e8abb1a5618143058d290ace48e46938dbb1b7235ac20281e4800737b402b812b08de13442658d1f008e0d3c2678d2326d631a4213892312420ddc0e2918d1546000c3dd84990726145c2aa8d2918ef0bbc3d5434f89a2132c49189211ac234ac2aa8dc08007133c26584d11a46347c1bb8ded00ae04ac237804726d610a42408d2b0c0a182c69485550ada403c26884cb1546347c23783691bda133c59d815118ee051482b8d7d1b0235fc001834e86ef37b426784cb09a2348c04386091a51011e26884cb124624842678d2306ee011c3c383409b8318146944787883a4b249d284730d2e18e40e2918d0a2e0e4c24d446f80ae1344265846f199a1e1c6d3cdaf280637341b78d629b3b109c6ce47878a861e1a6cec6352bf91e1e26584d108de333402b836327d6369a237c12b00ae37b426484cb08de0c9c3c3841d084e36744818cd5298636f4235835b1ac2145c1c6878d01d21a844f08dc119ce10146624dc189961abc675860519d136f6a6183dd07c60e340e48fe50a2d3676237812b0f0e107402b8d9d067236be6e1836b1b993676237812b0f0e109c20e832700ae132c1ad8daf071a0ce428b8d9d122936be3c3846f0256107402b83390f0e0d6c237846b02560c9c02b84c91b860dc46b18daf0f1a07040748dbd1b8215d46e4c2412a11370635785690d424f046b04dbd8ade4f0c2b94daf8d2a16fcb08961b048219726d6c543281636923c3c4cf09961e1a237c4cf099611bc3c3ccdd0f0e150c02b83652816369e006833d1b4b370c1b88d629b3f07140e494c1093511be095870b08de1a74244c69907aa4f7423a446f8e160d6c191812b00ae132c24481c90f1a11bc2438d610026240c48a833d08ba3676496832b1b8511be385848908de0d6c26486a10d66015c35b856e8b3757446e144898e160d6c191812b00ae132c23a86970c6a2adc3c6838d0a2e240c385805708ea04ac1c7838d0d2e2adc1918ded099612fc0098915067a0ffc4128d9d09121174496859b1add367626481dd03992ade0e383d709351c2e239847103921a741f1412b89961334919893f09a234942678d4112821c2c02b8ded1a9e367455b812b2baa51d42394ab79bda015c3859233099a132c6a78d9d156e181c6a64c75899a132c2688d250b7e586a55bc4cb246613342678d410e16015c3188475156e04fc23184cb099a338c68591b128060ffca8c8a10956f48cc26684cb0e16133c6a08631156e11d40b68ce3237231d402b8d8523e2370c1b88d6305d2010c04f82411b79367626684cb099e350469b86051a9a18c4238812b1bc210ec21f8dc30eda3612617d3cb0c6259025e5d45f0a2d1c2e919870a962b2f2c6728b1519852f2e5e58a1307fa27ba5e5c3ff0816343258ac40513bd1c2e26884cd0996349458a8ce31b261c2c26684cb099e35045e5846b09a234941ad8b1519c624fc19380571bda1e3468583fd07fe352c5088c2f0a2e1624ae88dc32362366ea01811e9b230ce46e14c2f899a132c26485f9185e353435786a0985f133426584cf1a82107c69b86051a9d1c2e26684cb162a134469280570b7e1c2cb0d4bcb8996133458a8ce309a234945e58d9107c52f2e26584cd09a2364c6924b158996133449f84d11a4a133c6a0832700ae04ac9b5939918ea30bc58a8d37084257541ee83e3039203a405e80f11fca28441cd80290436342c2028589066e352c2b58bcb040236641da8d9e962b132c26684d11a4a04ac9cc8c2f099e35049b58c751bda342c6ce8d4b080a284407483e30d3a2c5423b95192d72025c5e582011b35367626884cd099634942678d410b7e527c3048d4c9b2b1e346c9c0e91422360e1ff8d0a9adf35bc6e084471b0535be21d8d6e9b2316fc3b84d8f87ba0f7c34e8d8b839211e26bcc405122935de26784cb1a86133c26595b9141235d62028d049adf10fc6be4d6d87ba0f7c34c93449ad3124c24a869926a931de26584d1167610cc5518c77028a36fc6be83a502a201246b64d67920620941ff891498ef0ecc21d83b7073e111c6ec8d6f1b0231dc6e94d65abce0f726b0c6670cd2145a6adc5bf0f1935666d28d9d04de36b259cca09080a350a3ddc447088a37123d5c68b035a06dc34091a88f2703a41f1470b8996133467184d11a4a352c2058a1101d24f142b996110e151db6028833e882b017420a876d06951e1e26884cf0996) (ReplayFast.packedGroup 6 0x3724942412ba466133c2658d472466133c265843f1a86068403c8d33099a35040018d05080a282407484991ad2113c0954499a466132c26781a1087e12646a18d05091a24dc49c84cd1a82000c264838d07aa1fc413a853529a2145a24cc4cb099e350c6828405141216742668d41000656e41c687f11bde12f45a7448d8996133c2e38d0507fa101466e8a0906a61e4a244cd610a2e0e3424c443f800616fc29492330996133c49b89390912185c3ca854f26050dde0e095088343000c91980790996133c69983770b7e12245a78d051a8e115424e89370c021a1c0d981ad0d0219cc3f586ff27c6068450483b7077a0e94a838dc71b7e150c1254377a466133c26580791a6613346a08d051a8e000c22a849d126e24e430086870d02350c2ce84050cde28243f380e90faa04ac1c6843f2996184430994af298650141bb443f8d161a04b54864480f348cc03c84cf09962ad403c92330996133c001843f169d122626494d0887f133c26586010d0e06cc0d6868106ba351a20dcdad1b5d0e0e2a1940a80f301e40e081c901d20e0c20d91a1099a132c5088d4d087e360c671443f8c6247a220dc38300f207242198003099a132c320841b087e338c294931d23d110fe1c18079083613342658d9288374cac03c438380f207048d080790836109421f842707ba12041c686390c62132400194d1099612242948382891310cc00184870a02186a243c32500060d3c6de446f800637941d983bb1b8635c429a928e887f106c03c8425084e1c2a214ccc513c2101467344278d2e11ac55b442581d2072426486a1084a0c8c1ad83510006132c6b385291ac1109623c848d07b9106e03c81c90d3a0f6c23b434f849614d413ac275069d0e4e4cc8405179d0dde26482750d42121c1a7cdc5076a37ba095c78d02560d542df96cb069d0d7625d93470ba109d61d983b91b8d06e62e3835b07c501e600184cd099e132c13a83770d3a16fc1ae85e50be617c4385847506a20f540df91a119c6352c1fe8dd51bc236d4094841b0f161dd40dc80791b4609746b8435d8d3a57ec2e18433000656ac1a8835d072614d419f80131e390e4e00183930a52530a1bbc275000613243c683e329a20d441ad83770b32133421292c7234a2c52212c599099a132c67184159a160ff48d28d4a872713342658013120224fc6d292c701350e1629a833886ef0c940018de90a5e16245e5424b864a14bc12542758866000c26484cb04ea1e341f18325071a0d441ad834b067207941bb8de929a2145c93a81ef050e0e146d08d99072622fc1378daa8727139c2408c2f284d0e16265832b2466240a1bbc275069607941da837683cb0f8c1ad878d064a13240f284cb246624521c1c3250be2120428b84e712290dde1f18351086636421a5c529000509d6001852900060d2c2f8869d2bf6170c2e382750a2d0d56001852f0a6a04ac1a7cddb073e371a1a5c69d09121c2a13ac5bf0b86171c34e8433002607bcafc827506820d2c96391a12d7a06fcb65847707aa3c221a5c1ef0b9616fc2e380030996250c45f88d10a7a10141a8882506fa216c04b9209115a0bb41008d9684eb132c13a81bf2342245213ac5bf0d3a132c8f48915123223e4963840b102907966b086a10f1a18d41c6851682570e8c1da8dbe81271a54349948a80af1414284835b1b79000e91984cf0996000c237809306a2015c6f6860d1a8d024e0018ded0256024c02b81e508de0f741ef869d0b7e07248f48d7680af024c001846f0256015c6f684cf099609d41a5832306a20d4c49b8d331ac211742318ab7093a04fc6a38b4f069e0e3428b83550bfe52bc3038d4486ab132c267813f035a0a5c9bc8caa869f133c2658937035a1e34655869d298619349bc434b84ea000c09584cf09961c2c699834b071e53da1a5c12b00ae11bc001809306fa132c267870b127224dc231834b0cce2d3c6828d4700864e64613834f07c647e434e8d430bfe1014098933714110d3e02184cf099603a40788a090af202642b58d428697010ca6183dd07c60e3407480f10a2e156404c42758126000c237812b00ae132426784cb064e09d41be834f126e34cc212842329860f741f1838f091e12040e0933508cd09d61938093000611bc0958057099e132c1a88353126e34cc21194c30a2e0e341f0878d184e03a41a58d471a0a2d3c2bc8d4306f215ac5e294c51abe0e7c6ae4093800611bc0958057099e132c190809304ea0ddc1a88355126e34cc2128423066e00a4a61838f01da1e321bbc321099e132c1a789371a66109421183370892530c6b683e3071e0e121a7c427083a24b46de4275812611bc1b48ded09a2133c1bd83751ac6378420a8dcc8127024c6f680570256000c13a832108de0dd41ee95b907be1a741a581c923d2000c2df84cf099635d46a1434b899e132c4128a0906a2109c6de40939bda015c095800304ea024c9558d6884eb10cc1a0805104ea379424080939b0a10fc6f0400388de04ac02b84d1099e132c69189211246000c0498377069645bc1c9434b812611bc1ba84d10996015c09584cf1a4624844918003069e0da42668d610852109c28b857b1b9a358c6ea805d06961dac3ba838303720e8c6d1858b1bd110a624d81c506ea11ca1a7c09309a2132c4918921099e348c237812b00ae0d3c68f8377866e)) (q (ReplayFast.packedGroup 6 0xecc79b441b8b7211a220ac6b70aed0f662c085a487af2cac68184b519f9014e029853887ab07a405486ba870b4cf43d8435b8bce10621acc3591f1610ec7c34359888e10f486d43558a6250121a9c04d01b50d3e1138b5e840b0d3c27884ef040a09321a7d17f04ea1c34279834b8ed2093213ad44322fd092e526814315b106de17582990c4a198c0db87d12a7d06de3a0874b06b106ce14c93d1029a1cf43a741ad896a07549b4418f837e0c5208cc6130c22145a04acdf71c0a0acc6f940578a860d7a001d23300ae000c26884cf0996348c1a58b3b049604641ab818f154613442658d1f1676051404a86590ada2ee405182f11af5063e26884cd099634942678d230c0206cc0d68681083a46e46348aa3031e18449718d29038a050c9d991fd0fb212749ac418f8996134449089230a2e133c69184cd1a4a10748dc8c691ac21804340818f1a524ecc3e88741259e0a64651418f883a132431880fd038a46cc2c6849a812b13442658d1f1a52133c69186010d1606b40db86812c5a0b9404a8c69241e471a0c6c18f031904ae02095d28233132c2688057199a04ac08c838500050466265805709a233341a584cf1a4613346928003083a11548ba94032362546408c936701f9092e1a584d10996015c1258da71999092e02b834b0006092c26884cb099a34942678d231242248c1a78d1f26d631a459d86010d1606b40db8681154609d404a962d1a510d3e19b878684eb132c26884cf1a464dac6348aa3012a2cec2668d250c62021c9d281691a3e051413a86591af509d6028815084970d2c02b84d1099a132c692892312422cec1258d6106fa01d42678d2326d631a40018aa3012a09d4318868d1a5109d626884cb15462cec2678d23099a34942648477274a06fc0e48d1f028a1eac694865923663d446bd409585de0bb404a424b89a2132c2678d2326d631a42668d250c7215549d28aa31a52347c0a28c7683cb142c30e412b80ae3694a8a8dae80f34d4c3394057800614a403c869303ca57ec049824b04ea04ac34a84cb00ae0d3c29e8517071a1e3407494d908510d3e35b807883cb0d3c267824b099624dc49c8275025601e434a80031a0a07941a98d43080a0ff45048cdd01d24bc21a9c6af0c29079603c824b099e132c68281e5069e04ac49b893904ea4d5c1c68517091a350c3578617000507961a784cf0496132c49b893904ea04ac03c86950d22000c22a844b03ca0e3428b8353083633721a9c24b00f21a5426784cb06a60f8c074855116710d3e12584cf0996000c29785350b36341213ac079099a133c265824b1a8209d40498ce284eb092c03c84cd09961adc3b8424b8d7201e2095c0790d7204aa0d0c2f52cc104ae26581a1099a01e43498695000617c42678d4102560d44671850b1a160ffc50880e90f1a47fc349963908e9068600185f100f21a5434881e50342125c0de81c5049611bc13a80790d22000c2f881a1092e071434984cf099611d4682427580f21a4400185f10342125c0de84e8849713a400185f30d26133c26592e31a8e34145a78cab097a36dc14c8c7106260b7a0d0c0790006142c26581a10982116422a824b16622a640a18d848497166c00186b70fe107961ee8ab70f19068603c80030d2a1a4426491b30c3104ae6c583e280f3000c03c9233025606842f885ed03ca363c1a8824b1b3e11d2125c00309fa133426484cb1a6e184463a94d083cb000c0d085f102561324a6883d50e1506860018529034106e659081431519068609581b90496068491980790006132426581e5002624b420e84550e160d446b389031b4a5b0cad4424b864e0c941918d6483cb530c02b8dbd1ac2145c1c6878d084e1a820dcc1a1025648cc03c8003099a132426589411a6e24fc225870b06a20d6c671834b2986145c0dc86970c6250748d2824b1b2906e623a81c90f1a164435041a1825648cc00184cd0992132c0d0893f037207941a8835b07aa338ca68824b08290796095800303ca17c438541e5899a48cc26581a1128224fc09580791a6e0d2ca6183e3039206e4001870b1fca113c12582751a1506e691984cb099a068449f89410256000c1a781b91b1e0f742f894c2837348cc0d0834f03ca133403c84cb1a6e04ac00184c906a206e430885ed18ea1a820dcd23303420d3c26584cd127e2504a6181b8869f133426583551a1506e626581a12466133409583510371079691984cb099a068409586990d3606e63c68d9319c50686095923300f2000c26581a11ad235b42f8841d08d624b40dc84250f1906e600185c30a523c720d0c12b246601e400184c9099606840e383d907ae534421286970c72125c20e892d090e33f20d0c38d025648cc00184cb0372068434c85ef07c60d440f281f103de245429e8d67128e4b6445f8887097a35620f2c325000614a428b41a1825606e4192923300f2000c26484cb03ca06841a883e31d821074247892d19fa0d3c24441a18992000c09581e503720e34192923300f2132c24c843f0a2e14d40d0827519f910fe91980790996004c280843e89331324001812b03ca06e49198079099614bc1258013087f24b419e81a083cb17c424b81c50c0653420d0c12b0006132420e8497037a071430194d10d4218c4294812b07c60d440dc838d064a48cc265851703ca14f448182751b4a) (q (ReplayFast.packedGroup 6 0x198c65b45dd830a03340e983251ade252425e8d690cc63c8437b83810e9625042ee93649adf03340e99310921f246c2cc83e5121e21dc48f923311be245c33183f7196d246e1f28321064a04ec48788771ada246c1fc88df123e4ddc9e789169adb1adc8f24d6b8532225c013801510c2053c0ae814305d203ec7b748839116220c0ed93ac925f35ac25d84b5125d35ae43e84ad111535a606692d49acf053430695dc9acb03348c843e58b960c8c19280f307c9358e28884ff0c39357e31895fa9abb457c891843b22cd356e2df83dc9ab30c8c193815d02be23349d889289a9b0bec31982df037e480a2ecc4010b3a17626a5d18726c535268968ec69a8f12ec5984d458ba61d526a1c011001e06426a0d4d91f311e063c084c69a6f0774901406986f201a405049a585162692651cca3179d34a61708693253d349e5679377171134965668add036e2b2a691c3f51739340688a9157088e3e9a66ec9011e11333698f826a996f12d40ea92ec99572e045e98b9315ae0a640e884bd2d1d01a61bc806903ba57d4a81963910b25452297cf450a5d328e4cc828d16e531de2c285870d4124b6496906107763c3a63ac15d05de4eaa51fca3f051a254a638c4f928592ab62928aac98d33ee47a682b31f112f2ea9e901896eb56fc0a68a3896bf1a9c25a8f6a890f0f842434b4f876a0e8c7fe4ab7a6c659fc55b4b3987361e3258ac4fb28452b1e5dd83f7179d2aee3208300956f46741404ab5a006408421e8f4c95671084558c16910950e460768390955b00fc9878332955710349bb4aa785d22fa2551d36323392a865ba828d13392a167db844722d129f61db8039066129ee0ee811a946300e4198933b146129b626384c50902118a524c735098928c601c81052841282605580ce8f57142c3d5493f87da2ee249cd0f7076a43fa480c0e901c60e62215d04d04de41ea1abc32306ae05a423a842b0a2d1b5648086d4925b0ecc81249038b820242480c39f07563c9a36ad143076e3c7a1c8c3910f19093601c80a9019e1b5436d87690eca0934278833090a716fcb5d485181ce0a12427c0e91ab5212e31884748fe713b40e0878d0b12469231ec63d2b851f8684b82b11ef914be29790088f770d443c947ab84a6498a243c48724e51e2e2ad94ae8e17515c95d83968e07141427e856e8da70864934806b05051a7e1de90d68ce71204217462984120a12313c15d0da64b3a0f2c4fb03c901160078041008a4bca310c26f29fd135e28284fd0ae90b1e26b9324835748cc163896b158e2afc0d580e7050609140ee8a85147612d43c781850ea6046c37f80c729750b1e5639233157e1a9c0ed8a850cc60b1c3cb87990e9648643d68a3b096a06149e8819f056a19ca163d233157e06ac51d81db158e1a9c25a931b247e041456187950b324ee215fc5f7055106ae2d785cb0b822a9c5618a85158e2a7433186a507d606ac2ce86752a1e1fa213bc4fd0b5906ae56384bd1475044629a83408217042c0d5811084931004b58420f826e2af454c83eb154504dea3f947c801748cc556800b12c204dc5188ab326ee29f20d4ca31156629f430381850cc61a8c518800b12c2074c3858079019a2a5a0b1c403057d04de2018a96801728c40ee800b15622acc385813724ba54245568aaf0c0e4e2454b4137826e2acc0058ab105f229b40db8a7c826f04dc0058ab115661a8c38581a9155e1adc94f82e50c0e0c0453e866324ca1f9c3ea81630c8906a6524813714ba0a2c1078aad03524a9a107c13714ba16dc559870b146229ec98341a9949204dc52e828b00162ac42db8ab30d461c2cb4c8619060236c453e961f02c718843119007155504de0058ab115661a8c3858277048a0774428885501ce4aeca8982830c0e2a842d7869f14fa13440db961f14da188c1078aab237204dc980924082c30ad47f0400b95664f1452486b304ee09140ee8a3110a6213c3859203062a29f453682e5030a198c14c83070e9e1d2c3a287e1152e1dc455792d914ba091c1008249058e0b1433e86270c5206a40b181610fe61c0c9bc814b00151dc635294668ed7533c135473d8d6e4a7a13bcab30e1609dc0ee8a31240629f4a888ab084ef2acc13b8aaf0e7a1c2c3528a7d27ce167454b473d94621f843a5878f14f91c2e518849d096a4f3c55642778d6e4a7c1728a6d146229f43c781b705321d3c3a88ab10e8a1cb49e28a4904ee1c2c52e427784020b1416381b50d1209da385c5c101ce0a1495b92168b93039ca898283039a1724807469b81ba16dc3e1930b021d1a3611082231c9d1a2e65b90348d0f0a342db86818d5a518c20692be8c9b0bc417a8bb48c73340430695ea8c17212c42480288c070eec1dc8f128ba3174493390108ba30e941db8ffc8b8f16241cd45a58aae158c28b459b8b363be477f839f1df9166e8e990e5074a438a29ec5090a0215ba212c3b5084914e6247968c8a5f07d47a290d105623e72279c527099616b2274d0e721fa10f47c744cfa4460ef41da8f0e899b13346a4914307623c9a266d1551e660e948a544cb8a0613ec2b844c98a0e13fc2b844998a1214042b8448f8a1e14042d6448d8a1a13fc2d644898a0613ec2b74487a372461a237d36b241a4912234c63305bd10fe295854306ea15d2214c51f286e4ad2213c6af0bc5109619487cf076e) (ReplayFast.packedGroup 6 0xd3c0118321002a0c8c192890b0bd6241c246828b0b3a40a489f8e9f2752149402e91e68bd7242c1929233109e21cc48288fd26ee23722eec3a707823c7a28ac8170a0f138c47d410989fe00543b9821d0212138c1a7832504c6095c13285070bba040478f8edd1e6615fc1d4851d0a2a54a22eece8b1bfe392474f857f075200e428e83310a2b1d6c3af87690f6650c43d0450789c60c942838e8b1bfe392474f83a90072508428e94948a0f0c84192803300ba020c36786d70a0e4ea479994212115141e01980830da21d9428e922d2a520f0c78f410986460c9489884e3102e141c89f826702123c62283c323064a44c41d488fa89c70c8c1909590899314742bf83a90b4112ee11a8218869f0d3c7ed84bb004e495225dc81706420c8c5ad8f77108e050c439434f869e4284288802705560a9c84a434f902e3954190832316b60d3c25d909505f2232414c88dc8977144401382f905510d3e00e84ff0a0e228c25d8fdb069e08bc81d90a12506514c32c83e587ca425225dc4ff002a1dca1f2c2b321890f3ea96821f2c950d1e292917e861742ac4c08fda840f14742d091c30f61073e29d820683530c841938165a516449c7dc843d22c104261d588fa815b02b40ee801d0a0e04249e192030432544c12e924082130054013814f0a220a9c1f284ff06420c8c193861702ca2494449894f11e6217c185818503a2050c08488d505324dfc174815d1f06127423281a882130f94492851109fe185c00a8323064e4ec48d1893b0ee604240af8f4724f606a6268851109fe185c19289331f4a0f3c9a641658a2213fc30b8015004e053c0b281a910fa529441b41a99266144427f861706460c9c0d488f711ca210c351814d05ea0744a1588ed2762239a0d4c511004e0a9c0d481cf124621820e7c18503a2050c7c58299119a236433186a31acd06a60c2830b0a22009c15383e504da13fc00a8323064a0c9c9d891a30ee63d1c0d482f503a2050c7d28d89039e249c49e83cf2c75073e0a181d105ea061433186a31ace50ac49441a9864214bc1918f470a2213fc28683170a0e0c941938861109a06a442b84bb029a0d6464183472a2e3ecc7d285eb0a4a1c9a0b2c51109fe185c00a8027029e49ea084c2f105ea22c2056c10902ca073c264888f07ca21ec1fc85110586009c15480ad10ca0a3c173909f10ca13fc00a8773004e141c41b926f029e01ec904954a815b073c264888f0a22009c27f8321002a0c9c27182e505fe224c41b814f0c4a1aa40eb815d2c0202b443e44e3839e132444783e510f60fe4953888b0d5a4a9c445883702ba585499c88930ada21ca264c2c3039e0f9491984c910f6222c43283f7106e58542b4889289930074283821d043205640e0950909fe00543b98511004e0aa40e7883724de0c040a7807b0cb2552a176c1d700f652d20e1c6a905d905960848165038511e6370879d09c50bb606f83f90b6a0a3c958416582ca20da0cfc2d5043105964378511004e0a9c4358d4d112621ac19183272762225c17a849d0cc61a8c30392650fce1f548a688808213070c0e7849d07ca1444013801506460c9c0e9810902ca0a9c0a782ed0992232c46284d101be050c18581850cc6067c37b86ff0d921fac0ad815f24ca233c46a863108f113262888027054e074c1f284ff06460c9c9d891a31a9a49bc30b84c900f649dc453889f11560bd426880df061606140a1963a899313fc00a8773004e053c28882a72a950bb628884ff002a23648d18d4d24de22d43b986172ad50b0606392d482cb04240e783e5004e144416182a902ca249c47b84d11ad505960ae81d3093a0c94193816511c6134406f814305d20b040c0818711d2126c32f82ed0346033446f42ed8df61bfc37687eb02ea499403e807b11e623742b6889e858305741868705271505960e9849d26fd04260e783e50212037c4264109839e1274084883f234649bc421818510c2198c0e98511004e13fc00a82a7029e1dcc6a6885f0c2e1a8c303954b00f204043f08fe082130f940b28109030a210a0b2c4d11099042618681d310c2210c084851109fe14342838323064e056c0b2847310ad073e0e79233104d073e4028833039e4ddc40841cf87ca0b020e5c1852715070e2ee81c3105e072c40091a310120bdc1918327276220840af9233104e1aac0138321002a201493e845f1039072e41981c3105e20340db88108387073c2e085110a1a070c17682ff0a2a05640e381cb26ca19ac91c42ed839e070c00e85072a1207040ac85690431070e35b85c10a2214343199203037a070c9b2866b0d41073e0e7880d099218cc17d86b30cba1e0c6b141cf9056073c4008809279e209c0ae82ed0d5a2004402927d0f0620720e7c4c910560f9440d93c32c12073c0de8801104e4d9440286ad07ea208c0c384a302864002264c94907ca206c4158321064620bc26491a3101a4f3c413837d00ea43ac4004949a9c620ac1f2881b10260fc41918d5f10420d1440293cf226a209c25a8832924706dc41f491b85ea4f62487c3a922891776011801501b61772476c8c5108623ccb3088f691071aa4a4245dd9236243c2cc83e5091a1704919892304be177494a8897038e4d9444145dd83a60f9449185dd11ee23b49d68d6f11d206049b2492388060fb449145dd87ca177449189271283)))) (q (q (ReplayFast.packedGroup 6 0x14a432a91b329a21dce2c985168a6f17cc29b9481054600441048772802b00543c547ab802a1eaa2d2c0150b49046600a81188257005409548a9802a35823c3c0150f0d12fe00a84be831b00540c648a7802a52ba451c01522e1227e00a9302853f005414f4899802a530a44bc01529c9224e00a94de8c3f005430f488f802a4f4a445c01527c1220600a926090fb0054980487b802a4a0243bc01524c521ce00a919a90df00548c5486b802a4632433c015230100a600a80288a2f005428b45f99d4e3b22241c5f9090610c2432c0152366164c08c48618cda168a3dac27b04d505860b08fce8c1f50e43da860e90bf07cc0f681ef10be3f24158904490bf07cc0f681ef057a54aa42bc1f303da07bcabf8f3a90ab0ec41e19052909b19e40f681ef04020b9c7e0484785ce0bc441e482f83aa20ba421c5051b3920fe01f944a907745d4ac648178a26205a1a3c03f068d18a62e086288723170c1c8483780063772419c01504da19e4946482f8d4e4cba415c2f52c55209e175954090470754ae0482185d2569a40ec3291969206e7868a2e902f18dcb48481383a25622408c4032b89203695d9566901313847de8fd10452388a402c5130a02196430b480181d21e323c1c56b01351d9e27684c48df707cc0f786fa8e0b06146b346fb85f6008a37bc2291f891b5e13f86d58d2a070418a46d19fd23fc41568f488703198c252838125e91b3e1f58405103119e633c86c9abe607bc0f887a30a735af429c46bb828601ec0bd46799186219c41d81d10cf222dc45c86c926fd19e635d82fb1182230c35186791172198c17281f303de18f445e8623107654fc3e987ad0ce216640af968d10ce031cad946bb83e607bc0c7c2dd05b61a4c0c7417583ae01ec0ba467990ce230c01280130cf220ec0a786ba8d93127425a93cf117d1aee45c81f303da07bc35d82fb05fe22dc44c829902863d047ab821f1edd1aee0f981ef004622dc174829902863dfa33cc607118119de33c867b0ced1a360e891af27a11a2e17f80a08cbf345467c83f51a59184e2a282392045182e05c92fc8bd733ac59084a919c517760b98e548a2b10141f5895e8a23149c2d6450d802a184430993e08a0f148419944ff8d5a0cba270c68d0d15117e31982e0870f3ce4792911307623c5219ac143137d0cbe0ec951e864f02441ee4325a5361382191cf3d1ed20acc7b6432185ce595217ed099213a0ea48514275819a4e3a0d4c6330cb9055e111821f1c9902b6116821f1c69009e013822b044a3f12013cfdb044240ea011c63305b90076290851b2249005600e84ff002a1dcc00e823f015900760ab802306d202b400e80150646026c04f80f7043a06a413a900d0a4a00fc1a387130db21d8c01382fd1e31009e19383232276009c899839f066a10cc21e916d1f3d09d6056801500460da400e809f047208740ab836b064242dc793906b2032018429d8525007e09d413796b48643008c0ab836b035202b400a8369003a027c11c809b01ee00e41d580ab216e41ac80c80cf27f2512a17ec3ab141106a60ab802306460c94898836b2285055e0d48433070e055a0d4c321200606a417e832f224e0ac49fd8f96865f0c8417e82b320050bf61909003219e0bf489382bd065d0bf619081a908be3e5c801802306d202b42888027003a13fc00a82a929660adc87382fd013d117e0138321064a1164a4b916d1e12244a1d7c52528f106a60118321064606a4801900d06d640620d4c1a90046009c1908015064a0c9c1d7910d223a11f4283845f064a0c9c4959365092624d40de869109d624ba283c327064244740138015086610e40aa8f96875f02b400a8369003a027c10e8027064e149401f917f0e261d8c1d78335086610d422181511f5d0ebe19283a70766450a0d4c02306420c8c891913d06d6454a0abc51109fe10cc30e81a88047009c1908015064e0ebc283802282131b547ea910d074a3c3a011c3af021202b40138023002a055c0d488ff10fa143406380db012e21544548d5902860bc449a84bd25f114361908325062e3c2427f850d098e57242d644e39272439a1d7c51109fe185c056801d002a0ebc04d856d24dd0ebe3598659253d0c5e8a485dd221a0ebc7874109862e138c08489170c0221dc48f81ad0cc6237a084c4e310ee02b42888027003a13fc0118321002a042430b92590c1649bc0a1821d13023e5a271c0270642005419384e30a0f053c23144e3804e005448981570351105e87382ab219d0d268e490ca865f0c8400a90cf293a3e5a18bc3212006009c00a8507062e3f3412e8fdb064a404c76280ab0642400c1a484e3065e1d9436d8bcb019d0d260138321002a0c9c219815715690c5e2718323201a0c9c810832520260c848018511004e0c5c0f480af0b060a9c7f58515069210cc55a8387804e00540a8434982520cbc3ad87670f121aec1c38349082d14561909003004e0054283c03d029e3d32271c32520260c8480183a9075640a41348ec4815b205c0568506891b05cc7cb434f8062147ca1b917e8213009c00a814e815b0c841919591102e042440985eb015a0c8440b8907121612342ce912482130c840568e7f069e008c00a80f70202036c78740ad902e009c011801509c614540568813108e21cc06d814f019a50a2056c515102e138c05688bb0212) (ReplayFast.packedGroup 6 0x52e0a58d308df710345dc46e78a0a13f42b946df8a761c1a36ec4fd0ae11b3e11e81fc8d8b19d40f446c1878626020f4c23728c1060e05481e900b6060a268c4d12936379a0c1c1830c4119d6006935c8b9b14b411a92348977151425d4539844e50ba287c54306cd0d3e116834e829f010c0a744e78a8a15ca1c4c10307090d6e1c4800906b5078e0f18d1e89ab27dc25089ee89a7057c19744d189a2134c26a84e11a2e342c2548b3089c3136459b84a1165d136625184b51a21134626884d91bad1346a3784d089b30e846ef44d189aa13649108deb078a35ca191c55f10f6178c2a9889e8537003c8fa41e387ee0fe469c41cf80824cc20a5c4db0ef9050635b85f4813b14fc29583752d3a0d8c97194ac813714b445f405f8a521964a59401b8d6e4692001c1e30136000c29c85bf00be006c00985e301320a6c0e7809d0282201c0818269029505060a081f3004a07b400982231fc23f3c15a814f1e7d0a6e00d80130136026402f81f3004a07b40f784d1029e435408388070ffe200c113822d02863cea0f1c6b70a71026e29c8569013503261e290ae8137143c27383230a72006c009856b0136138431284d101921ffc4228c732466216a064c5390ad6017c012801303c601f40a78871019231fc46d41e383c60a6a268c05f03e600940f6801309a11386009801b0136017c0f9802503da217441684e112110a6e29c801b00260a6a287c5390036004c17c829a89cf14e402f81f3004a006c0f68013101620f42b5809b118e138603e84d1829e552a191c5390036004c172829b8f06594213ac2bd1efd09ce318865c83c70be44058831036e203a0e7c1f303da424c85e82b31fad052e0f981ed1d723b7c1598eee828307cc0f681ef028102760f981ed0295018e8528fd10566423a02fc6790a26140402f8063013a0a341448273115d027633c85130a0220a41458273100d018e28985010c2e027402f80630df6202c3ff8803101e20c4065c1d12cd1027602f80630cf2076c14481cf0ad21bec44d883910c62274b3488b280c7000c03186790a2614044128289115a15a430b405f80be144c04e8569019502760e7805f013a201c00d80130df6226c04c883905d2078c32c88a100fa393a04ec01b03da07bc00981e3117a027437d865909c2211c7e841e38ace073a02fc27500be19e428981f30a0207bc30b829b100a008c0f188d31016235c2db80dd0d4a176c3e386e305da20f214dc8070cf222bc45988a50af2218a13ac5010a2609ce30b856d0a02144c30b801b00260bfc04d9650848f1ab42ed405fa466017a031c5130042143c2df86b5039e4694a2284e7279613040e08b3880bf017c0318569039d018e03188291286100c48c406380c610346bc4063904a100440a405f83e607bc02f80630932196432782dd03c6234c405840d11a1078e33c81ef267d018e4578807081a22b202fc00303da07bc00985bf039e159c32c806300be202440384091141073e28980cb8a02185a02fc8ad000616fc28981ef00261adc8d29247100a1bec2b388d100c61384426400380be000c91980ca8297388c9288e4c828340cc7de82b3207d032e065890d07ee2452065c3ed08062482056c1d3097a35a2001c8031062050441486790a2607cc01281ed0a0207bc0f88013000615a441686170ffe053c303814301923d941914003906219e440c85b900be000c40781f303de02b4405863d0df6032c40f882d0fa2188cae740ad900e19e40f9801b03da07bc0098201053240cc7df80990159050602f86cf102a0fe4486410d896609d202fc05f0b9e14e2065c1f303de18f437d881f0ffe20b431182f52a7d03260f981ed028601de7be8f6f05663cfa02fd2330296017c03b88eb0cf203740ed886d11c223d42dc84b5263653ac3cb87990e521dec90c93230282073c44e828927224ae406480cb0219073e2b488f12cd62102086c7fb0cf2078c03086c50e3a1c949268273051222740e7856911e258544204077901e017e919824700ee052c010801300be23742cc810d0dbe1b8490c87ad0f3a0a6c44a88750cc61a9c25886748537061498d85cd123904360ed867901ba043c086829b0d8203349bb891c853701d40f681ef2429017e03b92331242221c3fe894700be033448a4077829648cc33c830f03e6078c0f7829b05121b0426889210ffa22b42dc8569128a216c4a381b700ee234431e89368d8319e418781f303c607bc43c87f910c616e42b48895112220d40db807710d218f443f44d18cf20a6c144814b030a4ddc4598569129a1aac0b1891c853748cc123c803104a4ddc418414b911a48cc4a1894b26ee23ba02fc18503a6134433c80dd061e078c08686e70dba1b7c394874b0ef6486413992b927a24c8c96a819b048e017c14d84a9097a052c36087752811237606d968c91b314a430e48d580e2536a467c5610aaa145a466c6ad25bd232e07880288e0b198c38248c9a41a0f84ab948c587f25542461c5890a62150c1ba833d001a003c1b2839b097e22a48de835491830ed44c048bf847a48d230dc52908a617c432c861a824f049c20c48bd8a1214042ba48bb9d3e44941b89154917341ac71d837120b122de097814e916b1a942ce93869163130427581bf01f9176625885d89157075c03e92bd27790556028813308a205523c5c54503de)) (q (ReplayFast.packedGroup 6 0x1dd685b90b306d642aa361c7750d8635da6c2cd7f2141360e74e9027045a430265accb51c7a087c7164c47879e311a013c027117d360684c836b213535fe738822d1fe92ee62f9887a82a3010c8888150844308bc1108e3a9743538490693cd06bd2e7e2588d80885b10b40b24b7390de00a40e6813905c517462e88d7f1d7d2db65d48b6d16f62e745c48ba317421a9c2dc95428fff29145d48b7b17462e7c0ae9486890b119c2318485098905c63ff817088372e045b98bc517720f9c20d4615902a18526c0c4bd15ad35fe2e88e7c9afb453c87c83b71e0535e62e08f069aef3f5c81c8221213d35d6aaa90189ae739241b8907e996732cc82d481d903a3a026b8cfc5201a02bc80941f7a07642cc85a9499079a07da6b7d0550752418a35fc1dd254102be2c180af079a1afca4c4d6b87323c226b4c517120a17dcb1f4d6796fa2ec452388411769358e52882f517b1358666486071995120e24184629abf150431f4d1186e248b22f5c4e10bd529be0db8a6e90e72a7c53c81b714d50e7e43983b7073e3b9246dc2df1a221a4c34e918890cf045443344138826236c15c8fac9ab3075c4c14d439a860abc15d8f849a873eb415690d89a6317dc4514d23abfa07243c64d11920a0b7a67cd1c104850afe15f889c99c707242d3828499b3072494a4cd392de01f456749219242278265bc90505c531ee1318242954f0ba463d4a85950a0bd45534a85950a298a2cbc5970a2d203e4078242996b08b41138fc686af53ec1ab91f28e7f1cfc2624c83811a4bea63bd2832799192e354864a90cf044c38e886695cf14842928ae7205d31ce29488150c2d31a623181650015068e90d81a2901f15144074bcb902a17d42314b758266477a463c5f1118d2d3613d824296731a7434a865c965f150c7f24b03a1ce43dc1b88e708917122c6a14a8585d6294a517c815248d283e4c682e912a528268e392e6924f32344938c5493f35acc54d4821830a20824dfcac515862a0c0db8a70929f08c41128e3a923f119c2498165123d084e42d8212929b2414350494b80d608624a4ca4702862b424a3cffb1fc60ad47a14945896a52224a1c27905c524f65688755171524ee16a86a092730a8444e49378886211249ac845088e44aa1acc465140214bc7a5884505620d62499c14f113924ae675892b19e124be54982e918b524ae549961518b52276634889d253a40aa494c4471e69249e0db8ce8924b1a9c1974923952629dc0db8a68924325dc4f3895b2d66279248fcb1d19b2335496d8cd2923b281c50289bd036e27322fcc89d0bf2552a48cc9f907ea28020b9c1731d3d245e92f8dfe922722a4b27490d8c1a3ee221ec43d088e3cba485cead1d6e10ec75849099f363e8a483cead1d6a0ea475749058c7618dc28b48fda43e23f247fc5910d4123f6201954891f745cca9948f7950a449247ac58b0a2d23ce0808ec48bf304042fc48f1ab7e2dd400548efa33a3c220cfc54b033d05ce0b98fb685b317dc16c88250a2d23b611b91628827236c7a441f783ee104a0b8c171039923ae08389908fc34e642a44661902a145a0c3c131005101e60c3866100f105863f0816091d323a40a4814d12a123a64b0814312f9117ea4082a302ce117a473c2b705763f8227bc8a909ed125e0c6849691cb51a439e857691c722a424948e1856e0aec81548df8d261a742f148dd8322073246dc2b70576407a46ac2b72031117e22f82e10a8215ba468d0c51fb60acc84a47e1857a1f82278c8d109e2235246bd1dd10c1106627a857b083211ec1ce48d1820a00dcabb88d091ab0414055943511a1234e435847291a300dc50448c78c6257f2461c57f0851230608c80ce86b742cc81d853b06b522fe8508ff5043e4132459d019115f455c15990d68eeb3fc484f821f20951c26b2b90b68d8708941158fc289ef16441ce447d9fb63ddc158909486b7430c85f90b52076430486281e70a3615fc18e847d0bce1c2427b87750d860d6a452c6b7100d227663482bd11370ac48704895912a0adc1558f84912b3e3415890c891230ac415b90ca911b41cc813821f2181221eb3c83f308122ee243fc371045a230243cc527280921ce77190a9074a429a438d4f327e6047a436d4ab0a62366a434cb4d2b212196432886913222e8c3c98d2290d3101c1f889990f262ee2432cba5179e266c1f787931775210e1af88432905218e26080fd0d2613aa42ec5252b3d216e037806b03990e2601983b7071121362909292908f010c0044845908a211c7d984411f29211e21a84371f3921165078fba90831aacace91a718e902fe05f81cc907b0bdc32441ad8cc606b21cbc399072e164424b483984f65a9a404c115022600223b9cd4d101217dc3b944d1960638aa0a0c4d1028120d626888d4839f13440e7478b89a21e2a418c4d1118520b6268886490531344ab6482589a231da15fc4d1057d172626885c8903f1344a66481989a259ea2fac4d10be9205626894d0901f13447c0480b89a24c4a404c4d12b15201e26894f48bef13442fb480389a24cca3ffc4d124551ff62688f4e8ff7134491c47f989a246ca3c1c4d123791df626888728e3b13448cc46a189a21a820e6c4d10399191e0c2866300f105160a28646819f229c32e400989a2467a002c009000a033a270d3a709c1019e033823925d5) (q (ReplayFast.packedGroup 6 0x1534406442d886610b249ac789288d19463288825023122fe17d969e89e30e9427848438a0a210a1c4c371071105160e881448a73016c29c450d8d921432103c3c3040d06ce30681b289b312cc26c48b5894a22d23d5c4fb0f551fce2dd87f2911712f49a848778d92222a42fc6c910ed215e0ea91ce8903217c42b438386f20e0a217c481089213ec1cd801f09fa10ba1aec1d106b90e1601983848c4f0fec95642078b02081a186c30d0c4d202e35492c290070bc4aaf47f38d6a1fca393c6a32b6917ee18e87268b0b1614405424d820a09322cdd501176114ce49b88bf1269011600d8933003602842b380450a66166a057d0b320f242dc85a80af2075166e35b859b008a006c05083110602200c2d4801b000616ac48285df0aa21e0c639889f0bf62272524cee9216e0e9485a4803829e04bc4014477895611dc5a2459ba7e6011412f86b7062a070494a82652466006c05085670b5616a414d80750006177c2a8837900ce35a48fc839914920b6c2cd841b2ac2100c7ea4211a38e0844afb44cf899e449479983b722a929260138d66808b533c0224937a0fe443482c9109015e445249acfcd1ae240622cbc01b0006165a04cd125222a0ee489140458f2a16ec6b6801b008a0264447c01704aa223a45fc02713011c2645f87089267010448fd411013122f615e90c4915b006c050488fa82209aa3b5d0b11fa60af47b9441388264f9235fcd81213d10e64568bb0803748cc00d439f91521e0a16dc59b073e1b0a032cccb19922c6454493ef1985006e21c82db04d2223c16d801b189e019412e92d90ed658f446f85510d7e0b8a437c22d1d211dae0ee806505b6097496c80d701b2006c62788bd10de1dac27c801b189e019446f965c914b0b7cb13886e911f0b6c089811501ae036400d8c4f00ca09a412e826311be4b64a9c80672bea0b8c5b9855d02ce144c8ef86171139207649a8cc485b70b6c08f476b98ee15d216dc76b0b5616a4b1c801b00ca490416d806703da32da16dc76b0b5616a4b1c801b00ca490403382db05c62414012880512651dae62780652c72006c46f82e31af21e5221ccd3700c9006e0328d3700350cee21c893722410a7e14f833b1966089c40e429fa41635441138d6e803732d400d829e8e7b1cf477692d11dcd1cf639e90a9078642ea39ec3bd076e42ba232c22b1ca90e8e737822d1fe10a7e14f873c86772d3c1d1822d043e38e214fc7f500be07743b580d9293a320c03280d7018e32d40f99315023a1e5445280e5111e16ecb3f829f149214ac2ae84651b120cec48f4c8380ca0b3416880d703e603644378c4f022a044c5b981cd1906135cabe476b8ed61cf2438c017042d1dae65a8065059a4a2435b81dd023e21c43b54d318d5e07cc2ef8d30996b09a465a4d8b8bbe17842a28d68999b3fc455690e4996b07cc62785df0bc217dc08f889f0aa2444440f4c4f80ca0be439e42db8b5616a4033963905b60b840f9890480cb019439e470989c6362a1ddcd7d0e120eec77c4abf8bea11d2439c873153929be55f8a8114de2b025b6c47716c212dc5a2493da09a42841138e70925b35bc8374927a39a4a0a456c93d176d2236a2a932723a921c6b1c837f0bc51746357865c873f1744115839e90d317cca634735a13e42641db8ee08e1335f487444b99992321466581b7189911de25c84bd1a75106e5c08bd317a206dc5c943a196da2c920fbc2a125820a8a032c0650ad609041d094f30aa615a491981f703ba21a404f43a19b22019211dd1f1113905464968f3122a60edc891409f924e33aa032c06502a248cc0fb825d04c64b64934809f188e22b204fc15100ca0c04357823b234a159ca7980d901ae48cc0fb84270d3259fc0ee91f71b12223cac88735164217ac23b406586021abc11d91a502a2159ca7986590ca6036406b923303ee184ca8a81150226405404f9289276a178c032967f039a098c0048485098e106c3ba83a11a2e33f49658b30883733ac59092cb19a90e86802841b0e12087c44683a120c9213e45485fe847709a40a8c11f0602159c0a886132a764a24a67826b2d4e08ea0a8c3010d5e48cc0fb85a90b56159c2a786530cb2177c08f884f10e254ec80a86a10732228c45485f5098a11740a88165062e33f223bcceb151a31548c78c8c842b21ac23a41f7996a08546c982690482097496c856b05ca08dc35b81dd234a11dc2b591a529e6035c06380f700ae07dc66685e283ef136c2e795b71d0a178c62780912cfe363c0fb4477ac7a237c6c484768b2f21ec2cb4d93842a3646120811e999b024485b4cb585fe08525b6cb0d164e06dc57c4939964a33c49bb8c90926b332c64293771631228659a8d1d26ee327a280ccb51cae40f41118fdc895b44ac49a911f108912ae26d84ab0959120e2418466842b085418044af86fe09aa256c3d7095a12bc59b423b8ff6533c66642158ace213c10a81ef0a0207b480a9385023e46c4ac88c47114108562b3884f09b60b9411d811f01b221c42ad854f1272170410a887b23ee098c4479677258256446238b6c92731abc11d811f04d2178a11dc5672222156c32c823b029e24e26c7c3e92d6d213e357884f0b7e46942c491890a9e194c3c193052a764054454839a9b1743dc87790e71fea0dac4c04d89a8ba545497d4161827e05826bbc5c10429) (ReplayFast.packedGroup 6 0x1bde4a786f69b7f08ac1188e289b7b012c91b4dbb9cde089c8254db9a13239ac113904687ef41347388ff50442147c1fb87de91af147c46b917e9b6f4dbc02b493faa0224fc4cc4db5a1ce39c487f8f01040e41ea6d8d0e713023fd26d7c53123e1216e00c885a910b14c44424dad8a6a22149e74dab88b224526d3ca9b1b4b25741fc8a949b4714ac1a04da18b2619aa499c93321912e760f8882c87ef2e741fb8ba298ef0e4c63b482d905a24526c2d54d04411bde8508e55045240ea2eed0a10bba3dda232cd8508ca361411886f69b3f0f8c07892ea9b3b3f5c729822f213d035692b80d5213d08861108b3e9afb14ac8b14d2b8b9634aa6b8cb9b1a7726442018ba29a5f18c41b24d2b81e60a1a246c48d1cfd1e06231846708d61e02369c5450da5347e026833e98d7005c00c90671069216e00b819110b52e9e48282dc952358fc9344a73919e29a62c785930ff1293e906837c838701ec0eb81c290f321e452782eb148121e617a887893ff0aac15c90e0926743ec1598ff08def39541178fda8443088437b491f90b64baa48ac655102a2362442c45506710b9e44282e705e229a2488c91105e20bcc548454ba372461c23884730a96403a232c4651c5524466b88ba691bb150c2b94885948a0ba45bd4849855e3f3a37bc6f71c55211e09a82a690130aa41528ab08f9f0bc417988dc87770eec6be90e48e3b22641ee452fa1ba3ed41589026884b1f3c212852e8c071014957452f8c0644a41de8f108a13209428844859a5e121450d83f91a5512161fa840d13fd12060ae8c6a88fb5aac801429b87d6347a0f7c5f5119d073e0a681491459023635686a51a7500a62e596ba804f009c01480a100822024046417187f63e42046c02704c600a405088e50052028400d808d0dce009c02094912222196437d8a72811b00a40508045803615da014c0270052000c42380290006009c022849924b2044c08a826903e600940f681ef06f6023437d94690cb205c426381cf21aa19e40f981ed03e21204297826f076a0ecc84641cf9092244448a888510e905c62338463090a131420e8170811b1264001850908fa4824a344029804e24cc08a8029008a36749484029804e01040148115123d00a6013829b0082073c6cf871d011a50440144d9f804e073c0208933011a04d491b889c8537035c14d408d811a21f26cec6550cb20c520e7c1c70226073a423c113022a211a243c4872419366e27c90709b330a9cb23881e9a5f287c6a983f71a5d24ce4998026908b2b941458b32895b430c85583b5216d0cee2568845088a0cea6cac64d148d364e5258909144535c617a8a44970b1fd444e490994864ddc5284907920e24241d883c31f252a2e5be8bb715a206cc5c54a7385522272339d4fd0a1619ca23ec1ed03e601da09cc5f308f904d609c8135039924de15e8fda873723fc1cd48dd85ce29ca43cc2f105d22e12309cf71214a0ad48474591862223721e0c613214103261e08ee3019242b21e0c591077e0f047764591a18e0f0c7754027926e009c43c829b299e01a4545458d8b1a16443fd84ca9aa323a414788f095172a2c6b3826a829f053c80c4879808a21e40134cf59672587251fca3f149918762f9861c99e71a7434a8fe72c21330e661950496173f447b882b1211d2a2e135859525e52926b23881491ff163447f4937804e29ec49b92dd09f6240249bc0272c72540c0ee885914f6038c8ce945904d5239e3618cf4917f3e645d9840717610fbeb3f8d7082f733cc5458aa507de2af201ec14302f500d601a803d00723aaa444cb0b17651fc654d86d59a26346cb148b328d87487c4f983f719ed0e4e1c984030802266a309c8e71e7e0ae47be458587be1b541ee42db9e1a22220f2c1e50fe102be52480ae804f0b6c01394cf0b0a49043598a7b28d2019c071865304d65a9c6a84585804e0b6c022852728d216142d642dba59a011401384cb248229ec07184f325e5053e4c09114827b04c409e4027a7e648cc9668d93126e011430982db1e1209ac122814f0df60a8444e86590d86009c63b437f87be0f749cc81c103920dfa37dc6b30c6622fa299c73f08c50b6e02292cd00d202846c985610c2636542998d9705b61bec7ea4d978b0a1442299c045259a028403486130a653656b6583dc8a670da4288858b0b0a14ca309cd93259a24dc03386131b2a1ed4359881f1a99365605086131b26000c31986b305f63534328865d0be6233a6c9c0450dba24dc0a792a3008a4b3449b86dd054e22726c8c2f10015195e4ae8a9b081a2a62328c6331049058632b865080ef058403b4d8fa16e430c1de8ee890ab21547674d8989662c9a5ddc3fd07ce2eea6c0cd690a2135e626393a1098935c63ac86a09a97352c9cc4d6fa4d60592361c6c3087135a628184fb0ae5359e9cc919c9aa31a84428931e99eb27c467a83f91a25330e8eb948c9113222466246dd8a0a1b72550c43522c1231655088c496d30a345b44cb5996a0a2c14789b6996b287c1448c3c99672cf44c283f716b92b1e56d8bd117b21d545cb4aa195420a2c14789b4954330ec1448a1c918b2a845ea46fbaab22b1caac88c50df5320e44c83e2806b3b8c01a8f7298ef2ecc4c9840d1761313e144828f18292dce5998b2907ea2cc25a7d38d0c3d09de2858276926f0044936454da41a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdb486948e786c25062284c50911ce0bfc28483691ab936d611b84e6996b32d45bb8bd7051a267a5d0c63d17412cbe4c6898f036e267a473c369165d10c622e8d2708610d8695d88e681df4fb407780f306c1239e473957309f25592284d2330a11365674182b31cb9354e7f0903f044639626a7c2271c252c2658490268a1309a408f8508894f345c2538d4e8a13354c2844cd1a6da3932284c509047a365a284cd971aba0df4189823705f2534c668850906a2180a6afd02b1302449a1bfd41f06fd357624485108a1309dc6af85089aa7196c32985089a4f50cc233443b9d4210ec74c4cd1a0d640647488cd122293496975800d246d2a8e551941e959b349456d493985462272495cba91a4e2e8a3c0cadd159a2e7c3b8409f92560e8404f87812d6624e2479c8f31c55351e419827e992b0a3c64a4d2f83aa1392507ca0f22ee101420089e09a3f239c9064b6996d22e0a688cc611a2a326c0db8d16996342e479481011d253256578828915b13006147828918692ee6914828497572ab4b554b099f6a0af48b3443d992a040421e4161891e058240dd34323410b6e40d82db08022c220f2d0ab155a3f6a0b0c27718e205840f24b3fa5ce46e4a0c40f187be0f740788cb091fb040476448e7a57655cc42f937304fd180e47388fd0c050ece1d992d321710ece5d58ee307663b9a0b0c161248d2cee0558384965f21acac849fb840226c2301c60313f60facaa44abf943610146a948cb896a2882076c0ed119501ae03583e295432ab488a4a0fa9b245f4663498b87c603b42e347cd87ea25ea283c5070a421f32435c52711b917ee1fe83ff13350316062886a88ef14ec2fd44418032514a21bcd5d08ee110421b44779542449a1ebc47707ad042e066810a929f0a8cb238828921732cc4c183f9167503062c480c0886f10dc88e43178b8e130c18b45a1929e168224dc8a9093510f6485843d1d1a3c52497d0e5087643d2493c993122f0fec2048bb0922312ac6a38d1690f300649fb40bfa14642647e886c11dc102ee05d80be891b04c440f405780ae0d9400b80f10b8e1e32216ce711772439a0acd2a702b103d600c80f502690cfe5c082e914950a463178d2e82b30564357833f0c660a4432e433f82b20a442b3855b0ad21abc00d833f05ce12342ef8879085a283c414826507ee01f40838d9290f305642b48567067e2c14173442d844248d421642918a9e15a4357801b00060a442ef8815113d10b6118842c891b05642b48290885b089470482bb1c8105660ac8369067e1adc493824304ca0cfc0ac83690d6e249c1218c7b03f253bc00d80030b9e21e4922969f031e2414a4e94b30fea15ec2168c6902e6245c4c5848c90f3006ca69956082b30cfc00d80030d6e056429385a904ca08841218879120a5a7a0acd5090382056435b833f0036173c48882430ad631ec12b8921125e5a7c0c7869d28e2207c3fa9249157e04f40b28c00925f006c2b58921013e0e8449788570f32486425c8403019a02b4ab4814314ed2afea6a90ab1caa430c774820720f12446597891093170f0c55f49298f46040470e84471d411e8e4948eb28e6b39fc0808f0e867f2c0c19f898b01aa1e8c00d89d90e6a2cfc4c88bc184ca090a4c5c269067d1e8e19f856b0f4603544c54b3f9b722cfc1db8dba967f37e41138ecc9317166400d8265167e20be4cc896f133e20bc4c747a38ad60cfc1338b3f17821e8c00d90a11ce243dc215810713152f0612f833e97730db48774b2f8ad60a4255fc039287d0fee1ff83fb1331026604c83b3076a45924a7d1c3066124fe05e81cc8c9b19346ca82f3153924f6355949291d7074c4b348c783b607544a847cf8f9e21e22cdc93f0b351e06515892b26ee29da236c46308da1e0237bc81901b50a4695382908b3f2cbc28b84bf157d146673a82bd1c21138e2e08b4e87ef0fdc15c82af1c490fde73482ab1c610cfe19f90a11ce2413402d84e2867f1bdc49e42918522167c14886af07ee0cfc59c85e2867f07f42ad801b0006153c2b386af0a3217042dd88c1067e347c416c00f25e514662ad801b0006153c2b3882d236209aa1fbc29107ee2ce421343f787ee0a442ad85670036000c46385bf10f61464b4e85f32b22008c17348c7884e0a42447cb8b15a22edc9bb8bb0910f221c11282311c6d221e7288229206d0fde14883f70b3f156c00d80030a9e1abc3a488df0bc649a4b1f8bb90cb90fde14885670d5e39c42cf81fd214239c4826822721fe006c87b91a5110e0fda2cfd04d00b6428411384e3a1ce43fc87b84e3020e344228cc01b0006153c35785e3234a231c43d42918b9e253cab888eb12221adca8481c1124e4a0c2a285190a5a14ac23288790b3e2d6ca92888f04da4a54148825d2899223e00d888f042d167e973859f0a95249e26b92a31b6a1bdc2a085750a5621e4922818f291e1fd42168c6908c60bd45e048eb929e249c4a788eb0a5a07f46de85750a86428473890ff209a439c780960521de417c113836d020248b2475c94f0036088485091cd1ce215d42a190ef21ee0dbc475494f929e1adc2a8801b11be35b43ca85bb1b6a483410b837d001a005c0fe80db25e536d6b4f86f710f1253e2e790f721fe39c48508369020e253c1ba81fd21de1194b608ff4929f43fc73890e710fe3fd46de82571b69) (ReplayFast.packedGroup 6 0x71404348d3a6c6172c49d4859a41a2e823c9d3c5025d0b8e0ae81d10d5256c2099c05116cd04be08f894f043a478c05191df008e10cc099812f025a098c13481dd0626485c42c92c7046e1e4c1b482e308ae1db44688bab15410b8e17184a511b51e4e13191df0266009433a80470092006ca79968728ba234c3c94bab89e611f45d585391f891e4e00d93f714621e4c16d8aa098d71f7c7b0452f894a14ba4a7c11f046e08f412e9513129e4f1411e801b0e0624e617c8938929f006c17c8313272e253c44e4b9f83be4bda5b5c6892a452d9e295833c96c3006c547840115192c0629885088a8f151c5804b5da88e46dc7c44b55a1823ba41e290c295cf17dc6d086a08d3f37dc34f8e66957f34841f48d3894f729ec07192f2917f32bc7ff466fab2619ba0a5c14b1a59130e93f864a862f130c18b842482e305c445f476d95ce48c229ac5350ed92a169298b5c949f2c8c5908401163128c69fb9590942b4fdc5ad4895877e0eba368c8950da1284663181b719392816284826a850f4b9c1438d2b2d39246629187b891d7399c71782b31d49236e86e91670566409a0b8c1711f31232ea1d92f2912f232c50c455d83a223aa168cb9516d60a344c741319232157409e80af0ace1adc8dd91df008e4954098830105a21a842dd85c125e51576057856700061adc2b585e3234a157446d8896826304c417c82a093f7019c5274919815e1adc23180030ace178c8d2856b0aa215742dd95f711b721ec20f8301004e0df4939816a90a709ac0079236904b31ac1b34787a9420c0238ec9c113f62662341d5450b8e2cc2337ce811cf20ec46fd4421803e108410a465184124d8a31fce0d1baa396231eceab1dde0ad476f45ad8d0619ba1cbd5630b12505c1cc42e3872e12520b5c69d0c7a0b8c0b58852877706fc2cf414185564242057c1410ada02ba0f1c3190636441a057c0af0ca250920a7d157018b0ae480c40af815e03141ba86510a62053c953871c829f02bc87b865104ee02bc132832722ad0316132814f028208741b480c50615053e0a0821d04d2097c1328369018a053c0f18d5f06d20ae476290031f9a148451841e3818a0da40578265028208746d8414f818a050410e826506d2053a062c0af0ca209a40f192a7157e4e4c30380c483c719440578141043a0da4134826503c6455c13b832788260ae4157948f1fd1078e9f2892f0776113405140c59e6a0edc89340af8ca25094328850906aa0504134825f04ca0da491980c50146131c2d68375015e5b5c0f192bb064d16b611b8140818b1944919831302820be428483550a6209a412f8003066e09dc63885ad104a18fc1ba871d018a1e1c22484a522a519462b5814089e73a8473282b31c5505060138141254e236c27985670a4e31dc28896cb0b0e099435987f90ca220a445948db89e6159c293814104ca0884417940501e2180a417cd9d074736fc1d144f382824a9c293814104d2097c1328599000613cc2d485510bc2177c28b8919000654242fb81bf11b61f3c06a882e9233177c2f08527044217dc3698d8b120a336416f484fa40e285468e4767896a12cc4fb44e18cb24a420a0cd970ace05021acc98312f212c44c441418b520504298826904ca16640018301120a15443c188a92466009c26284a5127e360c417433b9d2e3cb408090bc828314242b384e10a1216a42d5802704d2099400186190602241435b8311014615442ef8783113e22a40a085f70ece0cec275800b07ae24fc1ac8a07140a5acc4be4735ab92131a270c5090ace142400187350aa2177c270889f0282117239ac311000614242d585a90602241448c87668cdf1a8c33744e18cb217842ef8c72894f2e7c4278adc894b129c2708b3116c212945aa45338a66131a26ac7352155127e24f8a11150a27c224fc49f09a92a162528a1a8e17030c3854a15a40e2d9c2598d54909f12cc5e9473f898a1cfc427493f996224c649f8dcc893f12c424f8a14923315441cf450f8a1e0df247ac6a90d4a2d9a239c55511810316062847291574e8c51b42db9e1a0b6a26cd4111b75129e26c84a68fff006c2d647ab88b218620f9c6c90f55061e0f981868f9b07c447a47738006006c498470785ce1ffa22fc5f308bd0d5e27e83568b671acc3b94079895201e216cc1f305b1060e0168182890b102c4554211842249120f1c1e30f9a4b2c24245b18b6216cc38341e3a962078c48c490ba30a4f42272c5c709c903160e281c901891f36659890b081a32cc3e6890a83c710340f1493f820e041470048c7950a556c14695608b8f076446340c1818224fc2e3483390662204141492f999a24bc87d4ddda2c61b7442f4d65896635926edd1630441376630184128bab1aa42ea4dd7826a0a826d2c1011eed129eb4084a68a2b14546d24dd5857a388a6e9cdf31be20af47024dd1941e42da6e7c27b25d511167bb90c5088a4302078c3e1241a03c2507d4d9141d373672b81031dd5372eab983e1167d187e30f821a8a1314246e4c241004d371e15180768e3b000c13b94050e3a180a6e2c2770551370e33a937487fb0ff41f383ff13f9079604881e4957f2afc2008403143d370607683e2831b063424d4d4784a2351a236c46d098d2a865509018926f24dc7bb412b81da04ac1ef4dbb800651040954097812e009a6dcce65219e)) (q (ReplayFast.packedGroup 6 0x56446aa40c1847a22ca044c0690aa617842ef801b0006030400d800300d2154c44f80890bbe006c00180690aa615ac2f08527058e18d445495fd07761312044c5df0036000c03485530bc20224060c5f5113d02262ef80690ad215ac2f08527011228bc0de40898bc2149c2ef801b000601a42a985690c2a15ac9748437017a09042d48323097e02242fb891304c250540398151197d02f603485530ad617842ef85270036000c2d48323033e17d42fb8815018212fc489808904c20e6c05e8cf8837b11748f8846081831784034801b00060c8c2ef81bd018217dc40a95af0ad620ec87b9157055e435a060c5df00d2030414941bd841a06f4034819f0182154c2b585df00360a4ca2c839719f10a4e0cf85530ad60a4c121838306ee0f8a149d2e700d74e64035420d8b5206f4a5f85df0bc201a400d8003064620542fb85f5033e03042a9856b0a4e12fc2cf8913073657f40df80bd23824d8c40741bd8a4e01a42a985df0bc2006c00183230bea006c0019509246606f424d405780ae262ca36419f8ad6014c49d40c1833e01a42a9856b0bc2177c293801b000616a41918905129a17d42fb881505be083445491b9174e06fc9fb80c1046a468441d88b2833f0be4034c01b015e01a2044c4bf08e101a691988ad00d216a40cf8697011217842ef85270036000c132825f04d20a4c2a788a31a6222a42fa88150e7e35342f5845d0da614043834293a5060a4a034c08900360b64044806900e50b6605095908527534c6238990833f1784293801b00061e0c40380150ae90226029923300364fcca5594d30a4e02248f8833d25d200340cf88850526311c4c88ba11aea0fecb6a42938b521784293801b00061514941954d05f623020cfc5270036000c1498c4708ca360c2a2819f073e127a149c01b132226645d0899f07f612c48a942618a8636dc691859e8113150c29385e10bbe006c001889f0b520224906826102b201cc149835f00ae22a479142938a4e15d432c862d0a4e000c3fd85f50b3e22a4afe8c2f03921e34a0a84c5086e117466a8cdb13ba32fc258893e84c3150c293833d25d20034a2e836525c60724418878c8113217407785f50a9501ceac8836905b2022404d807302b10226ac885430bc2177c293801b00060da4044858b0f9a17d440a85f704c221740778dcb097e244c3854261aaa656441b48261167e311c45c858908fa0dc46ff843b076e0eba044d55305b22c14ac885430bc2177c00d80030b9e0da40448c47117216246b9826f08d60a4c398889f0e1e20542fb83472d5511ae58294d307fe041c27942d984ca554c2f085df2b22150c5ae408986c217842ef85270a86347c59f92e711ce08dc044846b05b20b7a5aec1f50036000c5ae889e8b13006c00185e10bbe173caa98b050a4e56442a19115068e1c3438887690f121ccc6af858929a60a4c13790850f9a2d7640a85f711391626130908504de1e848a194150b1211ec28b85f5102a17dc8a891571a022d726afce9100b600cc00d85cf1abe534c0248261210a09bc10280a501b5357eacb83469aab2a84696c433014533662a28220909b111c4264ccd846a139a433c23710cd32f611687b88937126c2624cb38aee4a0c0ac4c83820e320a53ec37114f932c611c8026995f02bc5a94c8386de1ee25d5c6d923b12e8600d899294f708d4692494f847a48da49dc23d1275243e03e899290cf14ac2734759806e00c46fa44fd8c360022220c4fd09f21104a2840938eb2024a42ed3632a9d206e58b91a5107504c600d813082af3f3c0ab9032901707fc9b147f3836a4c323c2c07b09110c0e1819242890b03742db828d09091d8617d846e8ebb028472a409386a2024c99583e287771ad427691890fe60eea1fac6ad07ea4b14405475986a21a5440d4709a612187a362c02702390c960ec832502f1187e013811e89ff101c27f461b8086012408f412fa78a1864097453dac4e0b742f98516894300e4a4a932089130bc49d54113812e006c16d408b804e4f1404b801b0912022c29387fe81174fcc0138239047e090404581132a2a1c22089c08b012e006c013824101d247343b0408b804e090408980e9011656541f1408b822603a4013823926c6025c00d853d0912022c11f8241070629ec0ee831510fa1a540b4880126b647fa08ac5431905044e04b801b0a7a1c0c24484a1004e08e411f82410c364a8c04b801b05b6009c045861f04d6044c08a887d01ae219c09a8d428c3f097453d461bab2a2142250c027086b090495343ada232442c1d6911688330efc487440f83ba084604b92f68187489c8aa40bd8a4e00842c485450a2e02f4061801f002e003c2ef85e1252a187c2fa894d167e37043ac403f9b92253c72a821d188e00fc36288d0807f15147ed90ab007e149429486590c3643cc90494c9217e42542e7801b06d202bc09487b121861d6c3ae875f0b421e243c287b30afe16043d585a3216a41e486080c3086a1064a2383cb0942103c85b4073a5ce01cc296823509764bac68f854b04a60842279ce9104c638ac134825d1d3e392472a851f0ba6478c8e887b70ec6028c21984f310ba116c73f44eb8982107445884eb0d2e56b2060c3dd07c60724060494f960a0c2a49dc235047e0562035d41900d6086a1fcccc713b20fe465e48db90765b5a0e2d1870426) (q (ReplayFast.packedGroup 6 0x13862708c1909c20dcc4d3828f16de2b945f78aab182658249538c1705f206dc5ef44e186e60a34145899312f2272c4fb84e105fe0be44fa81b71375138635281850cc64a9c4f881d526ee12d42e987a9028625721b9c4e1166e18e49e284e116662b945168b3511ea16dc30382f5047601d404b8b190c921f643e987570f5a2c3c33181b7189619c457d8b2d0ba60be41b986f884772ccc08f80d701b228b49e28b3505ea181c1348b0f036e2bec17c92a7102e2cc4951823b16a11ad6b0a8afa8c731ad4270c4e10c72478436f86f70e0e2ec4b5984b5176a34dc5be918f17151c1e178828b0da91bde60996b3096a305c69b8bdf231e2fba36fcc191a360a2c5db44ffa02e2eba270d3c509c213fc92e82f910e513fe54f93c5153a181c54c8a9f035a29e2270d3c509c2074427f8d1d1a32050c35284a9109e3454954879924324a1c64f44a9a78a347492e82f9193e31948c784a9202e343a27fc4e109fe346cb5993ef1a26405c68644ff89c2478427f41a1a02e4fbc0d08c5e89ff1aa40e884ff1a2e17860a1860727de0bd4a158d0b1a0a4d040d08c6089ff4f14b5985e1028620ac63382f92c321a4c65081850dbe13fc3bf8ccb018e4c2236fc15b02be0b7cb118d088d774f1430644e189c21ad49e28a2d16562cd459b8605014618649d746b5908a2b4231cca9b14b20a2c523460d8146073c30644e18146073c2708c0f19fe0a2c5d693c50c1b18e490844e1814607742708fb90c724f0ca348d3705ca18345458d1b05163062270c1dd0c324f0c2709468839f050c0e78a96877708741dd828f134910660db8b62874f10648a383a722b11a5e2df93991b3d19ee28e83a90e421e82221c05b088519de35292d686db0db4a5b4673846a458a332c52b0a860dd42b946158116047a278c3cb09e100de1e680368bd70144a4e45e185ea34720a3c2f5028d177e02686f6870b0e145a0429b853632ea2d9c5b32b92223a2d9c6b700364694919859a8b570224005814d144516a62b592b28407080ca7f454d8b02111ca1f4399a33a214c1cc45398a8a2a4203fc21d00fd03b607683de82073bb408190ba88b7116c30c40d383323a8a00ec23d03fa449400e805f929e0044a40805e803b533c11e8dbd0a72380c12b8e4b0152153400e8ea50a42111c06983b71d2914e62d4894f002214e4a4091688a7316ac2a68521088e430c83a853922a916ae4a7800d03d216a62a690df056a017c8b4454d81363eda00ec09b003a3eda2a5c101020e3caa03fd4f900fe02044ae405f8cb2095c296823d299e07f430b84e10be2135c1be805f0d6e31cc0b5830080bf152c2a6401d847a533c6de81fd1d3e44947998257211602a42d490df00be45a400e838922a916a611e8dbd1e66533c74f90c30202066417282b522d21964270801b028625b400d86770fce1f54324896a8b43006c526459f931e006c5ca413182621cd2240c15f0901110e113922c885f1adc25b43d5805a471218dc31b0dbd0e165dd8888805f110c7a4802f1c5108a63f1867d2401065633d956e832708a47aa4121804e383202cc0a90a3a0e2418c8581032a064c01687ef0a261ec41c286a50eb603e43b494ff0b6e176c3e381bb024201641ea4341885e11241a0800f002219ca101c71904050d5e2858356831319940c44419876a1062210c0110841162e35a91a48abb07542ae431d8b562c020f1c31d03c5117e294845e8b1308746ed412b808204aa289c51d0b410d5e28983568a6b07c42d944f98d9220ca279c21d1929134e17886ba897f03dc48b44b99b561eaa0efc1df09824fa2160c4b5263625043aa87990b32091490c82c104d512de02b85e28937279c1448c0a88ff2cbc4ce447d897a4df214dcabf08020a6a1f4ca8508020fa459e40bd8d521a94678406580ca2a2400d8cc70b32332c58c8c850d4a07440a187cb096a331495380bd1b2d019612f8065017a4a9c40e8057141d02f617c82ff097101966c08b9b13b216ac2d480bd00ca0a245ff9233257620ec40e40658d6e276458c81d3190a332c47c82e508fa332425c86a30c0e24143828a8929f2019465f96b30cfe33144588cc088fb321434582fb151253e462681431c1a0a646684471808e061a123c10f23f6091a235c0572349110e018803b1c3110ee546895b081a2a3a21bc4331add0eee4f18c0705122e921d8c52d199900de66791b5006d0e7e1d8888c872f0874013438f871e12f42588b20871f3624675418d801e02e40c6428783920b7c4a5406da5ce34ac036828686ef4bac0ac43658d4e134a1afca6f06470bd455342d9a44a34e2163c36914290a4e8b184cb174d09865b4898c8477174c882420d88b614d20c4c18908fd06f628184f90ffe02ba069c03901a506a67bb8443218105468488f73056a42c2060ce750566396a01bc037284102260a195e480e712dc3b840698d660bec0d44057a466177c2f080690036000c19188150bee02f411e856b0a4e08ec0de81510bbe01a42b585530112015c00d80c110760e3c05e82410ad201cc97e94d3124106f606085df0bc201a400d8003064620542fa80bd048215ac0b28bcb00e6277465f840319a903062ef85e100d2006c00183230bee205406080bc82a301a405e85df0bc2006c0018323102a022411e82410aa615ac10e85271b6e356c41d88db23e2) (ReplayFast.packedGroup 6 0x45fc003805d0e2643b45d58efa89c30da4270477f80ba320a270d60509c11d5e7f683c31ff113a62748ab5055622447c4407983a601e231cc143171a590c5bf417d80fa075c3cd879d0dda1b840be81b50d8516be6078ae9025e26ac9198c1f14ba2044612447d8d12192a1f5c5af10a108ee09d8064839f073c59541bd87860192097c01b001618e423e8c2305ea06f40458619184a04bc30392a7214a307c97796b3047506f6013863916e206f400d8c2103ba047499680e9123e306c58b83eb181d06f623e863903ba006c045852d0eae07f42bb84cb1b7a15c408b81bd19ba303a3abc47d003614b4339808b047a31ec08f447d8c7207749018be10c722ba431c800b028607446128bf108fa303a3a4c6a5277d1cd600d87348247048c69e473581161e4c2bb403d81020bc401e47318a3e4b948bf4275928e09d444d8fb884eb0acc13a40d39c3e034c7014721830a0c1a38cc719076e0f0c83747199dae0ed4769470b92f22cd4594893d166103f607e841d1d351c1e4178377a46e07f400683768df309ec3c546f783e229ca364c2b91f7103d66cc801f01e902ee05d82548d87075c98c464d9ce6089c82745e191ba56420c9c5e1032638322f0c231044a382227fc2db003620ea25fc1d12b4112a607486c4834307640e88b3082df299c2038b6a811b003c25f406582de01948d1808d00364f1443981a11a36328468e8c670d520a6496787410fa256720d0d3c50122183443981a11886327cb5986f7193506869e281a118ca463c254920683435acc0db93ef0e0e3182048cafb166a2c3c0db8b36811b1b0c032816f2346023417f86c90df2068432684ff01222284b0a85e0834305bc03291a30d86023417f81a10df327dc6508d1d18ce31fc59b41a182de01948d186f903423192383d01718bd1be637b8c9f166a05fc8c746f7836e2c3c30693ef202e3262364c16f00ca468c2e792330d910236032815301191b2627f864c8d8701940b791a310e60bfc2b4808c89ff05bc03291a309fe319463385e1ad662bea27fd25b00ca1b540a9c5c1085d024635680650d864e4c2069363137607fc0a9408da54e05bc03291a3011a1acc439864d0bc205bc03291a3254e023435988730c9a0244361939326c607fca85408d80ca4a9c0b791a3011a21cc27f864d98c227c45988d1518fe326a27fc16f00ca468c27f85e19376318c6218c6715562bea27fc08d02de01948d18873254e087492d80910d86283ca6c92bb2732095c1ba8db081235854450408da54e02440468a9b153e29e45168aab153102360328091254e05bc8d1808d15f62ccc59882e902ba1ab420693170ada2072046c06501224a9c0b791a3011a318c6218c611556319a046c06501224a9c0b791a302ba023464d814305d20a6407d8db326da35ea046c09102de02342b694d6811b05740328091062a0704953816f0d92155c2b68563103a21dcaef807d0a160cdc0a18cff011a23ea19bc5631181015619b8054897f007c6a343f188160fc44f4443988264ffc368416f804e13fc0b785e1097e1904032921708724aec301864d111e1bdc303929121f510e60138065242e05bc27f85e1097e190412284390df2180c9b191630a5a119237cc5e109fe05bc0328027242e091421c8257074510e663b84388dbf25e44418a2c89ff4a9c0b7c02700ca485c25f864109fe0b942f086f902de27cc4ae86f70c0e198c38386df13e11c1e3548b510c92174c9cd416f8bc213fc25f864106020b941478a9b00f6075c68d85e1153612fc32086a30c0e19fc683816f0fe2078459993ef0c1a218c68646f9993a0a3c4e546f793ee0a3c68d44ff948e12fc17286410dee2edc27f8ad08def019401386f7242e264a37bcb8b176217845d994630f3248643cd86ed148e07645688949030a56ec01e46eb84be47922f0c6b700ca015c8f244e19afe36c225fc6eb097e27dc5db828f09c2346a25fc4bf09c3178403280570e9112fe2f086eb09c202441478b33193a551425f46eb8c720192341c63101f917865da80650bc218e604592168bc3347403289f5051e346491986b71a2a213c64f8b350d061a9c45081050fda47922d9c027242d13864c98bb3148e2b445c58aab17624a9c17d93cf16fa12748c744bf897e127425a93cf1a2512fe54d814326fa4de41b98c62812327dc4ae8979139655140a1809126fa4de44dd8373852e3532048c49d096a4f3c4f84065812201941b9801b13ee30641448bb681230dcc2b4809106e512de9bb8a7880cb01941b9856906e60194048c6b70121068e0a184b50dd6215c08281a280cb12dc1b9801b0c7201944c9897905e258a2032c63906e612dc26d801b0bc213842d980af00ca12fc03e882289c3178425b84b50c7259b427081430d4e0dcc178828927aa159c5ff46398c72291a2f0cae505122b4225bc4b70bc2078427683728dbf25e430693ef202e27ba27fc60d27de13fa2f0c37300361b7a25bc3730ad20dcc25b8b310c1a3454351801b0d06178454c44b786e61adcb048091812212da0d0cafb0342183236fc9f117620a24609463986e6006c52c828912b913861b9801b13ea2ed41448c1686e70dcc27089f3189e2ecc68d86df1a2618e459946dfac124a9c68c82f9142118e60e984b513f234649e182ff153606fc0a18c9d26f2463c14b846918c5)))) (q (q (ReplayFast.packedGroup 6 0x43e2df801b0315024603282cb0c820244568810f003625e4516807b02fa05bc38585bf031702bc3ca417d80ca043c00d8979145a0244568807b0eb905beae4810f859602445688b33021e2cb436f8b3302fa0b2c0878b2d0c46192c3ec879f145a05bc04b91e1166254d481683e882df0b2c320857701230b2c320820102de1ae4b0c809082df080459b801b1666043c59682cb145a05f43118b31034205bc0c58b19272e0fa2100c17d00ca080457d82f9214108064bc8201166628b42b5832e84030b2c51681d7021e2cb40be862307d62cc4206818b166d05f616582f51459043e2078afb04022c641658641021e25e400d8b330a9628b40b786b92c3215da087c201059605f4172854b021e1e44598410f84020b2c0be854b05ca103c57d8b1900ca1aac0ed840927925424516879d038201f417b86e1021e2b4406e862915c905f61008b19059601942238b310d5610249e4817d1459111e07b840f15f6080458c82cb145a01f42238b330816121427a8ae50fb2468c37886e315a24dec0da82ec888f08042078afb00ca4e743ae440f840228b4197cb1905960bbc0ae84470596136c355931702de25e400d8b32840311cc2b58473081e2cc41978979059619040328ad1145a01ec385835128ca47e457281c9040247bc57d420185ee189463a815d04025602239ca2d1666103c598832f12f20b2c23987e315a111ce165840f16620cbc4bc840d2a6a1e5c39486b500ca0be48d19245269e2b92207ca2d2b922ccc197897907d70b2c3208568865f006c19783eb0d2a1eec91983e887d70cbc00d92c7081e0fa2197c2cb00362ccc516864100ca0cbc8f08b312a6a1e6c3ea83eb08e62b4423e93bc88e728b416596190d690fae1658065065e006c59986a90d2a1eec9618b28865f28b416587c70f3e54d48f08b30859728b4244897908e60b2c22384db166a0bfc0ee832f09520fa2197c2cb1666111c2398b3505f62bec0ae82e505fe2b4426d81a1091225e435680652b460cbc3cd81490e8a2cac2568b2d278e0c840ff8ae507d62aa2256c473166a0bec57d806515662c3c150829921291226239844705962ccc3568b35081a154a239cb350d66122457d8a2d088e0b2c59986ad10ea0194a348979081a2cdc58784dd2a8e0ba414c8b2b1632423c2b0943b08e5122659a82cb166612b459a855f088e0b2c59984db145a0684ad1879d0dc21e6c37685a915a201ec17681b5091116a622382cb16662cd403293c5234625e457294630b6e1e5c394857b8f8607fc37d42cb945a2cd42b382cb024e2b442bd801b014201941788e4e8af7006c4bc807b14590b2e59a82fb15f628b40ae801b12f20bfc568807b05ca111c0ed806527561ba437786ed0e821b843cd857b163210249e486c323b619f406e8b290596202c572457b8ace2cd223ecb3505ee11f22b4c56915a24a9c17c80908ad32cd42e7821d1106070c5968b29012615da256c4ad0abf51a44bc455385ca0bec17f8a2d15f62b4403d952689eb13d4324416f80ca2cc40d0816e8a972ccc58c82e5254e01945988a2d03420bdc1778a6715a22bec2db91a315c913d63038b36895b1034223d233166110c608087dc88531e4c12143af876238cc135434184ae09fa073c01b01d2039c3be43399e1201920d4c45d0bea10c20cfc1a92155027631c8ad280e3006c001887b0b7e5174038809c824f049c2568065033e152a093c4ad00ca049a09ccf4d088e40aa093c56b075e014c1d78f7700ae430c256855f0ad6173c10e8fdb007646c47748429256a13d42bf85810e1a42d483c87890272431446b90c106820ce4a2b90bf0866049a09cc5cf095a015c861821d0ad6154c2af83af23623f6c774801b000610a42bd81390a2d0ebe49d90ab1fb612b410e83af08661fc463e454b8a961ff412184ad0ad6015c10e85cf21863f6c72a803f00624d2c1068457218a235c860454b8abe15a41208fdb21420ae415590c5296642521cdc6a111520e6a256c54b0abe15ac02b85a9236212b22d4c54b033e157c2b5805721863ba47ed873d078a47c42d490c11eee115445e446d8b1611b22a5c56900ae240c3ca412788f6049a1dfc3bf076a406a081c54b0205034e24e80d30cda38140cc8fb8902f23f47f0435986b21d9e3b3913914351b2615b86c8875b019485043a7874e0eb23fec7fd046a015c1358047107210ba40ac4cf00c91ffe1e183ae8ffb006cb6947f3858e0c2a3f8c5690c311fbe2908cfa8fdb00341ba8b668fc70a3c20686ab00f60bdc3f9939e8fa708b41138f3a8fa3163c35043e987d22dca3e6d1231302409a10bc7fd042d1ec600d800310f519e61368679110118e641b863880b320dc02c430d906e0c3207dc83701f51e9e41b87a6837720dc0dd47a5906e1e921d4cf731eea0ea47bd47ab830e229208dc077059a0f02089c11f023603a408947a9a2063fdc15990cc8cc314a4330448f891e31c42c3c8930a5252e42c385168e430a6439044eb804e336207ec4eb0d2603f23c6c6550c9e184447f85170a8a1a46551826a86ab015c1aa40fd8d2203f22c3c5870ff11e0e38480ae89c300e428e944e817f08b48bf400786d2035400390a31c9e3f4405f851f06ea1ee402e909a800f0da4270837500ca1e0c0038e731cde0ef46fc47839fe23af41de8ff8800f43fc018851f197a) (ReplayFast.packedGroup 6 0x511c7f94197832e1f5c2be824687df15142e08caf0f690f7e1e785a71fea01bc97585a7039206fc1f783df0d2a0c521f7c52d07db095c141929519e90f7e48a8618879f0f3c0fa854500de086416b85a7004e028c7c78b0b0562396c11685aa879f07d42a283ce80ab458c941929509c6097402a43a58a520e921e7c06f04320b5c2d391cb076b01bc97581c90a8a14a40a98571074b1be4308867905050e6e69c840319fd03f626080fc80ff53e403f890f148d0e6628184fb065d0e46403832e871b506437c88e68713021424943878b36356c63b437f87f634ea1a0c6b9258e02ba197c575024e15ba18ecda70a2a2a941f6896886374e641bf4317a5ce090a184c127004d091e0c281bb0ea60c22112c85b043107b652893bb1499079e9018a2683c7076c12341bd862a480c20a41a98202110a0d0c277091d064e1de8064806f0e9401b418b876a01920b7c0a90a4a0e2209dc08d156d049630c93df2a4103c6977806481a7033403240ab90de4062043cd6b00c9018620395a2802b01840018015043a009c03280870ac215542b380f10d3a170c44c85cb015e034c32c81190be63544051853907d602ac0c981fd1b7a580a069c0f100c2000c0438561002a226405785cb0ace48cc032821d004e04ec17d9269024a05bc33280d3053d05be05785cb07be0df40e081c903fa177c25741258ace151c092413b843a021c2b380f10ac233d2092c0af004e0df40fe8085283e09aa078c0870aaa018400186b301e2045409240f1810e159c0328061002a087401383dd01e219940578f091b7a0a7a092c0870aaa15840308003002a1acc10e812505f6194c6a580af0736507c00795cb129e09aa092c015010e527c2b38561246601940308003043a009c359831503820f8c33280690cba352c93488a704420e441c68dbd062e13140d441158c9e23fc33040d3813636f4299813a810f034c0f081c100c2000c00a821d004e1acc043846b0dce283c1d1852d022a15ca043c0d303c2018400a821d004e1acc17d8d4b010d034e0308015043a009c35992031a9648cc043d26908d608741dd8a0f162e14b40fe85e080c3005410e80272059005600a821d004e01841e74015802a0bec10e954d00320a8433a865900c2227200ac061002a087401386b3253e4a9c1d185670c05018600a816f043a009c35992370022018469286fb0542021c00e80ab8c9a08941188e3e810f08746929237001e36f42aa856103fa021c05588871cd6194c03283ef0cdd02ae10e924b1b7a02ac0de8df0815708746929237005636f40f68369015638ec11280d3037a3812069c56706d2292432786590dee233c72288ff04de19ec73640ab909a0ad43ad8df71c6a1da431082571c85021e10e8d25246e003c92585670aaa15840f682270462021c90984f70ff61fe47ac9041056a4142043c231044e087469292370056492c6de81fd06d2021c28e81250cb202ac4838ea901a63d72092cecd20923c1406940ab8a3a089c055838720d23b64069c101167502ae426875b0eca1d7c3b486db0f660cbc264828f0516515418e82571d95021e113885500c9018610e923700560044007800d0d66492c6de80150ace15840fe81ed06d205bc013864104da47b404386fb034207cc150869d0d3222042f280eb0cb200742ff80d30866107c2118029073a062c1cc8061044e4162030c1e31c6e39dc7418e791cba37ec0f3853b00c2146c2bf812501561bd20c5c51d06661d6c0c583412a36079c20782b51d1e0c6c743440f83ce398472f831b8afe0c6a1a0c51d06661d9436d8227065e51ac14794551da90cbe82182b520d10c763d094ff1da1062e28e83330eb61da412b818b044e3d4c3d08f5c8317385470b8e0908ee382a069c21d004e35447dc839901a6062c82b82271c39062e0058507137a25f44e6866d231d034e6a88fb9043a009c1478929001631bc2838ca7168e01ec069918e81d70c540e08340810f087491b800d0976353429b8068802b021c10e802701d600541bb80eb010e005400d821d004e0884ab9926925d6353400c867529021c1c0c5822d04623d0c7f7836f065d062e0c586c90a31062e71394e91c0d005607580870a9e1acc18a81c10b824a545ce801b0006094c00a865c81d7021c2ad801b0006153c10e82fb031635dc934954d0b4e252c3fd80eb003222a42c8418b8d66021c0b7821d031607f46de831c8733353c7ad432f865e0a24aeb895a863b08742f185bb07320ce20c5c16f010e1acc00d821d004e48cc40d408782de0874013818b05f6021c6b4831d0cea011caa6840f25e64bf40ee861b09fa24040328b67053d103e10e80270b660b2c8bc8b1687d71f4c703821f1c110c760c5821d010e0bec013831d242e49a4623432f94ae050c571431d8316196410e8087004e48cc8bc8b1709ce110486a42cb83c24f2a100d2330c05032e0658cee82fb23bc0324087831608740fe86b3004e1b9c3298659129e026c6de852d07623884350800d002251740d0817d2a32021c2418437025e0a2c66b88f12c19068612b828082fb0874013817c8317087401386b3253e4a9c8bc83a303fa095c373852d0762217c0bec5e1077505be02b816f043a009c359817d253e4a9c8bc8265074505f610e8509063a07f4a55861f246645e46da8b1682df08740139305015d)) (q (ReplayFast.packedGroup 6 0xb2416b896f04b6029c229884a85af091416b815d060a58a44cc80fb17250c165cc80fb133d0b5e5c08b870eaa2de2164cd93067e0ba45c38b790eaa2b2a158d2a70f9e0ac492b811f08fd0ac63e7841b1b262b1c56696152c522e1a14ed54d02b1097e006824d027e0144021804f1b0a097c3e7802c84bf4a9ca3493b704be02bc0e087e502b209fc6a08cb504c228fc651815d05d22492126c051049a099e02b850884b72b5c56a836515b909660ae80fa849b013c024826b001e093498f96a70ff60c02126c00d2a9a0124028800f04672adc19c42298ff6159c2df94dc83cf1acc2468d4c8143049c05041df93fe24ca076d5b9000603b2061c5c10b7a16fc438967e8133026406141c5884a01920d3cb9d0cb9067630888990ff106061fc83f119ee0fcc4f9417b8b8216fcae641118866044422240f18c0e03c201ec03d04c600f497f861e807b077401e817b03020bfc126418180361b14074838482f700f40ee821d0d8a03a4022d23309fd00f601e8045049a4f1417d817b0302005485b41819956223a0bdd259049904d60a1815d0c4a0a6416484be8103198c3809286808b00f400d82e5008a2af45628a9b14722a0c25e866301022b0c303926501832bb43f340818cc6006c17293c5004e0bec5cf8a71154a06cc390800b0ea6077c3b783811571011601e82e5008a4f1417d8061002a02045608a3d01824dc40ef80a3001605347bb40c1a78a009c53a874f0ea21d1439687af0452485c5324081802a4f14013808114d62a640488a7905322e7c9e88a950ea216d433b4081802a16742eb87bd0f7e1d2c3d688b50b3a1a940ee947b001603043b88081097a079a060ca8103be29fa040c6630ee21c8424e93e9146d01865238a511482288c0308a42808b00f402282f923c229ba030c4bd0532242c3b8403d849a136c17d803d00c22a4c53b8a2b01824dda030d3c5004e006c0308cef164e324c3568143030a047c66580c708020672030c1d909b6006c0308b23161a198c58c8a4f071e5a6a030d3c5003601845c48c8f002a1fdc6424061896a136c00d918f026a4dda01ec2fb278a009c0ee82e5007a018408f84db0036031c36a8081190232e44108b64810358a456c8b130102189a030c4db003628e45628a8326ee4bdc0bd403d85f60b9401e840709b61ab403087530f3e34bc4558fa080c34f1420384db1b2600540e28a27147a28a40c082990cc61d1c183879f034e01820e2c1d515521a140e293770e4229d20e2ca870fee29e20c0d3c5004e07745138a3d14520a64331830526be0c1c1228a33030217240e28c46807b101c35682fb09b60b940ec95330f361e5c3cc86ed0e3e1d2c90c87ad04b200548878081007a539c1198aa9035e4ca457b82b10d0a0c1a12cd3c5004e0b9408f888f018e54743c0424d80361c0c9518734848f1c0c951423980ca42da050c08b01410866294832e832f11048b1418b8a5a06262a1832e82df149c197416785ea00b209acc4d18ae100462a40c196c22a2201bc619121900b60168e71006e4fcc8734037a14200b4738803721fe015c09a90f7004e0874826823f0116000c057816721de150c1c18a0f00ae52e43188c2f01824f5a0b3cff5107e1c3435e832906d652346d883cb254e276a09ac08b047215146574037831643da016c03704c600b2041c15902a650449754037806e439c8508ff50106065c87f408384d200b201bd0a100ea01c410e812721ee041c01b836906ea15b4877805d01063fd43dc89190a3e4404a1290fe810700b409a803706ea43bc03a8071046a413429d805d214200b487b8107043a174c38d825920f500dea79802da1ee020c03a8167005a015c3c18b530486594410c907b08ca42847fa8f0102de439c01b90ef106255cc27890f0806f086483d80831fea3c040b790e702ce01d406a8037031108163c1832e805b3c0410c907b015201d4041846521423fd401685430a8a417c826842b0409086612f816782ce3c020cbc87f21ed020e780808321fe015c87b819721ce0edc1b8825b0f06428483d83b1085609320cbc08321fe1e0c029415b908649d2041d0a11e02064c87b4071a1ee07f4738815b0cca43bc02e80711fea00c48508465020e1dfc04184ef0a3e1b2c87f86bd069a0f340c4c35521e1056e0ad81fd06ea43bc87b805721fe39c47fa851f214211943bf415b8312056c780418980ae059e87f90f7077a0eb2038ce71239a0da458190f706de43bc332843f00e2015c213415ba39a46c209ac26721fd045e43e9518818317c42c3406f824e01560a992ea800b06fc0e48005026a0b5c1504005800a06fc0608529024e15140e485a7046a08e40378055022e04b610e80af000d03062d38005046a472a053c0a70e72040477882b31d79029e0608e2680df001403785a7046a04b41e8406fa3be001411a85a707a101569e1856e800b01bc97585a70392001429683ed0392001429683df00de4bac1d2815322c500162d380050a8a009c1ef806f04320b5c0b392eb039209d429483a500a900162a2802707be0f3c037821905ae059c16192eb0b4e07240df815b24960ed47e88e2723be045c75e83ef05062d3c122825f00a23fe4080802d1ff63f8c2f48d8d08663fb43ab87c50eb61d943af87370f121b6c3d980d128aa00141ea829d014e065c3d48189089a) (q (ReplayFast.packedGroup 6 0x1942ee929f216e257454c93a31261033e02b80cf025b21b406ac2690f05033e03290b7015e48cc50740c98a46147c8ae40a78b3a1d22043c08b282501be04584d8809f41bc843958f228d012601e802c807f270420389c28027004c027804900de00a4028873d007d01be009805104cd010e8bc90b68027004c021804f00de090c024812d0022003c15082a704120352009c043009e01bc024812d04d6003c009858f169a4bca009c043009e01bc1218545025a029c024800f001a004c10d92f303ce0e62009c04f009204b4021806f0486151413580a70052004c12980870432018a043c78b0d66158c067406f8092013c096826b014e010c006806f04424bac6e7954d03ce054c2bb40239412008a037c049009e04b413580a700860144006806f1b9e0564679406f809e0124096826b014e00a402180510056004400682310aee35a437382a700c619543fc84b911b2081433580c90866114c016847b00de021a118c05502b1081650a8b5b04e6150c5ce412d80a2010c0538205025a015c5a9862f046206849eb4231840a01440218029014e015c4358b5b009e149c2738221174a2d645d1823304622b3a119c40d10c908c62cc85d70f8e1e7c98d8ba8840b013c09380a7034200a413b82052306018a102c0430a4e013c093939504ee0684024863327ae0814a8c948f08d1081609380291ba1029e024804f005201443c1873d007e029a0e2c58f0b261fea053c0a3014e00a40278459002600441028063054e142c0e2420580a2010c05180a706fa150c02487830052013c13584590022003c0068063054e0a8428582552692054c102836682af055c1598d52840b013c0248011001e0a9c97986dd0ca24db20e2c561037b1acc06740a78052014402483b3014e010c028837c8323184437b40879fa63f7c28e8086828314a447185551b35029e0518049009e00a402180510026003c006878304d6029c229811f0a52150c0a088e311522a8c8ce878d24ea20e41a885ed0d42043c18985890fe50506a2b8141279e150c29490b70c060d441f0931f033a15c410e87f282830da42b595af090e129428087cc814f028c02880a70fea1172053c04f0052018c0288029009e00fa043c33113021d6c7e789351fb1018e03189ff10923f82037c981028100a601480a705f601bc014861b015e012405381bd00a2003c04382d50465021e014804f009201bc30d8311015e06f413580a700a2004400780870d3246ec10281c509160644248823a840b07244a141c5850a0b4c0e6408780de00a430d80af0092013c0538313037a09ac1298051001e234c04341bd8052013c0288049001e06f42848a05263e071497983130fa107160288049009e00a40de8509140a01bc05386370c7607142b29275067107160288049009e00a40de800f0a12132c97941bd80de013c024800f003602bc135931f037a237c13586a10b1e4bca0dec3130051035628592f280df01440148267009200a4053804f00a2003c135824d05f20bec18992f323ca15da014c02901aa029c027804300a2012400681bd037e07140f3857700de05620e2c69d0d2a1a645ac82e10f6a085a096c527196500a6024878301aa029c027804300a20124007800d04d608140e2824d25e635b49fd934906fa01a40148bb9025a047c01683f704b608c4aae4205814e0044282863b054e151416e412d801a0354024804f04d6373c008948f103e1acc36e40d5814e013c02180510092003c121854504120354096826b049a4bca096c56d0259035602780a70086090c06a85270a8a049ca5c96cb03cd05f667789e7051a302a06ac043009e029c12182090092003c06a839925e50356024804f04d6010c1218545014e158c06a858f0a690356021804f014e012412182091059029e919804900a2035402780a7024e28142848237040a4d8c0be420581aa01240278051014e049c5028509040a09362ca8338840b014406a80a7024e1424024804f10590356053804f0086012400682430a8a086c8f680d4825b149c10240d581aa010c02780a7009209340969561014e010c027824d009204b406a801105420da4053821d009e010c028804904b61864219825f009e010c02488f284bf2ab41558e5d02023bca12dc9ff07ee040440b82af1d7509360538127141e0124021804f014e0354121854502de01440e2800d0436049c381918304320e6410e824d07c2097c6c3825a84bf013c021805103be554a12dc92f13fe0c9c80f424d801e021a06ac043009e029c2b68127001a090c2a2821b0092035408f9179049a4aea06ac0110542029c021804f024e15b400682430a8a086c136821d00a20124015800f04b6091413592bb06c2047c12f80d52a6e0a7408082ab1de90a7673d83470e1a1da43d094591d11097e14e825f1cc60aac737425f84be3c2c78b852506d9097e12f85230a4a068488d425fa2fe097c38694590ed21e84885429daa4a3fa44e482991371097eabc836d07565164897425b8086013c053856d001a090c2a2821b043a0144024825b06c23f2c83e8edb1c8e4204292810106d9096e0538043009e0034121854504360936021804f0ac6004c12988a704862d342a286b3034d029e027804300a20124008800d027e09349538d8504be09ac12282a1053a028c15886b328d20c540df8c771b26) (ReplayFast.packedGroup 6 0x7fc2db828d0f8503e60248161081a002ca31879b0f321e7437692190dc203e41768bbd02be05dc6d28813178503e60d881b502ee03e40cd416180161a1c2d791a30902518c3cd87990dda48640bb8f770202066c0c2817481c3028c0058049168a050c0708f8f1b220ba45df8c6d234616bc16c85b70af6028c5a2800b028603847c78d91177e0ba463691a30b5e03741878d3302be1cbc0dd8185194904be051809d00c2002c0ad8049025e2d140a180e11f1e36441748bbf18da15b492291a319aa07fc2d782d900fa102c34d40e182860bfc0708bbe825f0274030800b02b6012420680a3025e2c445a586630412036a097c049001604bc65480490d5a06140b0412f881a4c6c3cd86ed025e2aac0bacc4502860ba40ae81751f1e0bfc5c6409d80c20124500897d013a281a097c2fb2691027625a86ad0016072c4e64061813a018406d412182862d2a04ed2a705fe028c024809d140e265c00a8120813b0bec17f82e50146002c02480e117860274090c0af1ef6167406d40e1802a0482024c11701c2092c0248a03002a2abc47880a3024301ec09041238d465212070c11701c22d1cb048d3f1a724ddc65341178246186405188f11f71038691980490736280a024c1a123c22d1c06d8d3909662abc0e88049025e1dcc01681791a6a045c690829b0b72038426f87970ef60f4c1a1936b18de23c4af04179955e2d1c0e8812f02be082c69e93c505f6092c4788c6f02f24e04190420b955e057c5a380db1a7212cc4788324809301240d0caaf1b220bd412593c51a7905860b180da815f02bc09381a08213082c9b140af821202bc284853103420be419e801123e2014c0849233141e05846e290d483c74f7c2d58fb8839f25bc4cc84b5133d068602b8d968313084400d817082b715742e38d58825714ac1ba81888213085c01e40db8256036c17f81088257036c953809119fa04ac67f86bb13d6103411c412b824e036e095802701b504ae0848bad026e01ec4f592591a6e317468180c10122463c64b41098c1a024206dc065039e028c70640b9824e03540d0408f87060c5a043c54302b5019e41a83db06cd007e919801e8083007c21a801f0682360200fc06704d2019c047802727e6022c02080db0172095400f84c5098e477c08485290896005c2ac8086821308fc120841280cf019c095802703c6158ca02806727e604220f1c08b03c602bc6ae408f8116283c057808f03c7019c095d3f3099d023e0458603141e0de40018027011e04aa033c08b0472180c50783792732019c1e5806527e604dc013856d047e09049c982f51fa20b5c81a40df81be16d40f1424b97ae092c4cd8307179e2ecc56c881114990c1e56c8a4d060e050c5ca8bd703c2092c4cd81d327d212748c7937906e62e0a183c14317ae092c4cd81d303aa200c09286a30c0e4fbca158bcd01fa2f1a125c5a117ae2b640e88307064e2f3c92c81d5172a092c0404327860e2b645eb85a1172a463cb598b831a6e0752183cad917ae127425a93cf179d0c1631685fe85c323bc1354255a16e0e9c032417b82a60b8435780570bc60c4417d8255054205ec6eb42e1824e135c00d86b7062211ac12a88472b9a0a9a12ac12704aa0c0435b846b024e009c27f8859216e049c02b9315072214b429580ab2b2224aa12ac127004e006c00185cf0cb2194c357855b00ae46942f184ff0f6242dc03282fb002a0954934892b1b260b4c8368e9300fa334c38e899f26ee167a149c127241a0a4a16bd09b21321afc66142d585aa10242058abc85ab25a4203896684eb199c33485a48477556c016423385a6019210bc0972609072e0ec92a92436072a085c4790215077e9b0939e829324cc0ef9530819f09d411982b9047503062558b6d019d022642d821680c3078495388f101824f0c17d925911d2018400a8405216d01860448060818323c495380c10016050c64388f516962c44303859d0cc606dc3388aff0fce0be43ea883d0111030647892a705ca05340a48a29147a28ecb4c80c100e5029e0e980cd014d0b4e0bf84a685931f543d342bf83fa15ac02942b18b6e51ca14ec9ff06910a4e09386968043147c8e840178042005a13bc63506ad099e01e88e48143159c05040bf806202fa12fc52d0ce50096012842084b700f4345417b803605ea12ac5050e7d063624c8292802f005c0c6425386d228c2126c7d3243908ee15782bb1e8108ce7dc90e1055a09d2108cd7106fe249a102c1bf0392211a0eac1d524662f420eac23317aa081456d8bd9172e08cc5ea866303aa0842119cadb172e06145ec86a7003626740b18bb484232ed4104c4b12d3508162008bb482db1a9c31541698cea004c2384117812e03a4970816902da045a09bc23303ba04dc0489233040904de9198a9904122a6c203813704222a22119ca79153e48cc54c82090cae4ddc048421b8d72086601e929e841308249198a988413006c4ae81db153e02449d188570f2e1e643a5921914f206b49e882b5250d04aea20812a840b2a6425b8a9e819f24441eb4071819e15b42b393f3047248cca348c770cae0bc40384181868a44d2067c05316ce04cc959800d040a0cb435892592796112422a81c1185e197459c93f707c65b5c06788df0301081635993f302662d9c00894f32566014c1028455167201a415f42058d66))))) (q (q (q (ReplayFast.packedGroup 6 0x6144bb409f824e05f409c80cb013e0e840e881a11922323c62089c90d521894084815d0e764fbc6449017191506861d081d1254e0b9410881ab02ba316462b8c5b0d521c149f78c51202e314a04fc17d0272032c04f81a082fb04e4065809f2c1206944f04139813e468c17c92a70419032e04f967d151a468cb0480ca813f05f409c91a3019604e48d1817d013e136c8bc81a718b2316c17a860716a1069e04f84db22f205f409c91a3034e0574174961513ca2c940d5c14301f5069e6489615188105f60be8a8f12b629dc5158aab152505f609c91a305fe027c26d917902fa2be45918b1b161a2c9c17485b50d5a0a64331868f219207dc58f417d8272468c04f84db22f205f462d9377188105f60a182ff27860704359815d05d2355c7c7800b02d214340a485cd01d5027e09c8651013e05f4b0489e1151a06960dc8c55191a2c840ae82e901f505f604f81390ca24aec12280cb02fa06864f08c55191a33a463f8b2082fb4a9c1d082e50422050c0be8c5904b232420bec143254e0b9408480651116033425e81a5191d042662d8c7f1925032e49181aa813f04e495d84db013e256c21d8a7703b628ac12b82c11525027e09c92bb048a4d8c0ff8651013e26e44e4815d05d20a64162874312ee279c3a6878e813f04e432880cb09b6103404f81390ca2032c95d81090b9603cc17f817d0f361d140d08c5b15f22aac62041a18d6605741749587034d05f626d923f071e0192065cc57191e032c591413982fa59f410b820d2c124a9c0d082e505f2050c09c821101f605745ee828d18ad085e353967d03b2136c0d081432d6612d410b8139231e4ddc9bc87cb052e174c6a68c56842f598c4904211937227944e481b713cd083667389e1051a30120d0c97716460a345714139991e27241468bec81ef0c2400f405d8272400a000c05d00ea047c131901900ba07240fa805d00ea000410680f7034240b4ab940f780ba0004a79911501ee14941b69132841b000413340d79d8640741e2901a812f0154b6a405d81163a42000c0971d22017485b8065041a000406b8211222a025c10b836901ee0df411188bf090e14943ef892c8447025c000801b0446132c48091f68447025c02e837d0a86035c108963d10964812108cb750e11035e000820d0e1242dc032805d222a00cc06b821706d2006c111821100be48bc68083330eca1c5405f901d117e0efc2c694fc8447000410690b700ca025c996963d00ba445410b8369003603dc90b91f703ba247c07280e9162e084402f922f0446132c48088bf18d62ab2111c84b0a1d0846106809703ba00049969217123e58f4694843880030004106821d00ba44541b490191a5a2ab2000c20d012e05e410e805d222a0da407b96a500021b3438783472031017602e9019041b098c384405d842e455419480ab06d203dc28f87b900ba0dd48994039807245ea105c5050a8a51da0f1c5dd026d060e02f8fb082f3017c3c9414f8b3a0242071c13702860242062c0d701c647aa052c59d2185015688a81830062083402a802d269610cc22b8451014a0314131814e818b455c8a885e7005a0314132825702f10296320820280ab219c0f182028063445405581830cea173480c803100be07a445740318b9a40641bd8e91006214ac028820b2a9a4bac02a80d50c6609b48aa87ab0a3e0294128917f210a1c342c0834a8417173480c856d08b60dec7488375226601741b49157123203dcb6994d280ab151402a8570840714ac2a2832e83e322a424b41e58eee1bf49434183a22a02ac02d4179a2ae454c8aa8f270c1e4212094c1790255016ea07805b22a60b4c11c405ba16e079402d93f318f5016e30a8f2700b60dec6e1405b82aa454418f906b03ca090c748826504ae016c8aa908504de060c101812905864db486b41e580a2253c02f949d1165078e028856716cd072611690b681574454a5490b7072e02aa0e3d0b7045a20bc70c805f057a3a5a0ddce191e92088c7af41878026061a0d8d41f04ba0ce20d0c08b0852017c121419b825e13320bcc3750cca1fb414885d082df05bc02b8c70800f16240034005800a0b720bac61305760abc7b7416b854a2ac4150416582ca118c00541618146078a0a0cfeb055e40aa09dc6d7050104be6b3941e81f30aac7c440e78aae195402f81f114d20cda061c12700be05640a9853881133cfc7bd8f79112a3dca02fc05f0cb214a41888313100a366c30b8b150bda022404580e70239022607c81270cb20c041898c730b82009c18886190a52366c19784ed0c2e17bc2f88b15100a52cc0578089025e27ec0618455028104be0b5837d08aa04ba044c5c10b7e13142528089072a05ac280838722a503e629486590c2e17bc2f88d9b0c322014a5980af0ae208dc07c872308aa48cc297812f91c60e2434840f98cb214a46cd857104820cbc1898c730c2e17b42f8831101f2071c0e4847500ce0df207cc6590a52366c2b88237043a0cbc1b4831318e6186421980af03ca0da409d827f04ba0ce439e830a81c3004c004409daac2556c206835e810708842a440618036020a002c00505bd002e04e80610016056c024812f01c203e45a1815f28c61e6c376878515a6518c3cb87290d5a002c0b08aff2a8e15b458e40f980c2002c0ad809d025e0384051814301f105868d186fb0b5e) (ReplayFast.packedGroup 6 0xb0e00188ce8233000c08c408580020212160c00311510afe000839285730004a0842b380062262154c0012ac10a960009440853700044b04295800225a2148c00113450a06000896e84df00044e9426980022752133c00113a1096600089d684ab00044e742518002263a11fc00112b108e60018516846300044d7422f800225c2114c0011341088e00089b6843700044d34219800226c210bc0011329084e00089a8842300044fe420f8002257a106c00112d907fe0008a1883ef00044f341df8002256a0eec001141907360008a0a8393000450b41c7800227d20ddc001133106e60008952836700044f641b1800226b20d4c00112a9069e00089b4834b00044b341a18002258a0ccc00112ad05f6000896a82f300044cf414b8002271a0a4c001144104fe0008984827300044ba412d8002254208fc00112e5040e0008986820300044c140e980022712072c001143903660008a1e81af00044d940d1800225fa062c00112f5022e00089888107000450d404f8002284a00dc00112c9000e0018001809e022c0bc804f0c2a00ac045921703ba0004996891f188d00068f080010116006c04191f6817f42647e9822f1ca1020e0748548809f4974000808b00360774a34921723ee047c027932d062a031407480e501b21a4c10783e90286020c3d58f8f05ea052c32f4083a4ba0004045801b101e084c04140a1a0360adc7d440998a524e52043c3690a2501e6a508aea80b754d43ce86e103bd016602c9233007a374202cc05b24b2016202dc1dd0116000497b84fe80b301e4591404f84c61852025c0a90786147402c84a08057012c4a7402180ae173c015802101323c9c184805b010e407406b901b1c52407c8cb88610f6e1b643b187ef009e10c485b40878132016c1848f2700ae049c04380c90156543438986d901420b4c027819901a20af419d40a18132021c02d8055004200ac8ad40998042015c0508329013208e2050c057024e44549f980ab216e0974010802b0b9e454c8aa90191d2242141698581069d013e0158057222a4fcc02a802f015600842e78fa91e923eac46b8fb880430284081812d216e097408083090142149409c822d017e1c3438887690f663e9c19480570036182cb5b85250652015c09385cf130200841b491371192013a09cc3091d2104b608080a1010e040e02a8fa682034064015c26300550286184823900ae455409f80a104c640640e3813f04c6006ca08810100be015c08191151a022ab41b4959104a6150c1b1858b1af1040e02f805711be4c5412e8127003614aca79808506a6030c2b385510b2e02cc05a83010bfe0b3c18881cc8203049c11894070825030e2249400814300ac80c8e910a3e3c9c1e180ab005645ac8bf87110e66173c85b8101052900868ea80212105021e05080571e4e030c04381030d820af47d5410381420c2401581c6810f030c09380a1061200ac0a98087057a582c90681ba810f049c061802b06520da4043830900ae173c79381d511761494a8687110f660f0c3ff86050b45028605080c380b6455a050c127065200ac0508567010d028630080a106d2135c015948f1165028605083090056054c061898105662c5c93482cd0392398a061c52506520c2402b8f271bfa0f0c061871902061f7a061c0570056054c14982e081430ca4184802b00ae028406182b92c09030e41789808143054c194830902b24834300802b20165612043c55b0d5e028402b90b7234a09ac19c803d010e5642015d4cf02a604b406194cf00b6015c2e78f27003a0afc04d894f222a003401583c3216e4c5401e8257027208a40c54139a22a4504b05854d2b0504b60a994cf1e4e0da40968a7b00ae00744a7802b057e44542e783c30a26160485b8257206206a4723412d82a60336a6780c3824e0dda02dc05b00be054c09393f106ed016e294801b0006015c13580cd00b617cca598a691145016e85b805f0746049c0a9805711be030c29c805b0da1033602b90b704d6054c9f981b080f304b46778ce5164633b410d89e30d46181c03c80cd198d04b610d89e303a6405c02492a7191e33bc172870503661a8c62b82fb19d90476209848d0291044e16a843a807f00fc204840b18f1042605792a6819704b405780cb019e015c06a8885284a1b441968a0e819703546d7409f8552202443c406fa87a232a01ec09f04321a5401e92a703ba000408984ff100203a4037811c813f027c06592330271032e065817d02120682065c015019627941448c088343032c24d417d81962b8c144897682131a8c0be81a112b627240e893ef0e0a04220d0c6a302fa032c14481d314ae2fb49f787051806405c2d7417d802a032c49082891812295c6028ae32d66302a09cc1891255045e11980808197032c35b8117015e479208bc0cb0d6e54240e086eb2529032e04f80cb022e15dc17d92a71a8224aa08bc09f019626445c48b7b159e2914173815d0355032e04f801502720c0409c8117051e032a09cc117051e0eec4e492a713c2279c4bb8139048a35145af413992ee279c95389e113924aec8bc9376822f027c5d28015191e33bc67686a3174a278c59181b703a6315c3828117151e048c9f78cdf26823392056c0ad00c9032e17d89c913c62794354895b019624844f389770c0e198c9f7835d0213277c80b89dc8197)) (q (ReplayFast.packedGroup 6 0x52412c95c901060cf435581ca805f002c014800d001200bc0be82f10286013c0ee89452b9207fa027c17d03a2050c134804f065e4df4a5080e8805f002c01482f30c0e1a8c017806702860744a158255010212f403240678c0e002c17986a3047e0684311959b0cc60c3c3a587a504e21e3a017c02f047e06dca508198805f00a4004802f009f1e1c953402f83a2050cb598267067a0202014c00d0012040c096808b00520404193966c805308bc0458009020604e40db811f0cc604b418780570b1603142dc802929420342014c6a30c460b240a3400d80160c2c0068029045e0a2c09f402980120b64351860705e60054145826f0cc6061414a96b327de050c0e8835d0392013ca15804901fa073200ac2910cc606140d486a30c0e5acc9f7814303a20d7410c8231285616bc07e81b0801b002416c86a3051e0a2427981d317f21c140248a612d664fbc0918c01186203f4614400b801a002c0068a23002a572456b40158012075417a80f115b9003600481d5002a4a9c00680290c0e00bc3518a4b08360bd40a1942b08de2f12017c00903aa181c00686ab2d6612d40dc8a431212041432340298012075452881791ac62e6463f81ab170e057c2378bc8802b002418082e5002a29440bc8b99028603ec0af94a11791005600682e50012075430386a3002a290cb5993ef028650ac5c98b91024a03f45c74015801207543518607001a00540a181b90466034c32340158012075408b800d83a2074c0dc40098222002400a824b062e00340a181d100524a9c18583070d4a0b4425a87cb0ba64dda014c1110012005418b82fb04c20574172800d06160b440d5918f093a4f3c0e7400d8222002400a800b84962b241468280801300bc006811100be194c18880ab0a7e002c0b28029008e22dc004821500ce0322005c0ab0b9614fc006831100be044400a824b005e02bc07a808d0192041c00588f70ba63402083c41d104a119a07ac0292cdd023605585cb0b8a0034188853f05f60894046839d005e02bc03280171e1102ae359800d05f6338c05580c9805e041a055d1870a8607cc9b18285177259dc0f7884a805f003417d8329022203d49cc9233005e0b7c055402fa4660444295802f2c22003402f865b01ea07f419480af0fc20c4401880c9002e09aa064c0ed21a900be919852b001a00bc0888db501ea4e6419480c905be00c2064c52b001a194c01785450cb61b4c3fd82c115ce044402f80f503fa00543f090d4805f044400680f527324fcc02f865b03fa0ca4057826d03e60a140e091a1005e0b0c2fb82df00624352017c03d05b635d40558055005e03248bf870d22661c5c83540f582221992075c2a105460064a2d400d822200340f993630d66005407592a7062a1bec2a481c1050a14fc59c811927fe028c36840ed9bae09f4414400d81da48dc00684bb04ae4aec92581fd299e36f40888015254e35342a4829701ea21a43fa8d93001610f40bc825105021a340dd40ed8d6603b437c827b0236047400c881f019d047635980ed04f61be495380150a8a0444aa685350ac205c408e411b83ce19d4aa640eda54e00540138111257615246c9811b005219d402380ec82371524b5240ed8a8a03b4aa681870c660a1a088c0150042015c2b3803d03e2019207ac7f503fa14dc23140ed84fe0a0c3f2869d0f55030e010801e8143028487c40b595262ea403d81f6813f05240a5809f041a022c09a8258813f0bac0a4401784c60b9c00b82a505f20a8402f889c81130cfc88a403b960e2d9420c8b12802f0b9c131825d054a0ae401d805f013e02d40428341009a53cc29580c3016603b4044827f01ea154400b95c9098903d61888313040203d486a40b5813e02d4083c027018356441be803c813f017c01d82e7015e027c1ba8131015e0b9c013803b016a017c04f83750a86098c12e82a50572030440692331af1030603292eb246614cc53682a7053e0afc86a409f84c6097415c94f328ba4fdc1b0846d0dce15dc3b0809f113902d6173826303050226295804d25d607a4aa694ed09c613e434c83051af900ee01382e704c60ae4060803b188e017c08d954c80770304173826300764304057819f01120b4c4a4403b81820b9c131825d015e02141a0804d016a044408382d301222eb401d844f092a2ebc25193cf176100ee8618fdb1eee41e48628581007619b43984107a182030617382630182017c58440c180be0194169802704c64f3c18880c1064e0b9c233846106821fd440c954b0b4e08b408382271f8507c61b4833305da0f9c1ff858b042d00060008dd0822700040894003800607c20b2c00102c90d060008352813b000404e415b8002056a0dec00303790cfe00083fc839f00040e7400b8002002a13ac00304e90b5600082d480870004021403f800200fa0cec00303390cf600087668677000424f41158006045219bc0011b8508060008200863b000418e433380020dfa07ac00101e90cc60018cb684c30004130432f8002225a196c0010ab90b4600082d0864f00041ac432580021392190c001118d0c7e0008dd8862f000451f430b800232d2183c00119450bb600085fa85cf0004b6942e18002166a03fc00100fd0b7e000860283df000c0f742158006085216ec00118ed0b6600088c485af000448e42cf80062412162c00111d1) (q (ReplayFast.packedGroup 6 0x38c0d9891b038d00a60a680368037083407f813724660694096832d0052092400d402981fe00a4036820d202e0a6c16280a3059600da036c187034900a603981a5041a00a40f082cb0d7205f418a82f9047e06dc0cc4029841a01cc0d2806d0372002c07f82cb02fa0bcc0bf802880e70634106406d841a08fc03981df025a04dc25e80ff0b3a051c0ca81a50d4a09b423d8f6b048a022407e84c1034201b495d8181041d022609684bd01fe1dc43f587790d4a16747b5824503be0a6c19583c9078e031c05485830f421c94363838b07960224974805304d501ce07f81370b3a051c0ca81a5032e03f4049829b041e16d411f807305961fa40be87af0ba9065e09b8195034a065c260823f0536068407f86a500e61f9c3ea82cb02fa188c3028642832f06549e781a4828f04b407f8137028e167425e80ff0d4a04b495d82451ed608fa0cac0ff030e06360969377047d061e200813682d705c40528b8a8053181c014414f829e430a061c0c3048504ee07b8242824f08f408240eb8b6e0a3425a947281bb034401688e11e990346364802c816f095c09d403981ba034405b803926ee03aa06ec2e901ca012c074937701f50136026828d06764222026c04d05d2295452f8a6526ee2892026c04d17ce2f949ed8ade817b049c01640b584da049a046c2f52329020e0e28110804f2a4c0c38ceb2c26324c0c6808d004e096c17c8cf1164e020c62d408d831a02340fb81d7017a316c9c180b4817b0be417d8104816b023462d829926be4b3c6708cf102d63992046cc93016a02340fb80dd00b216dc18781d7031a0be417f8c5b19e202f43128299104e0c3439583030f4d06360c392a719d5023660580b5030e33ac02c81e123464f0c62d8cf1164e050c046418789b605ee01e8000807705c456b840d0501003e007803a8113003c0444099801e026202cc00f00b1044e007811282eb003c476409d801e0272024c00f009105c6007824a82df003c16a4165801e08ea01fc00f007d0576007824682b3003c4df4153801e07b20a8c00f2729052e00783ae8293003c1004007801e001a0a3c00f06390506007825e827f003c1d84135801e0632098c00f10cd04ae00787028253003c6ee4127801e0c82092c00f0a8d048e00784e6823b003c948411b801e1b9a08cc00f1ad102ae00780aa822f003c36e4115801e0b72045c00f0115044600784ca821f003c70d410b801e556a084c00f22c5041e0078570820b003c2bb4101801e15ca07fc00f052903ee0078a8281e3003c53040ef801e0842076c00f158503ae0078c7881d3003c55e40e5801e28e206dc00f1875036600780e481af003c06c40d3801e035a068c00f189103360078bf88197003c61a40c9801e2bc205bc00f160d021e0078c148097003c5624039801e320201ac00f187900ae043802b216e0ef47748263280e503c00b83c0805742dc1dc90c0803b533c00e82970056098c12b8087006a02cc862802d05763dcc7068eab00723d9a015cc7d009600ac05784630e7a036a025c7f5003900e6270875f0f661d9436d875b0ed20f0c28d94a70072093c9fe83d901fe4de200ed4cf016643140a8817504c6095c18c8521003a00d431e84e107861d6c3b2875f0ed21b6c3d9804b1c1a3dbc7b3820703d617a4a538039049e4ff41ec923b0b6203fc0f2404b856a39346d4804b20ed02ce58294cf1b920f02043c02f218501fe007819680af0b340754001801e0002026cbeb051a052a019c00f026e2b042ce8abc8043003c0048576801f0c24010800f009a015c2664021824e019400780570b9e00848558e55216a430c03f80330afe021a010c127026e019400781fd009a015c2e780211caa42d47748fdb2186230c28f807b073d00863ac8fda801f003c0a982930166003c08783090b7e049c0ac8053004202dc1f181c109da08840c440b78a8604ac0278128816748cc007810f02f5003e007919d009a015c135400f8166003cb3f842e8167049c91b40618966042a026c309002e049c0308341016e02cc94a82b9009a049c5b392eb021e00840668221254e0b82056c40b015900a635180290d121a14a97864480531a8c2ed87c10f7e1f543d68028818b1a04ad18689098502b635480ad0f921f6ca5e93bc815b1b9437986c3036a4dea01bc433006d02ae06a8d80803b02bc00e408d85de0b8a045c05f08bd020e1758134810310041044079859e14f2037c5290339013e32a8114808709ac076806e808300b414e8140805f042400a401f8b9659d200ac04f01aa015c017801501aa015c05780b91672010c00f86b304ca000402088290196030200fc0572832007c0578bc0808702bc05c80d5008603bc033c6b304e5010e05780b901aa015c9cc8511008207cc02183b1063d005606a801500cd010e02182db00aa0ca4060406780ae00ba027c0d502dd00be0048000802b02e4034400d854a5202005c00b001a0a24004801515ea2bcc30386a305e62894570807b03ae06dc33f807915bd0056005800d0512002400a8a6317f60bc40d5815d02be2fa4a508c2a802b0034005828905e600545328bfd18fe06ac5f5815f294230b200ac015001500a60ca9264802b181c17980150fb2192200ac2890dfe1bc426980ad14a900360058009005200340d382f3002a088a006c02f041a00a40178009001a) (ReplayFast.packedGroup 6 0x5e40b88bd30d5a058c5db4015a466005408a805100ca2ec49bb816a80a305c4919803f022a01440538811172501460b8859d03762504128404b80960b2c082404b8042062485b403f94a2006c0b88a231486029c09b4035813e040c08f81b7027100c60188136806703a4076804b0c0e03ec0d680e4806300ac018801b006603a4025840301f64ddc07240338036005414690c3006616740868a3c806300ac1658137003600c495382f902b2101414690b6806304dc00d802b02e229442bc8a228057018401a80310056299402d803f14c6297c95382f900a1016e078801b0596297c5558a2480a306dc529403580b600d49198c38806b016c01a803f00b6019c01f86ad006200ac1118c0b081a4f2403e93c30f322bd40df9219066a050caef8c3311f616bc341815f185900fe028803e80cf00c42b6802a80b70184033805b0cc6056c0348aef01020242034c06100ce016c0348219014e304a034c66301024ddc206821a80b7034c06580c900b64dda033c06100d20b2c06d86a300cd01a603082cb00d2069c57980a7182d01a6352806100cf00c401592a705ca0be430381b704522b7c0eb814327de1c14a158be50b5e03f45f1406195c20a440e9806117f601445fb8bfd019a1aa4018802b14aa4a9c17a82f90286181c9f78bdb28562fd40a28bf301fa16ba030cbfd05962b845fb803100560bfc14880cd081a076c35284b5119a1e6c3cc86ed243229549c58143035e01841748bdb1a9a05a40bb81a300ea1772030c291006200ac9ea856d17d900fe01f8c3e80b7100c206808680a300fc5328051007e00d420686ab03b600c401595350f36059c17c882717d50146111803f807e086c01f81a701a610042ce924f045d00fe01f805115e5015630385ad01190146064840d0c0e2d5c5124045802a053a01fc045007e2aac5fd96b3026d01160ed840302da1e643d6803f008a204453140458b3a12d4393403f81b65acc0784031843a002c022803f0596015401a8051187200c46b28af480ab0874018803f00aa03c42ce82cb002a087400590c280ab0874005803f05960054022807b014a0b2c00580cb0d4e100c03080c8807f00fc02a9233186d015610e8031043a00fc02280db14c601ec0058d6515e5011601f821d034e0b2c10c8045006200fc0d3821d04460b2c10c80d3001617643428080807f0874018803f00aa0874005802f21861674028403f8c820874082806700b648cc10e803f14be086417b8883184e5afc55d802c807f016c034840d008a0874005803e80d30114033805b0d52006c17b8841235a08a4b5f81b080cf016c919821d0016019c02280690fc60fd41094069ad16006c06f8a5a80cf297c10c81c31839016e919821d0016034c07880cb03b60bdc02d8403043a00c202ac0d300f603c2028c22300f62992022c1db03b2006a018c0311826021c10d840d012230649bb8bee807f0bcc06240318056002c1658c17026e021c60c86a5043652140e182f71822303404980ad17fd00ae5bb817100162dbc2ce80ab2185001e07b8006803f000400e83c0800f001c1618031007e00aa003c01f0ada002406a90c30002011400383c10c2217c42f9815309d23644585404585ce00fe00f80d504d615b4004816901460644031403185860b9c015c01f0ada002406a90c30002001c1e081370caa193c47f815307520bf405f82b71959007e2b68561246a15b42b080d5082200242ee8d8f026d001e2b680090bb90006000802b27e60ca400380312d4a006c01694d31f4e098c46a4007a7e600041ba802b000e15b406a81490b0a0c6c042826b0282007c01694d300360bd42ee81730ba6036200fd23302d2063c04e802c800f14ac003801f0252002c08b8107005607f46cd803f00c5007e004802b00d1001e015801f0a564fcc0158257020e000412e80d5000e045c3e7803f026900ae01586cf00be0ca4022402b802e019c028806702aa00041ba805f0a5601540ba86cf01aa09ac035802b1b4610cc22b812f06b501ae06a826b01aa066c0324067a7e600041ba805f0a5601540ba86cf29a60354033806b1ba6064c036406b81aa0da4035916915fa40a4116891880d7174c06a826b063603bc0358065233a0ef478d406b81b2181c06b40678d9e060a02ac05f000215b40fe8009218a23442f58936808b025c80c40058b3a009a000c053000a04cc000805f008a04140958938808b017c17f86fb0012046c6e3400180a6001429593f30002054412180728003014c00293f30132090c6d68009000100fe2a082050415008e0b782e9007d007e0048068800b04c400f8203000a019c973401f800a4b9cab9852b0246080c098838d004646e42f9844f056617f413a87f8800b14ac09182030262151409993f300aa007c00287f9009e09d41ee80452d4a14ac101813f026204cc9538d4d022628d430e84550141001600f852b0246080c02a80b9026604c49f9813f00e200f46ba806b0d32193c295806f0c3a001415582b71f1101c6098820300d300ac038401f80aa01a40448699040614ac00f806f295902262958123017201aea79814a80d314ac09180550172080c09f8545173a53cc1354055840601a409882031672151402a806b00890156098813f06520152039c119037901b68b48e1f057a38ba02ac055082501860ed8060806f)))) (q (q (ReplayFast.packedGroup 5 0x504015801f031e000412b87f508c62d247b14017801a000406787f500c631a2005c00d000e005400582f305e203b400d828f003d002e0068019000e007c0058017028200aa00bcf8f000e0004067803f054e04f40354011805a003607b800d0ada002400e804a801b003411e852d246e043c0a0801d0222045c005801100ce0a9c1988300801b003417380170002012c11b80d504d601945518060802f0c4400680010096002c07083010cea03d401091b90a1d003600b805f06260c4403880d5001a0be402180290bf201ba006c05f00020034024804502c20a3c1628050808b01b4022407180be0004231805f170900d6004804a801f003c05a8f8e805300d416b8029013d01be022861900db01ac862400f801e050c1468034801f05640a1800e80d72d2430396990c120482018c26d00610136136804c80bb09b405e402b816e00aa005c26d00150036006805c80d309b4092406799c600aa031c00d09a101860068d4880b7468c0154057801a554a02ac00d2a4901460068f4c809700347ed4045801a3cfa01fc00d1ff50086079802a801b00bc0108015008a008400680f703ea00fc110803b00c5011601080150096019400680f703ea08b4022805f05ce23ac04a800107863652025c051004207d4022805f05ce012c13580830b4e0c4405d827901c1014601080148077151401d404b801a03dc0fa8156808b017c00680f703ea01dc1168e0e8043008410e8045009602e41738001001a03dc01682ab00a20154726869f00c901561a387130ec614940068ef714fa435a028c00d082d008602280208097003414e4045802e02bc000805f102a00341f24021801a224407c802c801b00040064019822e001c08d400d82d2008402f8021001a006201dc5290212001c080401981ee008401781f500760054a40826b0442336400c93ff1b9e14a429a8108807700842f9802f03ea4a8c46c80e704d50086010801701a1001601e8059000a430a010c0d1015e0114010803b043a014411680570095014610e80f703ea22f431f8057049900860688369004202ca025c0f703ea18fc10f957507d500ee01d8aac808b03440fa80af0eda01143b5805106d201540258237001201fa02ac0f709aa1f7a028c1f501a21dac010c02105f20bfc09582a28097417415e8f5a808b03dc70982bd1d0500fe115802c80771e8c36088f6803b017c000809b0039005602d803f009648cc00a8051008a01840ea81710d4a00ec192879b0f321f543d6809102e20b4c2ce805480c30bec003404580c200240b88051002a48cc0224061802a2b3202dc01524662b5a028cadd002b00545cc81852466) (ReplayFast.packedGroup 4 0xe001800f01364a9c0084003800e000c0178005007a003ca67801d03c5002e0058a2a8023001c001817a801f001c001800d807a012a001c2ff005a001c001800d027e00aa006d6090006016c01186b3000e030c658800d011e0e341394003ac12003ca67825703f607e40008557046a1bec01180110c02193c00b92550cea028c9fd93f5004a000c163804d0071005e003800f046a5824a6786fb0022022c00080171b720ab4b064017ac12003ca6782350df6098c0088557000200bc582833900d2013a008c02300021acc1398b391052350c33a8252801f001c09d8cb1001a023c9a480b0801b000402a400b83be03ac546400781ee0044006800b043a001c00b8141005600c42948559162a01e40fc82630c32185c95380d5001e1164023827700ba05945aa8d110d0e00da007c00f0bb9005e0058529002200340038617002e004c02385ed0cea1eac30c8433043a4a9c0008369005a0274550401780220034003821d254e018c00d803100b600cc537840d08710046006800b000e0472005c00b00220034953821d000e000400b814128e24954015818f0146349c018849d00ba00b408582a905620c8a00bc00b001a05a40204011801605a4005800d24960102005c00d000e002c10e801f0022005c0a0802b006202d417a800d000e)) (q (ReplayFast.packedGroup 3 0x340018007031500360048007001a00f419b800100ad003600180070316012a004c0090017001c001815c8013001c004805300160024a678003000e062c060400b8012001c02990c5000e00bc00180b3000a3582004c003000e002406e8001000e090402b800c801303dc02f80988007001c001800f00124a9402f811b023214a400a82388013001c0078011004e0164001800900be00ec00994cf0bba0b2c005802a802b13ac00a4011801e000c00480070002046c08c85290472150c3ba400f801e0042009c003006900460018013001200740084013800600247d840118006002400f400f8026000c00492370095) (q (ReplayFast.packedGroup 1 0x1401e80010256049c2169141055e523c6dc4005801e0994a67800d0006001c0008b5b000a3584862400f801a00240038001009600f419b8054801b) (ReplayFast.packedGroup 0 0x3000e041400680090006001c00794cf0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32116 : (runProg 6 (evenMask 217) (s32116,get4 s32116 0) p32116).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6247 := (m.poolC false [18, 27] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6349 := (m.poolC false [23, 24] [30] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h26 h44 h76 h86 h88 h90 h94 h96 h102 h104 h108 h116
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u86 Z1528 86) 94) 96)
  have u78 := (R u96 (R u94 (R u86 Z1540 86) 94) 96)
  have u126 := (R u96 (R u94 (R u86 Z1541 86) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s32116 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3976 u76 76),Z7251,(R u1 Z3 1)⟩,⟨Z922,Z4885,Z922,Z922⟩,⟨Z2044,Z5466,Z2044,Z2044⟩,⟨Z2965,Z6727,Z2965,Z2965⟩⟩,⟨⟨Z161,(R Z4168 u78 78),(R Z7454 u104 104),Z161⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R Z4998 u76 76) u93 93),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2326,(R Z5651 u126 126),Z2326,Z2326⟩,⟨(R u63 Z3235 63),Z6846,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z365,Z4570,(R (R Z7681 u44 44) u108 108),Z365⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5121 u78 78),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u113 Z2529 113),(R Z5800 u102 102),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3458,(R (R Z6977 u44 44) u108 108),Z3458,Z3458⟩⟩,⟨⟨Z618,(R Z4763 u78 78),Z618,Z618⟩,⟨Z1873,Z5243,Z1873,Z1873⟩,⟨(R u49 Z2707 49),Z6139,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3684,Z7097,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4028,(R (R Z7278 u44 44) u108 108),(R u65 Z29 65)⟩,⟨Z972,(R Z4903 u126 126),Z972,Z972⟩,⟨Z2113,Z5491,Z2113,Z2113⟩,⟨Z3018,Z6747,Z3018,Z3018⟩⟩,⟨⟨(R Z192 u76 76),Z4214,(R (R (R Z7507 u44 44) u88 88) u108 108),(R Z192 u76 76)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5029 u76 76),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2351,(R (R (R Z5679 u93 93) u102 102) u126 126),Z2351,Z2351⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R Z6877 u44 44) u108 108),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4634,Z7758,(R u1 Z408 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5153 u78 78),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2549 49),Z5820,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3517,Z7012,Z3517,Z3517⟩⟩,⟨⟨(R Z695 u30 30),Z4800,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1926,Z5271,Z1926,Z1926⟩,⟨(R Z2776 u22 22),Z6311,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3763,Z7144,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4074 u76 76) u93 93),Z7320,(R u65 Z62 65)⟩,⟨(R u116 Z1016 116),(R Z4924 u76 76),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z2153,(R Z5588 u93 93),Z2153,Z2153⟩,⟨Z3071,Z6778,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z238 65),Z4362,(R (R (R Z7557 u44 44) u88 88) u108 108),(R u65 Z238 65)⟩,⟨(R (R u26 Z1311 26) u30 30),(R (R Z5053 u76 76) u126 126),(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨Z2375,(R Z5755 u102 102),Z2375,Z2375⟩,⟨Z3321,Z6909,Z3321,Z3321⟩⟩,⟨⟨(R u26 Z465 26),Z4696,(R (R Z7790 u44 44) u108 108),(R u26 Z465 26)⟩,⟨(R Z1763 u102 102),(R (R Z5171 u78 78) u126 126),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z5853,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3572,Z7040,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z744 79),Z4834,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1942,Z5296,Z1942,Z1942⟩,⟨(R u127 Z2841 127),Z6547,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3828,Z7176,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4120 u76 76) u126 126),Z7368,(R u1 Z104 1)⟩,⟨(R u86 Z1112 86),(R Z4963 u76 76),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R Z2185 u108 108),(R Z5621 u102 102),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u63 Z3127 63),Z6810,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4482 u93 93),(R (R Z7626 u44 44) u108 108),(R u15 Z320 15)⟩,⟨(R Z1392 u95 95),(R (R Z5090 u78 78) u93 93),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2477 u44 44),(R Z5778 u126 126),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3395,(R Z6947 u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z524 15),(R Z4744 u76 76),(R (R Z7836 u44 44) u108 108),(R u15 Z524 15)⟩,⟨Z1813,(R (R Z5189 u78 78) u126 126),Z1813,Z1813⟩,⟨(R u116 Z2687 116),Z6007,(R u116 Z2687 116),(R u116 Z2687 116)⟩,⟨Z3637,Z7062,Z3637,Z3637⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4864,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R Z2027 u104 104),Z5436,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u116 Z2896 116),(R (R Z6655 u44 44) u108 108),(R u116 Z2896 116),(R u116 Z2896 116)⟩,⟨Z3873,(R Z7214 u88 88),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3984,Z7256,(R u1 Z12 1)⟩,⟨Z948,Z4890,Z948,Z948⟩,⟨Z2048,Z5471,Z2048,Z2048⟩,⟨(R u26 Z2981 26),Z6732,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨Z167,(R Z4175 u78 78),(R (R Z7479 u44 44) u108 108),Z167⟩,⟨Z1188,(R (R Z5012 u76 76) u102 102),Z1188,Z1188⟩,⟨Z2330,(R Z5665 u93 93),Z2330,Z2330⟩,⟨(R u63 Z3241 63),(R Z6856 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z375,Z4582,(R (R Z7736 u44 44) u108 108),Z375⟩,⟨(R Z1471 u30 30),(R Z5125 u78 78),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2533 113),(R (R Z5806 u102 102) u126 126),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3464,Z6993,Z3464,Z3464⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4767 u78 78) u126 126),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1896,(R Z5248 u93 93),Z1896,Z1896⟩,⟨(R u113 Z2732 113),Z6167,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3697,(R (R Z7102 u44 44) u108 108),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4038,(R (R Z7285 u44 44) u108 108),(R u65 Z34 65)⟩,⟨Z978,(R (R (R Z4909 u76 76) u78 78) u93 93),Z978,Z978⟩,⟨Z2122,Z5496,Z2122,Z2122⟩,⟨(R u63 Z3036 63),(R Z6757 u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z200 1),Z4228,(R (R Z7524 u88 88) u104 104),(R u1 Z200 1)⟩,⟨(R Z1287 u93 93),(R (R Z5035 u76 76) u126 126),(R Z1287 u93 93),(R Z1287 u93 93)⟩,⟨Z2358,(R (R Z5692 u93 93) u126 126),Z2358,Z2358⟩,⟨(R u63 Z3269 63),Z6885,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4652,Z7764,(R u1 Z426 1)⟩,⟨Z1712,(R (R Z5157 u78 78) u102 102),Z1712,Z1712⟩,⟨(R u116 (R u113 Z2569 113) 116),Z5833,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3536,(R Z7018 u104 104),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z727 15),Z4805,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1930,(R Z5276 u126 126),Z1930,Z1930⟩,⟨(R u86 Z2783 86),(R Z6349 u88 88),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3771,(R Z7154 u104 104),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4086 u76 76) u102 102),Z7335,(R u65 Z66 65)⟩,⟨Z1038,(R Z4930 u76 76),Z1038,Z1038⟩,⟨Z2167,(R Z5595 u93 93),Z2167,Z2167⟩,⟨(R (R Z3095 u44 44) u52 52),(R (R Z6788 u44 44) u108 108),(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨Z249,Z4432,(R Z7571 u104 104),Z249⟩,⟨Z1364,(R Z5058 u78 78),Z1364,Z1364⟩,⟨Z2401,(R Z5759 u102 102),Z2401,Z2401⟩,⟨Z3327,Z6916,Z3327,Z3327⟩⟩,⟨⟨(R u26 Z475 26),(R Z4720 u126 126),(R (R Z7808 u44 44) u108 108),(R u26 Z475 26)⟩,⟨Z1783,(R Z5176 u78 78),Z1783,Z1783⟩,⟨(R u113 Z2633 113),(R Z5861 u126 126),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3579,(R Z7046 u104 104),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z751 79),(R Z4839 u93 93),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1950,(R Z5302 u126 126),Z1950,Z1950⟩,⟨(R u127 Z2850 127),Z6571,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3832,Z7187,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4138 u78 78),Z7376,(R u65 Z118 65)⟩,⟨(R u94 (R u86 Z1122 86) 94),(R Z4981 u76 76),(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,⟨(R Z2214 u44 44),Z5628,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3164 127),Z6817,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4496 u93 93),Z7648,(R u79 Z335 79)⟩,⟨(R u26 Z1397 26),(R Z5095 u78 78),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R (R Z2502 u104 104) u108 108),Z5784,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3432,(R (R (R Z6954 u44 44) u88 88) u108 108),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z551 79),(R Z4748 u76 76),(R (R Z7848 u44 44) u108 108),(R u79 Z551 79)⟩,⟨Z1818,Z5209,Z1818,Z1818⟩,⟨(R u116 Z2691 116),Z6035,(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3644,Z7069,Z3644,Z3644⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4868 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2032,Z5441,Z2032,Z2032⟩,⟨(R u49 Z2921 49),(R (R Z6683 u44 44) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3877,(R Z7220 u104 104),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4004 u93 93),(R Z7265 u104 104),(R u65 Z21 65)⟩,⟨Z961,Z4894,Z961,Z961⟩,⟨Z2052,(R Z5475 u102 102),Z2052,Z2052⟩,⟨Z2994,Z6736,Z2994,Z2994⟩⟩,⟨⟨Z179,(R Z4182 u78 78),(R Z7491 u88 88),Z179⟩,⟨(R (R Z1204 u22 22) u32 32),(R Z5019 u76 76),(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨Z2341,(R Z5670 u93 93),Z2341,Z2341⟩,⟨(R u127 Z3248 127),(R (R (R Z6864 u44 44) u104 104) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z379,(R Z4594 u102 102),Z7746,Z379⟩,⟨(R u96 (R u94 Z1644 94) 96),(R (R Z5131 u78 78) u93 93),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨(R u113 Z2537 113),(R (R Z5810 u102 102) u126 126),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3491,Z6997,Z3491,Z3491⟩⟩,⟨⟨(R (R Z669 u78 78) u93 93),Z4774,(R (R Z669 u78 78) u93 93),(R (R Z669 u78 78) u93 93)⟩,⟨Z1913,(R Z5253 u93 93),Z1913,Z1913⟩,⟨(R u113 Z2743 113),Z6211,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3739,Z7117,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4046 u126 126),(R Z7300 u104 104),(R u1 Z38 1)⟩,⟨Z987,(R (R Z4914 u76 76) u78 78),Z987,Z987⟩,⟨Z2135,Z5500,Z2135,Z2135⟩,⟨(R u127 Z3050 127),Z6763,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z218,Z4248,(R Z7530 u88 88),Z218⟩,⟨(R u26 Z1296 26),(R Z5040 u76 76),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2362,(R Z5702 u93 93),Z2362,Z2362⟩,⟨(R u127 Z3296 127),Z6895,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4662,(R (R Z7771 u44 44) u108 108),(R u65 Z440 65)⟩,⟨Z1735,(R (R Z5161 u78 78) u102 102),Z1735,Z1735⟩,⟨(R u113 Z2573 113),(R Z5837 u126 126),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3546,(R (R Z7027 u44 44) u108 108),Z3546,Z3546⟩⟩,⟨⟨(R u15 Z732 15),Z4809,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1934,(R Z5281 u102 102),Z1934,Z1934⟩,⟨(R u63 Z2808 63),(R Z6399 u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3791,Z7159,Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4094 u76 76),Z7342,(R u65 Z70 65)⟩,⟨(R u86 Z1052 86),(R (R Z4936 u76 76) u126 126),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2171,Z5610,Z2171,Z2171⟩,⟨Z3101,(R Z6796 u88 88),Z3101,Z3101⟩⟩,⟨⟨(R Z271 u22 22),Z4454,Z7596,(R Z271 u22 22)⟩,⟨Z1371,(R (R Z5064 u78 78) u102 102),Z1371,Z1371⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5767 u126 126),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3359,Z6924,Z3359,Z3359⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z4733 u76 76) u78 78),(R (R (R Z7818 u44 44) u104 104) u108 108),(R (R Z507 u76 76) u78 78)⟩,⟨Z1796,(R Z5180 u78 78),Z1796,Z1796⟩,⟨(R u116 Z2679 116),Z5869,(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3594,Z7052,Z3594,Z3594⟩⟩,⟨⟨(R u15 Z759 15),(R Z4845 u93 93),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2001,Z5308,Z2001,Z2001⟩,⟨Z2874,Z6595,Z2874,Z2874⟩,⟨Z3858,(R Z7203 u88 88),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4150 u78 78),Z7387,(R u65 Z129 65)⟩,⟨Z1133,(R Z4988 u76 76),Z1133,Z1133⟩,⟨(R Z2236 u108 108),Z5639,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3199 u30 30),(R (R Z6824 u44 44) u108 108),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4506 u93 93),(R (R Z7662 u44 44) u108 108),(R u79 Z344 79)⟩,⟨(R u26 Z1408 26),(R Z5099 u78 78),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u49 Z2510 49),(R Z5788 u126 126),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3437,Z6959,Z3437,Z3437⟩⟩,⟨⟨(R Z562 u76 76),(R Z4753 u78 78),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1831,Z5215,Z1831,Z1831⟩,⟨(R u116 Z2695 116),(R (R Z6083 u44 44) u108 108),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3661,(R Z7083 u88 88),Z3661,Z3661⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4872 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2036,(R Z5447 u93 93),Z2036,Z2036⟩,⟨(R u113 Z2946 113),Z6713,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3881,(R Z7231 u104 104),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4018,(R (R (R Z7273 u44 44) u104 104) u108 108),(R u65 Z25 65)⟩,⟨Z967,Z4899,Z967,Z967⟩,⟨Z2108,(R (R Z5480 u102 102) u126 126),Z2108,Z2108⟩,⟨(R (R Z3014 u90 90) u126 126),(R Z6741 u104 104),(R (R Z3014 u90 90) u126 126),(R (R Z3014 u90 90) u126 126)⟩⟩,⟨⟨(R Z188 u76 76),Z4194,(R Z7502 u88 88),(R Z188 u76 76)⟩,⟨(R u26 Z1236 26),(R (R Z5025 u76 76) u102 102),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2345,(R (R Z5675 u93 93) u102 102),Z2345,Z2345⟩,⟨(R u127 Z3254 127),(R (R Z6869 u44 44) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4610 u102 102),(R Z7752 u104 104),(R Z401 u104 104)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5148 u78 78) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2541,(R Z5814 u102 102),Z2541,Z2541⟩,⟨Z3500,(R (R Z7004 u44 44) u108 108),Z3500,Z3500⟩⟩,⟨⟨Z689,Z4780,Z689,Z689⟩,⟨(R Z1920 u102 102),(R (R Z5257 u93 93) u126 126),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2753,Z6255,Z2753,Z2753⟩,⟨Z3759,Z7133,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4054 u76 76),(R (R Z7313 u88 88) u104 104),(R u1 Z42 1)⟩,⟨(R u116 Z1006 116),(R (R Z4918 u76 76) u78 78),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2143,(R Z5505 u126 126),Z2143,Z2143⟩,⟨(R u127 Z3061 127),Z6771,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4322 u93 93),(R (R Z7548 u88 88) u104 104),(R u65 Z227 65)⟩,⟨(R u26 Z1303 26),(R Z5048 u76 76),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2366,(R (R Z5706 u93 93) u126 126),Z2366,Z2366⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z6903 u88 88),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4680,(R Z7781 u104 104),(R u65 Z449 65)⟩,⟨(R Z1759 u102 102),(R Z5166 u78 78),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2577 113),Z5847,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3563,Z7036,Z3563,Z3563⟩⟩,⟨⟨(R u15 Z739 15),Z4828,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1938,Z5288,Z1938,Z1938⟩,⟨(R u63 Z2826 63),Z6455,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3817,(R (R Z7166 u44 44) u108 108),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4100 u76 76),(R (R Z7357 u44 44) u108 108),(R u1 Z90 1)⟩,⟨(R u86 Z1108 86),(R (R Z4957 u76 76) u102 102),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2181,Z5615,Z2181,Z2181⟩,⟨(R u116 Z3112 116),(R Z6805 u88 88),(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4468 u126 126),(R Z7617 u104 104),(R u86 Z285 86)⟩,⟨Z1382,(R Z5070 u78 78),Z1382,Z1382⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5772,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3378,Z6931,Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R (R Z4739 u76 76) u93 93),(R Z7828 u104 104),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z1800,(R Z5185 u78 78),Z1800,Z1800⟩,⟨(R u116 Z2683 116),Z5959,(R u116 Z2683 116),(R u116 Z2683 116)⟩,⟨Z3620,Z7056,Z3620,Z3620⟩⟩,⟨⟨(R u15 Z765 15),(R Z4859 u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2019,(R Z5312 u126 126),Z2019,Z2019⟩,⟨Z2883,Z6615,Z2883,Z2883⟩,⟨Z3863,(R Z7209 u88 88),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z147,(R Z4158 u78 78),(R (R (R Z7406 u44 44) u88 88) u108 108),Z147⟩,⟨Z1167,(R (R (R Z4993 u76 76) u93 93) u102 102),Z1167,Z1167⟩,⟨Z2241,Z5647,Z2241,Z2241⟩,⟨(R Z3203 u30 30),Z6840,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z354,(R Z4554 u102 102),(R Z7669 u104 104),Z354⟩,⟨(R u96 Z1425 96),(R Z5117 u78 78),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u113 Z2525 113),(R Z5794 u102 102),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3452,Z6972,Z3452,Z3452⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4759 u78 78) u102 102),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u116 Z1854 116),(R Z5235 u93 93),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2699 116),(R Z6115 u88 88),(R u116 Z2699 116),(R u116 Z2699 116)⟩,⟨Z3677,(R Z7091 u88 88),Z3677,Z3677⟩⟩,⟨⟨(R u86 Z902 86),Z4876,(R u86 Z902 86),(R u86 Z902 86)⟩,⟨Z2040,(R Z5451 u93 93),Z2040,Z2040⟩,⟨(R u113 Z2955 113),Z6719,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨(R Z3903 u78 78),Z7236,(R Z3903 u78 78),(R Z3903 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3978 u78 78),(R (R Z7252 u44 44) u108 108),(R u1 Z4 1)⟩,⟨Z938,Z4886,Z938,Z938⟩,⟨Z2045,Z5468,Z2045,Z2045⟩,⟨(R u26 Z2972 26),Z6729,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨Z164,(R Z4172 u78 78),(R Z7461 u104 104),Z164⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z4999 u76 76) u93 93),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2327,(R Z5652 u126 126),Z2327,Z2327⟩,⟨(R u63 Z3237 63),Z6847,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z366,Z4574,Z7684,Z366⟩,⟨Z1467,(R Z5122 u78 78),Z1467,Z1467⟩,⟨(R u113 Z2530 113),(R (R Z5801 u102 102) u126 126),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3460,Z6978,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z619 15),(R Z4764 u78 78),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1892,Z5244,Z1892,Z1892⟩,⟨(R u49 Z2719 49),Z6147,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3686,Z7098,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4032,Z7279,(R u65 Z30 65)⟩,⟨Z973,(R (R Z4904 u76 76) u78 78),Z973,Z973⟩,⟨Z2115,Z5492,Z2115,Z2115⟩,⟨(R u63 Z3024 63),(R Z6750 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z193 u76 76),Z4216,(R Z7510 u88 88),(R Z193 u76 76)⟩,⟨(R (R Z1283 u90 90) u93 93),(R Z5032 u76 76),(R (R Z1283 u90 90) u93 93),(R (R Z1283 u90 90) u93 93)⟩,⟨Z2352,(R Z5683 u93 93),Z2352,Z2352⟩,⟨(R u63 Z3265 63),Z6879,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4636,(R (R Z7759 u44 44) u108 108),(R u1 Z411 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5154 u78 78),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2550 49),Z5824,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3519,Z7014,Z3519,Z3519⟩⟩,⟨⟨(R Z696 u30 30),(R Z4801 u93 93),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1927,Z5273,Z1927,Z1927⟩,⟨(R Z2777 u22 22),(R (R Z6331 u44 44) u108 108),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3764,Z7150,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4076 u76 76) u93 93),Z7324,(R u65 Z63 65)⟩,⟨(R Z1017 u88 88),(R (R Z4925 u76 76) u93 93),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2154,(R (R Z5589 u93 93) u102 102),Z2154,Z2154⟩,⟨(R (R Z3092 u44 44) u52 52),Z6780,(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4366 u126 126),(R (R (R Z7559 u44 44) u88 88) u108 108),(R u65 Z239 65)⟩,⟨Z1341,(R Z5054 u76 76),Z1341,Z1341⟩,⟨(R (R Z2396 u78 78) u102 102),(R Z5756 u102 102),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨Z3324,(R Z6910 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u26 Z471 26),Z4710,(R (R (R Z7798 u44 44) u104 104) u108 108),(R u26 Z471 26)⟩,⟨Z1765,(R Z5172 u78 78),Z1765,Z1765⟩,⟨(R u116 (R u113 Z2623 113) 116),Z5857,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3574,Z7041,Z3574,Z3574⟩⟩,⟨⟨(R u79 Z746 79),Z4835,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1943,(R Z5297 u126 126),Z1943,Z1943⟩,⟨(R u127 Z2846 127),(R (R Z6551 u44 44) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3829,(R Z7181 u104 104),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4122 u78 78),(R Z7370 u104 104),(R u65 Z115 65)⟩,⟨(R u94 (R u86 Z1119 86) 94),(R Z4964 u76 76),(R u94 (R u86 Z1119 86) 94),(R u94 (R u86 Z1119 86) 94)⟩,⟨(R Z2186 u108 108),(R Z5622 u102 102),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 Z3128 63),(R Z6811 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4484 u93 93),Z7644,(R u79 Z328 79)⟩,⟨(R Z1393 u95 95),(R Z5092 u78 78),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2478,Z5779,Z2478,Z2478⟩,⟨Z3397,(R Z6949 u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z529 15),(R Z4745 u76 76),Z7839,(R u15 Z529 15)⟩,⟨Z1814,(R Z5190 u78 78),Z1814,Z1814⟩,⟨(R u116 Z2688 116),(R (R Z6011 u44 44) u108 108),(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3639,(R (R Z7063 u44 44) u108 108),Z3639,Z3639⟩⟩,⟨⟨Z811,Z4865,Z811,Z811⟩,⟨(R Z2028 u104 104),Z5437,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2909 u88 88) u104 104),Z6667,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,⟨Z3874,Z7215,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3998,(R Z7258 u104 104),(R u1 Z18 1)⟩,⟨Z950,Z4891,Z950,Z950⟩,⟨Z2049,(R Z5472 u126 126),Z2049,Z2049⟩,⟨Z2982,Z6733,Z2982,Z2982⟩⟩,⟨⟨Z173,(R Z4176 u78 78),(R (R Z7481 u44 44) u108 108),Z173⟩,⟨Z1189,(R Z5013 u76 76),Z1189,Z1189⟩,⟨Z2331,(R Z5667 u93 93),Z2331,Z2331⟩,⟨(R u63 Z3242 63),(R (R Z6858 u44 44) u108 108),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z376,(R Z4588 u126 126),(R Z7741 u104 104),Z376⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5126 u78 78) u126 126),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2534 113),(R Z5807 u102 102),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3465,(R Z6994 u104 104),Z3465,Z3465⟩⟩,⟨⟨Z643,Z4769,Z643,Z643⟩,⟨Z1897,(R (R Z5249 u93 93) u102 102),Z1897,Z1897⟩,⟨(R u113 Z2733 113),(R Z6179 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3701,Z7106,Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z35,Z4040,(R (R Z7286 u44 44) u108 108),Z35⟩,⟨Z981,(R (R Z4911 u76 76) u78 78),Z981,Z981⟩,⟨Z2125,Z5497,Z2125,Z2125⟩,⟨(R u63 Z3037 63),(R (R Z6759 u44 44) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z201 1),Z4232,(R (R (R Z7526 u44 44) u88 88) u108 108),(R u1 Z201 1)⟩,⟨(R u26 Z1290 26),(R Z5036 u76 76),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2359,(R Z5694 u93 93),Z2359,Z2359⟩,⟨(R u63 Z3270 63),(R Z6887 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z429,Z4656,Z7765,Z429⟩,⟨Z1723,(R (R Z5158 u78 78) u102 102),Z1723,Z1723⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z5834 u126 126),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3539,(R Z7020 u104 104),Z3539,Z3539⟩⟩,⟨⟨(R u15 Z728 15),Z4806,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1931,(R Z5277 u102 102),Z1931,Z1931⟩,⟨(R u86 Z2792 86),(R Z6363 u88 88),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3773,(R Z7156 u104 104),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4088 u76 76) u102 102),(R Z7336 u104 104),(R u65 Z67 65)⟩,⟨(R Z1045 u22 22),(R Z4933 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2168,(R Z5596 u93 93),Z2168,Z2168⟩,⟨(R (R Z3096 u44 44) u52 52),Z6791,(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨Z258,Z4440,(R (R Z7573 u44 44) u108 108),Z258⟩,⟨Z1366,(R Z5060 u78 78),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5760 u102 102) u126 126),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3351,Z6917,Z3351,Z3351⟩⟩,⟨⟨(R u26 Z476 26),(R Z4726 u126 126),(R (R Z7810 u44 44) u108 108),(R u26 Z476 26)⟩,⟨Z1787,(R (R Z5177 u78 78) u126 126),Z1787,Z1787⟩,⟨(R u113 Z2635 113),Z5863,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3589,Z7047,Z3589,Z3589⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4840 u93 93) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1977,Z5303,Z1977,Z1977⟩,⟨(R u127 Z2852 127),Z6579,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3847,(R Z7195 u104 104),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4140 u78 78),(R (R (R Z7378 u44 44) u104 104) u108 108),(R u65 Z126 65)⟩,⟨(R (R u86 Z1125 86) u88 88),(R (R Z4982 u76 76) u102 102),(R (R u86 Z1125 86) u88 88),(R (R u86 Z1125 86) u88 88)⟩,⟨Z2229,Z5632,Z2229,Z2229⟩,⟨(R (R Z3175 u93 93) u126 126),Z6819,(R (R Z3175 u93 93) u126 126),(R (R Z3175 u93 93) u126 126)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4498 u93 93),Z7650,(R u79 Z340 79)⟩,⟨(R u26 Z1398 26),(R Z5096 u78 78),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R Z2504 u104 104),(R Z5785 u126 126),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3433,(R Z6955 u88 88),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z555 79),(R Z4749 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1819,(R Z5210 u93 93),Z1819,Z1819⟩,⟨(R u116 Z2692 116),Z6055,(R u116 Z2692 116),(R u116 Z2692 116)⟩,⟨Z3645,(R (R Z7077 u44 44) u108 108),Z3645,Z3645⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4869 u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2033,(R Z5442 u126 126),Z2033,Z2033⟩,⟨(R u49 Z2932 49),(R (R Z6684 u44 44) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3878,(R (R Z7222 u44 44) u108 108),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4012,(R (R Z7267 u44 44) u108 108),(R u65 Z22 65)⟩,⟨Z964,Z4895,Z964,Z964⟩,⟨Z2053,(R Z5477 u102 102),Z2053,Z2053⟩,⟨Z3005,Z6738,Z3005,Z3005⟩⟩,⟨⟨Z180,(R Z4184 u78 78),(R (R Z7494 u88 88) u104 104),Z180⟩,⟨(R Z1205 u22 22),(R (R Z5020 u76 76) u126 126),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2342,(R (R Z5671 u93 93) u126 126),Z2342,Z2342⟩,⟨(R u127 Z3249 127),(R Z6865 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z380,(R Z4596 u102 102),Z7747,Z380⟩,⟨(R u96 (R u94 Z1645 94) 96),(R (R Z5135 u78 78) u93 93),(R u96 (R u94 Z1645 94) 96),(R u96 (R u94 Z1645 94) 96)⟩,⟨(R u113 Z2538 113),(R Z5811 u102 102),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3495,Z6999,Z3495,Z3495⟩⟩,⟨⟨Z676,(R Z4775 u102 102),Z676,Z676⟩,⟨Z1917,(R Z5254 u93 93),Z1917,Z1917⟩,⟨(R u113 Z2744 113),(R (R Z6215 u44 44) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3746,Z7129,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4048 u126 126),(R Z7307 u88 88),(R u1 Z39 1)⟩,⟨(R Z996 u52 52),(R (R Z4915 u76 76) u78 78),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z2136,(R Z5502 u126 126),Z2136,Z2136⟩,⟨(R u127 Z3051 127),(R Z6765 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4250 u126 126),(R (R (R Z7534 u44 44) u88 88) u108 108),(R u65 Z221 65)⟩,⟨(R u26 Z1297 26),(R (R Z5041 u76 76) u126 126),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2363,(R Z5703 u93 93),Z2363,Z2363⟩,⟨(R u127 (R u96 Z3297 96) 127),(R (R Z6896 u44 44) u108 108),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4668,(R (R (R Z7777 u44 44) u104 104) u108 108),(R u65 Z441 65)⟩,⟨Z1736,(R (R Z5162 u78 78) u102 102),Z1736,Z1736⟩,⟨(R u113 Z2574 113),Z5839,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3547,(R (R Z7029 u44 44) u108 108),Z3547,Z3547⟩⟩,⟨⟨(R u15 Z734 15),Z4810,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1935,(R Z5282 u102 102),Z1935,Z1935⟩,⟨(R u63 Z2811 63),Z6403,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3813,Z7162,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4095 u76 76),Z7354,(R u65 Z71 65)⟩,⟨(R u86 Z1053 86),(R Z4953 u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2172,Z5612,Z2172,Z2172⟩,⟨(R u116 Z3106 116),(R (R Z6799 u88 88) u104 104),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R Z272 u22 22),Z4458,(R (R Z7600 u44 44) u108 108),(R Z272 u22 22)⟩,⟨Z1375,(R Z5066 u78 78),Z1375,Z1375⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5769,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3365,(R Z6925 u104 104),Z3365,Z3365⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R Z4734 u76 76),(R (R (R Z7823 u44 44) u104 104) u108 108),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨Z1797,(R Z5181 u78 78),Z1797,Z1797⟩,⟨(R u116 Z2680 116),(R Z5870 u126 126),(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3595,Z7053,Z3595,Z3595⟩⟩,⟨⟨(R u15 Z760 15),(R Z4846 u93 93),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2002,(R Z5309 u126 126),Z2002,Z2002⟩,⟨Z2875,Z6607,Z2875,Z2875⟩,⟨Z3859,(R Z7205 u88 88),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4152 u78 78),(R (R Z7388 u44 44) u108 108),(R u65 Z130 65)⟩,⟨Z1153,(R Z4989 u76 76),Z1153,Z1153⟩,⟨(R Z2237 u108 108),Z5640,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3200 u30 30),Z6827,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4508 u93 93),Z7665,(R u79 Z346 79)⟩,⟨(R u26 Z1409 26),(R Z5100 u78 78),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u49 Z2514 49),(R Z5789 u102 102),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3439,Z6961,Z3439,Z3439⟩⟩,⟨⟨Z579,(R Z4755 u78 78),Z579,Z579⟩,⟨(R (R Z1843 u44 44) u52 52),Z5218,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u116 Z2696 116),(R (R Z6084 u44 44) u108 108),(R u116 Z2696 116),(R u116 Z2696 116)⟩,⟨Z3663,(R Z7085 u88 88),Z3663,Z3663⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4873 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2037,(R Z5448 u93 93),Z2037,Z2037⟩,⟨(R u113 Z2947 113),Z6714,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3882,Z7232,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4020,(R Z7274 u104 104),(R u65 Z26 65)⟩,⟨Z969,(R Z4900 u126 126),Z969,Z969⟩,⟨Z2109,Z5481,Z2109,Z2109⟩,⟨(R Z3015 u90 90),Z6742,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R Z189 u76 76),Z4202,(R Z7503 u88 88),(R Z189 u76 76)⟩,⟨(R u26 Z1241 26),(R (R Z5026 u76 76) u102 102),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2347,(R (R Z5676 u93 93) u102 102),Z2347,Z2347⟩,⟨(R u127 Z3255 127),Z6873,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4612 u102 102),(R Z7753 u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5149 u78 78),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2546 49),(R (R Z5815 u102 102) u126 126),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3501,Z7008,Z3501,Z3501⟩⟩,⟨⟨(R Z692 u30 30),Z4781,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z1922 u102 102),(R Z5268 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2755,(R (R Z6275 u44 44) u108 108),Z2755,Z2755⟩,⟨Z3760,Z7135,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4062 u76 76),(R (R (R Z7315 u44 44) u88 88) u108 108),(R u1 Z43 1)⟩,⟨Z1010,(R (R Z4919 u76 76) u78 78),Z1010,Z1010⟩,⟨Z2144,Z5506,Z2144,Z2144⟩,⟨(R u127 Z3062 127),(R (R Z6774 u44 44) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4332,(R (R Z7550 u88 88) u104 104),(R u65 Z232 65)⟩,⟨(R u26 Z1304 26),(R (R Z5050 u76 76) u126 126),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2367,(R (R Z5707 u93 93) u126 126),Z2367,Z2367⟩,⟨Z3317,Z6904,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z450 65),Z4688,(R (R Z7782 u44 44) u108 108),(R u65 Z450 65)⟩,⟨(R Z1760 u102 102),(R Z5168 u78 78),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2610 49),(R Z5849 u126 126),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3564,Z7037,Z3564,Z3564⟩⟩,⟨⟨(R u15 Z741 15),(R Z4829 u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1939,Z5289,Z1939,Z1939⟩,⟨(R u127 Z2834 127),Z6463,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3823,Z7169,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4106 u76 76),Z7360,(R u1 Z91 1)⟩,⟨(R u86 Z1109 86),(R Z4958 u76 76),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨Z2182,(R Z5616 u126 126),Z2182,Z2182⟩,⟨(R u116 Z3115 116),Z6806,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4474 u93 93),Z7622,(R (R Z295 u78 78) u102 102)⟩,⟨(R Z1388 u95 95),(R Z5071 u78 78),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2454,(R Z5773 u126 126),Z2454,Z2454⟩,⟨Z3380,(R Z6939 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z512,(R Z4741 u76 76),(R Z7829 u104 104),Z512⟩,⟨Z1808,(R (R Z5186 u78 78) u126 126),Z1808,Z1808⟩,⟨(R u116 Z2684 116),Z5963,(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3632,Z7058,Z3632,Z3632⟩⟩,⟨⟨(R u15 Z767 15),Z4860,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2022,(R Z5431 u93 93),Z2022,Z2022⟩,⟨(R Z2884 u52 52),Z6623,(R Z2884 u52 52),(R Z2884 u52 52)⟩,⟨Z3864,(R (R (R Z7210 u44 44) u88 88) u108 108),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z158,(R Z4160 u78 78),(R (R Z7429 u44 44) u108 108),Z158⟩,⟨Z1168,(R (R Z4994 u76 76) u93 93),Z1168,Z1168⟩,⟨Z2295,Z5648,Z2295,Z2295⟩,⟨(R u63 Z3232 63),(R Z6841 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z356,(R Z4556 u102 102),(R Z7672 u104 104),Z356⟩,⟨(R u96 Z1427 96),(R (R Z5118 u78 78) u102 102),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u113 Z2526 113),(R (R Z5795 u102 102) u126 126),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3454,Z6973,Z3454,Z3454⟩⟩,⟨⟨(R Z589 u44 44),(R Z4760 u78 78),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u116 Z1860 116),Z5237,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2700,Z6123,Z2700,Z2700⟩,⟨Z3680,(R Z7093 u88 88),Z3680,Z3680⟩⟩,⟨⟨(R u86 Z903 86),Z4879,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z2041,(R Z5452 u93 93),Z2041,Z2041⟩,⟨(R u113 Z2956 113),Z6721,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨(R Z3927 u93 93),Z7237,(R Z3927 u93 93),(R Z3927 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3980 u78 78),Z7253,(R u1 Z5 1)⟩,⟨Z940,Z4887,Z940,Z940⟩,⟨Z2046,Z5469,Z2046,Z2046⟩,⟨Z2977,Z6730,Z2977,Z2977⟩⟩,⟨⟨Z165,(R Z4173 u78 78),(R (R (R Z7469 u44 44) u104 104) u108 108),Z165⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R Z5000 u76 76) u93 93),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2328,(R (R Z5663 u93 93) u102 102),Z2328,Z2328⟩,⟨(R u63 Z3238 63),(R (R Z6851 u44 44) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z369,Z4576,Z7687,Z369⟩,⟨(R Z1469 u30 30),(R Z5123 u78 78),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2531 113),(R Z5803 u102 102),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3462,Z6980,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z621 15),(R Z4765 u78 78),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1893,Z5245,Z1893,Z1893⟩,⟨(R u113 Z2727 113),(R (R Z6151 u44 44) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3690,(R Z7100 u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4034,Z7282,(R u65 Z31 65)⟩,⟨Z975,(R (R Z4906 u76 76) u78 78),Z975,Z975⟩,⟨Z2116,(R Z5493 u126 126),Z2116,Z2116⟩,⟨(R u63 Z3025 63),Z6751,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z194,(R Z4218 u102 102),(R Z7511 u88 88),Z194⟩,⟨(R Z1285 u90 90),(R Z5033 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2356,(R Z5689 u93 93),Z2356,Z2356⟩,⟨(R u63 Z3266 63),Z6883,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4644,(R (R Z7761 u44 44) u108 108),(R u1 Z414 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5155 u78 78),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2551 49),Z5828,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3524,Z7015,Z3524,Z3524⟩⟩,⟨⟨(R Z697 u30 30),Z4803,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1928,Z5274,Z1928,Z1928⟩,⟨(R Z2778 u22 22),Z6335,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3765,Z7151,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4082 u76 76),Z7331,(R u65 Z64 65)⟩,⟨Z1023,(R Z4927 u76 76),Z1023,Z1023⟩,⟨Z2155,(R Z5591 u93 93),Z2155,Z2155⟩,⟨(R Z3093 u52 52),Z6781,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨Z244,(R Z4424 u93 93),(R (R (R Z7560 u44 44) u88 88) u108 108),Z244⟩,⟨Z1362,(R (R Z5055 u76 76) u126 126),Z1362,Z1362⟩,⟨(R (R (R Z2398 u78 78) u102 102) u126 126),(R Z5757 u102 102),(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R (R Z2398 u78 78) u102 102) u126 126)⟩,⟨Z3325,(R (R Z6912 u44 44) u108 108),Z3325,Z3325⟩⟩,⟨⟨Z472,Z4714,(R Z7799 u104 104),Z472⟩,⟨Z1770,(R Z5174 u78 78),Z1770,Z1770⟩,⟨(R u116 (R u113 Z2624 113) 116),Z5858,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3575,Z7043,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z747 79),Z4836,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1944,Z5299,Z1944,Z1944⟩,⟨(R u127 Z2847 127),Z6555,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3830,(R (R Z7183 u44 44) u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4124 u78 78),(R (R Z7372 u44 44) u108 108),(R u65 Z116 65)⟩,⟨(R u94 (R u86 Z1120 86) 94),(R (R Z4965 u76 76) u126 126),(R u94 (R u86 Z1120 86) 94),(R u94 (R u86 Z1120 86) 94)⟩,⟨Z2187,(R Z5623 u102 102),Z2187,Z2187⟩,⟨(R u63 Z3140 63),(R (R Z6813 u44 44) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4488 u93 93),(R Z7645 u104 104),(R u79 Z331 79)⟩,⟨Z1394,(R (R Z5093 u78 78) u102 102),Z1394,Z1394⟩,⟨(R Z2479 u44 44),Z5780,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3399,(R Z6951 u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z531 15),(R Z4746 u76 76),(R (R Z7844 u44 44) u108 108),(R u15 Z531 15)⟩,⟨Z1815,(R (R Z5191 u78 78) u126 126),Z1815,Z1815⟩,⟨(R u116 Z2689 116),Z6015,(R u116 Z2689 116),(R u116 Z2689 116)⟩,⟨Z3641,Z7067,Z3641,Z3641⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4866,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2029,Z5438,Z2029,Z2029⟩,⟨Z2912,(R (R Z6675 u44 44) u108 108),Z2912,Z2912⟩,⟨Z3875,Z7217,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4000,(R (R Z7260 u44 44) u108 108),(R u65 Z19 65)⟩,⟨Z951,Z4892,Z951,Z951⟩,⟨Z2050,(R Z5473 u102 102),Z2050,Z2050⟩,⟨(R u26 Z2984 26),(R Z6734 u88 88),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z174,(R Z4178 u78 78),Z7484,Z174⟩,⟨Z1192,(R Z5017 u76 76),Z1192,Z1192⟩,⟨Z2338,(R Z5668 u93 93),Z2338,Z2338⟩,⟨(R u63 Z3244 63),Z6861,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z377,(R Z4590 u102 102),(R (R Z7743 u44 44) u108 108),Z377⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5128 u78 78) u93 93),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2535 113),(R Z5808 u102 102),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3488,Z6995,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z657 79),Z4771,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1911,(R Z5251 u93 93),Z1911,Z1911⟩,⟨(R u113 Z2738 113),Z6185,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3703,(R Z7111 u104 104),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4042,Z7288,(R u1 Z36 1)⟩,⟨Z982,(R (R (R Z4912 u76 76) u78 78) u102 102),Z982,Z982⟩,⟨Z2133,(R Z5498 u126 126),Z2133,Z2133⟩,⟨(R u127 Z3045 127),Z6760,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z212 1),Z4238,(R Z7527 u88 88),(R u1 Z212 1)⟩,⟨(R u26 Z1291 26),(R Z5038 u76 76),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2360,(R Z5698 u93 93),Z2360,Z2360⟩,⟨(R u63 Z3272 63),Z6891,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4658,Z7768,(R u65 Z434 65)⟩,⟨Z1733,(R (R Z5159 u78 78) u102 102),Z1733,Z1733⟩,⟨(R u116 (R u113 Z2571 113) 116),Z5835,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3540,(R Z7021 u104 104),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z730 15),Z4807,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1932,(R Z5278 u102 102),Z1932,Z1932⟩,⟨(R (R Z2800 u102 102) u126 126),(R Z6387 u88 88),(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩,⟨Z3774,(R Z7157 u104 104),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4092 u76 76),(R (R Z7338 u44 44) u108 108),(R u65 Z68 65)⟩,⟨(R Z1046 u22 22),(R Z4934 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2169,(R Z5608 u102 102),Z2169,Z2169⟩,⟨(R (R Z3097 u44 44) u52 52),(R Z6793 u88 88),(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨Z262,Z4444,Z7574,Z262⟩,⟨Z1369,(R (R Z5061 u78 78) u93 93),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5764,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3352,Z6920,Z3352,Z3352⟩⟩,⟨⟨(R u26 Z478 26),(R Z4730 u126 126),Z7813,(R u26 Z478 26)⟩,⟨Z1788,(R Z5178 u78 78),Z1788,Z1788⟩,⟨(R u113 Z2636 113),Z5864,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3591,(R (R Z7048 u44 44) u108 108),Z3591,Z3591⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4842 u93 93),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1978,Z5304,Z1978,Z1978⟩,⟨Z2855,(R (R Z6583 u44 44) u108 108),Z2855,Z2855⟩,⟨Z3848,(R (R Z7197 u44 44) u108 108),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4142 u78 78) u93 93),(R Z7379 u104 104),(R u65 Z127 65)⟩,⟨Z1129,(R Z4984 u76 76),Z1129,Z1129⟩,⟨Z2230,Z5634,Z2230,Z2230⟩,⟨Z3194,Z6821,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z341 79),(R Z4500 u93 93),(R Z7653 u104 104),(R u79 Z341 79)⟩,⟨Z1402,(R Z5097 u78 78),Z1402,Z1402⟩,⟨(R (R Z2505 u104 104) u108 108),Z5786,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3434,(R Z6957 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4750 u76 76) u126 126),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1822,Z5212,Z1822,Z1822⟩,⟨(R u116 Z2693 116),Z6063,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3647,Z7081,Z3647,Z3647⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4870 u102 102),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2034,(R Z5444 u93 93),Z2034,Z2034⟩,⟨(R u113 Z2940 113),(R (R Z6687 u44 44) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3879,Z7228,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4014 u102 102),Z7268,(R u65 Z23 65)⟩,⟨Z965,(R Z4897 u126 126),Z965,Z965⟩,⟨Z2104,(R Z5478 u102 102),Z2104,Z2104⟩,⟨(R Z3012 u126 126),Z6739,(R Z3012 u126 126),(R Z3012 u126 126)⟩⟩,⟨⟨Z183,(R (R Z4186 u78 78) u126 126),(R (R (R Z7496 u44 44) u88 88) u108 108),Z183⟩,⟨(R (R Z1208 u22 22) u32 32),(R (R Z5021 u76 76) u102 102),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2343,(R (R Z5672 u93 93) u102 102),Z2343,Z2343⟩,⟨(R u127 Z3250 127),(R Z6867 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z390,(R Z4606 u102 102),(R (R (R Z7749 u44 44) u104 104) u108 108),Z390⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R (R Z5136 u78 78) u93 93),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u113 Z2539 113),(R Z5812 u102 102),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3496,Z7000,Z3496,Z3496⟩⟩,⟨⟨Z682,Z4776,Z682,Z682⟩,⟨(R Z1918 u102 102),(R Z5255 u93 93),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2745 113),Z6227,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3756,Z7131,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4050 u76 76) u78 78),(R Z7308 u88 88),(R u1 Z40 1)⟩,⟨(R u116 Z1000 116),(R (R Z4916 u76 76) u78 78),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z2141,Z5503,Z2141,Z2141⟩,⟨(R u127 Z3056 127),Z6766,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4252 u126 126),(R (R (R Z7541 u44 44) u88 88) u108 108),(R u65 Z225 65)⟩,⟨(R u26 Z1298 26),(R Z5043 u76 76),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2364,(R (R Z5704 u93 93) u126 126),Z2364,Z2364⟩,⟨(R u127 Z3298 127),Z6899,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4672 u126 126),(R Z7778 u104 104),(R u65 Z446 65)⟩,⟨Z1737,(R (R Z5163 u78 78) u102 102),Z1737,Z1737⟩,⟨(R u113 Z2575 113),Z5840,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3551,(R (R Z7030 u44 44) u108 108),Z3551,Z3551⟩⟩,⟨⟨(R u15 Z735 15),Z4811,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1936,(R Z5283 u102 102),Z1936,Z1936⟩,⟨(R u63 Z2814 63),(R (R Z6431 u44 44) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3814,(R (R Z7163 u44 44) u108 108),Z3814,Z3814⟩⟩⟩,⟨⟨⟨Z87,(R Z4096 u76 76),(R Z7355 u104 104),Z87⟩,⟨(R Z1075 u93 93),(R (R Z4954 u76 76) u93 93),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2179,Z5613,Z2179,Z2179⟩,⟨(R u116 Z3108 116),(R (R (R Z6801 u44 44) u88 88) u108 108),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R Z273 u22 22),Z4464,Z7604,(R Z273 u22 22)⟩,⟨Z1376,(R Z5067 u78 78),Z1376,Z1376⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5770,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3372,(R (R Z6927 u44 44) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4736 u76 76),(R (R (R Z7825 u44 44) u104 104) u108 108),(R (R Z509 u76 76) u90 90)⟩,⟨Z1798,(R Z5183 u78 78),Z1798,Z1798⟩,⟨(R u116 Z2681 116),(R Z5871 u126 126),(R u116 Z2681 116),(R u116 Z2681 116)⟩,⟨Z3596,(R Z7054 u88 88),Z3596,Z3596⟩⟩,⟨⟨(R u15 Z762 15),(R Z4847 u93 93),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2015,Z5310,Z2015,Z2015⟩,⟨(R Z2880 u52 52),(R (R Z6611 u44 44) u108 108),(R Z2880 u52 52),(R Z2880 u52 52)⟩,⟨Z3860,(R Z7207 u88 88),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4154 u78 78) u102 102),(R (R Z7390 u44 44) u108 108),Z141⟩,⟨Z1154,(R (R Z4990 u76 76) u126 126),Z1154,Z1154⟩,⟨(R Z2238 u108 108),Z5643,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3201 u30 30),Z6828,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z349,(R (R Z4510 u93 93) u126 126),(R Z7667 u104 104),Z349⟩,⟨(R u26 Z1410 26),(R (R Z5101 u78 78) u126 126),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u49 Z2518 49),(R Z5792 u102 102),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3445,(R Z6964 u104 104),Z3445,Z3445⟩⟩,⟨⟨Z586,(R (R Z4756 u78 78) u93 93),Z586,Z586⟩,⟨(R u116 Z1847 116),Z5220,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2697 116),Z6095,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3665,(R Z7087 u88 88),Z3665,Z3665⟩⟩,⟨⟨Z864,(R Z4874 u102 102),Z864,Z864⟩,⟨Z2038,(R Z5449 u93 93),Z2038,Z2038⟩,⟨(R u113 Z2952 113),(R Z6717 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3883,(R (R Z7233 u44 44) u108 108),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4024,(R Z7276 u104 104),(R u65 Z27 65)⟩,⟨Z970,Z4901,Z970,Z970⟩,⟨Z2110,Z5484,Z2110,Z2110⟩,⟨(R (R Z3016 u90 90) u126 126),(R (R Z6743 u44 44) u108 108),(R (R Z3016 u90 90) u126 126),(R (R Z3016 u90 90) u126 126)⟩⟩,⟨⟨Z190,(R Z4206 u93 93),(R Z7504 u88 88),Z190⟩,⟨Z1261,(R (R Z5027 u76 76) u102 102),Z1261,Z1261⟩,⟨Z2348,(R (R Z5677 u93 93) u102 102),Z2348,Z2348⟩,⟨(R u127 Z3257 127),(R (R Z6874 u44 44) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4618 u102 102) u126 126),(R (R Z7754 u44 44) u108 108),(R (R Z404 u88 88) u104 104)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5150 u78 78),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2547 49),(R (R Z5816 u102 102) u126 126),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3505,(R Z7009 u104 104),Z3505,Z3505⟩⟩,⟨⟨Z693,Z4782,Z693,Z693⟩,⟨Z1923,Z5269,Z1923,Z1923⟩,⟨Z2767,Z6279,Z2767,Z2767⟩,⟨Z3761,Z7136,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4070 u76 76),(R Z7316 u88 88),(R u1 Z44 1)⟩,⟨(R u116 Z1011 116),(R (R (R Z4920 u76 76) u78 78) u126 126),(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨Z2145,(R Z5507 u126 126),Z2145,Z2145⟩,⟨(R u127 Z3063 127),Z6775,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4346,(R (R Z7551 u88 88) u104 104),(R u65 Z233 65)⟩,⟨(R u26 Z1308 26),(R Z5051 u76 76),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2368,(R Z5753 u102 102),Z2368,Z2368⟩,⟨Z3318,Z6905,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z452 65),(R Z4692 u126 126),(R (R Z7787 u44 44) u108 108),(R u65 Z452 65)⟩,⟨(R Z1761 u102 102),(R Z5169 u78 78),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2619 u52 52),Z5850,(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3566,Z7038,Z3566,Z3566⟩⟩,⟨⟨(R u79 Z742 79),Z4831,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1940,Z5292,Z1940,Z1940⟩,⟨(R u127 Z2837 127),(R (R Z6475 u44 44) u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3826,(R Z7174 u88 88),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4114 u76 76),Z7361,(R u1 Z92 1)⟩,⟨(R u94 (R u86 Z1110 86) 94),(R Z4959 u76 76),(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨(R Z2183 u108 108),(R Z5618 u102 102),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3120 u108 108),Z6808,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4476 u93 93),(R (R Z7623 u44 44) u108 108),(R u15 Z308 15)⟩,⟨(R Z1389 u95 95),(R (R Z5072 u78 78) u126 126),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2475 u44 44),Z5775,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3392,(R (R Z6941 u44 44) u108 108),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4742 u76 76) u102 102),(R Z7832 u104 104),(R u15 Z518 15)⟩,⟨Z1809,(R Z5187 u78 78),Z1809,Z1809⟩,⟨(R u116 Z2685 116),Z5991,(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3633,Z7060,Z3633,Z3633⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4861,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R Z2024 u104 104),Z5433,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2885 u52 52),(R (R (R Z6635 u44 44) u104 104) u108 108),(R Z2885 u52 52),(R Z2885 u52 52)⟩,⟨Z3866,(R Z7211 u88 88),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z159,(R Z4164 u78 78),(R Z7446 u104 104),Z159⟩,⟨Z1171,(R (R Z4995 u76 76) u93 93),Z1171,Z1171⟩,⟨Z2300,(R Z5649 u126 126),Z2300,Z2300⟩,⟨(R u63 Z3233 63),Z6842,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z359,Z4560,(R (R Z7673 u44 44) u108 108),Z359⟩,⟨Z1429,(R Z5119 u78 78),Z1429,Z1429⟩,⟨(R u113 Z2527 113),(R Z5798 u102 102),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3455,Z6974,Z3455,Z3455⟩⟩,⟨⟨(R Z590 u44 44),(R Z4761 u78 78),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5238 u102 102),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u49 Z2705 49),Z6131,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3682,(R Z7094 u88 88),Z3682,Z3682⟩⟩,⟨⟨(R Z914 u90 90),Z4880,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2042,(R (R Z5453 u93 93) u126 126),Z2042,Z2042⟩,⟨(R u113 Z2958 113),(R Z6724 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3959,Z7249,Z3959,Z3959⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3982,Z7255,(R u1 Z8 1)⟩,⟨Z941,(R Z4888 u126 126),Z941,Z941⟩,⟨Z2047,Z5470,Z2047,Z2047⟩,⟨(R u26 Z2978 26),Z6731,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z166,(R Z4174 u78 78),(R Z7472 u104 104),Z166⟩,⟨(R Z1181 u95 95),(R (R (R Z5001 u76 76) u93 93) u126 126),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2329,(R Z5664 u93 93),Z2329,Z2329⟩,⟨(R u63 Z3239 63),Z6855,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z372,Z4580,Z7733,Z372⟩,⟨(R Z1470 u30 30),(R Z5124 u78 78),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2532 113),(R Z5804 u102 102),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3463,Z6981,Z3463,Z3463⟩⟩,⟨⟨(R u15 Z622 15),(R Z4766 u78 78),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1894,(R Z5246 u126 126),Z1894,Z1894⟩,⟨(R u113 Z2731 113),Z6163,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3691,Z7101,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4036,(R (R Z7283 u44 44) u108 108),(R u65 Z32 65)⟩,⟨Z976,(R (R Z4908 u76 76) u78 78),Z976,Z976⟩,⟨Z2121,Z5495,Z2121,Z2121⟩,⟨(R u63 Z3031 63),Z6752,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u1 Z195 1),Z4224,(R Z7523 u88 88),(R u1 Z195 1)⟩,⟨(R (R Z1286 u90 90) u93 93),(R Z5034 u76 76),(R (R Z1286 u90 90) u93 93),(R (R Z1286 u90 90) u93 93)⟩,⟨Z2357,(R Z5690 u93 93),Z2357,Z2357⟩,⟨(R u63 Z3267 63),Z6884,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4648 u126 126),(R (R Z7762 u44 44) u108 108),(R u1 Z415 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5156 u78 78) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z5832,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3525,(R (R (R Z7017 u44 44) u104 104) u108 108),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z726 15),(R Z4804 u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1929,Z5275,Z1929,Z1929⟩,⟨(R Z2779 u22 22),Z6343,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3769,(R (R (R Z7153 u44 44) u104 104) u108 108),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4084 u76 76),Z7333,(R u65 Z65 65)⟩,⟨Z1037,(R (R Z4928 u76 76) u102 102),Z1037,Z1037⟩,⟨Z2156,(R Z5594 u93 93),Z2156,Z2156⟩,⟨(R Z3094 u44 44),(R Z6786 u104 104),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z247,Z4430,(R Z7562 u88 88),Z247⟩,⟨Z1363,(R (R Z5056 u76 76) u126 126),Z1363,Z1363⟩,⟨(R (R (R Z2400 u78 78) u102 102) u126 126),(R Z5758 u102 102),(R (R (R Z2400 u78 78) u102 102) u126 126),(R (R (R Z2400 u78 78) u102 102) u126 126)⟩,⟨Z3326,Z6915,Z3326,Z3326⟩⟩,⟨⟨(R u26 Z473 26),(R Z4718 u126 126),(R Z7801 u104 104),(R u26 Z473 26)⟩,⟨Z1782,(R Z5175 u78 78),Z1782,Z1782⟩,⟨(R u113 Z2632 113),(R Z5859 u126 126),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3578,Z7044,Z3578,Z3578⟩⟩,⟨⟨(R u79 Z748 79),(R Z4837 u126 126),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1945,Z5300,Z1945,Z1945⟩,⟨(R u127 Z2849 127),Z6563,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3831,Z7184,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4130 u78 78),Z7375,(R u65 Z117 65)⟩,⟨(R u86 Z1121 86),(R (R Z4979 u76 76) u93 93),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R Z2188 u108 108),(R (R Z5624 u102 102) u126 126),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3162 127),Z6816,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4492 u93 93),(R (R Z7647 u44 44) u108 108),(R u79 Z334 79)⟩,⟨(R u26 Z1396 26),(R Z5094 u78 78),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R (R Z2501 u104 104) u108 108),Z5783,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3408,(R (R Z6952 u88 88) u104 104),Z3408,Z3408⟩⟩,⟨⟨(R u79 Z550 79),(R Z4747 u76 76),(R (R Z7845 u44 44) u108 108),(R u79 Z550 79)⟩,⟨Z1817,(R (R Z5192 u78 78) u126 126),Z1817,Z1817⟩,⟨(R u116 Z2690 116),Z6023,(R u116 Z2690 116),(R u116 Z2690 116)⟩,⟨Z3642,(R Z7068 u88 88),Z3642,Z3642⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4867 u126 126),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2031,Z5439,Z2031,Z2031⟩,⟨(R u49 Z2920 49),(R (R Z6676 u44 44) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3876,Z7218,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4002 u93 93),Z7264,(R u65 Z20 65)⟩,⟨Z960,(R Z4893 u126 126),Z960,Z960⟩,⟨Z2051,(R Z5474 u102 102),Z2051,Z2051⟩,⟨Z2986,Z6735,Z2986,Z2986⟩⟩,⟨⟨Z177,(R Z4180 u78 78),(R Z7489 u88 88),Z177⟩,⟨Z1201,(R Z5018 u76 76),Z1201,Z1201⟩,⟨Z2339,(R Z5669 u93 93),Z2339,Z2339⟩,⟨(R u63 Z3247 63),Z6862,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z378,(R Z4592 u102 102),Z7744,Z378⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5129 u78 78) u93 93) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2536 113),(R Z5809 u102 102),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3489,(R (R Z6996 u44 44) u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z659 79),(R Z4772 u93 93),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1912,(R Z5252 u93 93),Z1912,Z1912⟩,⟨(R u113 Z2739 113),Z6203,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3719,(R (R Z7113 u44 44) u108 108),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4044,Z7292,(R u1 Z37 1)⟩,⟨Z984,(R (R Z4913 u76 76) u78 78),Z984,Z984⟩,⟨Z2134,Z5499,Z2134,Z2134⟩,⟨(R u127 Z3049 127),Z6762,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4242,(R Z7529 u88 88),(R u1 Z213 1)⟩,⟨(R u26 Z1292 26),(R Z5039 u76 76),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2361,(R Z5699 u93 93),Z2361,Z2361⟩,⟨(R u127 Z3295 127),Z6893,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4660,(R Z7769 u104 104),(R u65 Z437 65)⟩,⟨Z1734,(R (R Z5160 u78 78) u102 102),Z1734,Z1734⟩,⟨(R u113 Z2572 113),(R Z5836 u126 126),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3542,Z7026,Z3542,Z3542⟩⟩,⟨⟨(R u15 Z731 15),Z4808,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1933,(R Z5280 u102 102),Z1933,Z1933⟩,⟨Z2806,(R Z6395 u88 88),Z2806,Z2806⟩,⟨Z3787,(R (R Z7158 u44 44) u108 108),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4093 u76 76),Z7341,(R u65 Z69 65)⟩,⟨(R Z1048 u22 22),(R Z4935 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2170,Z5609,Z2170,Z2170⟩,⟨(R u116 Z3099 116),(R Z6794 u88 88),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R Z270 u22 22),Z4448,(R (R Z7592 u44 44) u108 108),(R Z270 u22 22)⟩,⟨Z1370,(R Z5063 u78 78),Z1370,Z1370⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5765,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3353,Z6922,Z3353,Z3353⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R Z4732 u126 126),Z7817,(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1789,(R Z5179 u78 78),Z1789,Z1789⟩,⟨(R u116 Z2678 116),(R Z5865 u126 126),(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3593,Z7049,Z3593,Z3593⟩⟩,⟨⟨Z758,(R Z4843 u93 93),Z758,Z758⟩,⟨Z1990,Z5307,Z1990,Z1990⟩,⟨Z2859,Z6587,Z2859,Z2859⟩,⟨Z3854,(R Z7202 u88 88),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4144 u78 78) u93 93),(R Z7381 u104 104),(R u65 Z128 65)⟩,⟨Z1130,(R Z4987 u76 76),Z1130,Z1130⟩,⟨Z2235,Z5635,Z2235,Z2235⟩,⟨Z3198,(R Z6822 u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z343 79),(R Z4502 u93 93),(R (R Z7655 u44 44) u108 108),(R u79 Z343 79)⟩,⟨Z1404,(R Z5098 u78 78),Z1404,Z1404⟩,⟨(R u49 Z2509 49),(R Z5787 u126 126),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3436,(R Z6958 u88 88),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z557 79),(R Z4751 u78 78),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1825,(R Z5213 u102 102),Z1825,Z1825⟩,⟨(R u116 Z2694 116),Z6071,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3658,(R Z7082 u88 88),Z3658,Z3658⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4871 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2035,(R (R Z5445 u93 93) u102 102),Z2035,Z2035⟩,⟨(R u113 Z2943 113),Z6695,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3880,Z7229,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4016 u102 102),Z7270,(R u65 Z24 65)⟩,⟨Z966,Z4898,Z966,Z966⟩,⟨Z2107,(R Z5479 u102 102),Z2107,Z2107⟩,⟨(R (R Z3013 u90 90) u126 126),Z6740,(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩⟩,⟨⟨Z186,(R (R Z4188 u78 78) u126 126),(R Z7500 u88 88),Z186⟩,⟨Z1235,(R (R Z5022 u76 76) u102 102),Z1235,Z1235⟩,⟨Z2344,(R (R Z5673 u93 93) u102 102),Z2344,Z2344⟩,⟨(R u127 Z3253 127),(R Z6868 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4608 u102 102),(R Z7750 u104 104),(R Z400 u88 88)⟩,⟨Z1659,(R (R (R Z5137 u78 78) u93 93) u126 126),Z1659,Z1659⟩,⟨(R u113 Z2540 113),(R (R Z5813 u102 102) u126 126),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3498,(R Z7002 u104 104),Z3498,Z3498⟩⟩,⟨⟨Z686,Z4777,Z686,Z686⟩,⟨(R Z1919 u102 102),(R Z5256 u93 93),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2750,Z6247,Z2750,Z2750⟩,⟨Z3758,(R (R Z7132 u44 44) u108 108),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4052 u76 76) u78 78),(R Z7310 u88 88),(R u1 Z41 1)⟩,⟨(R u116 Z1005 116),(R (R Z4917 u76 76) u78 78),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2142,Z5504,Z2142,Z2142⟩,⟨(R u127 Z3057 127),Z6769,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z226 65),Z4318,(R (R (R (R Z7547 u44 44) u88 88) u104 104) u108 108),(R u65 Z226 65)⟩,⟨(R u26 Z1302 26),(R Z5047 u76 76),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2365,(R Z5705 u93 93),Z2365,Z2365⟩,⟨(R u127 (R u96 Z3299 96) 127),Z6900,(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4678,(R Z7780 u104 104),(R u65 Z447 65)⟩,⟨Z1753,(R (R (R Z5164 u78 78) u102 102) u126 126),Z1753,Z1753⟩,⟨(R u113 Z2576 113),Z5843,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3553,Z7032,Z3553,Z3553⟩⟩,⟨⟨(R u15 Z737 15),(R Z4812 u126 126),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1937,(R (R Z5284 u102 102) u126 126),Z1937,Z1937⟩,⟨(R u63 Z2815 63),Z6435,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3816,(R (R Z7165 u44 44) u108 108),Z3816,Z3816⟩⟩⟩,⟨⟨⟨Z88,(R Z4098 u76 76),Z7356,Z88⟩,⟨(R u94 (R u86 Z1107 86) 94),(R Z4956 u76 76),(R u94 (R u86 Z1107 86) 94),(R u94 (R u86 Z1107 86) 94)⟩,⟨Z2180,Z5614,Z2180,Z2180⟩,⟨Z3110,(R Z6802 u88 88),Z3110,Z3110⟩⟩,⟨⟨(R u86 Z276 86),(R Z4466 u126 126),(R (R (R Z7613 u44 44) u104 104) u108 108),(R u86 Z276 86)⟩,⟨Z1381,(R Z5069 u78 78),Z1381,Z1381⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5771,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3375,Z6930,Z3375,Z3375⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4738 u76 76),(R (R (R Z7826 u44 44) u104 104) u108 108),(R (R Z510 u78 78) u90 90)⟩,⟨Z1799,(R Z5184 u78 78),Z1799,Z1799⟩,⟨(R u116 Z2682 116),(R Z5872 u126 126),(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3613,Z7055,Z3613,Z3613⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4848 u93 93) u126 126),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2016,(R Z5311 u126 126),Z2016,Z2016⟩,⟨(R Z2882 u52 52),(R (R Z6612 u44 44) u108 108),(R Z2882 u52 52),(R Z2882 u52 52)⟩,⟨Z3861,(R (R Z7208 u88 88) u104 104),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z146,(R (R Z4156 u78 78) u102 102),(R Z7398 u88 88),Z146⟩,⟨Z1155,(R (R Z4992 u76 76) u93 93),Z1155,Z1155⟩,⟨(R Z2240 u108 108),Z5644,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3202 u30 30),Z6839,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨Z353,(R (R Z4512 u93 93) u126 126),(R (R (R Z7668 u44 44) u104 104) u108 108),Z353⟩,⟨Z1414,(R (R Z5115 u78 78) u93 93),Z1414,Z1414⟩,⟨(R u49 Z2524 49),(R Z5793 u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3451,(R (R Z6966 u44 44) u108 108),Z3451,Z3451⟩⟩,⟨⟨(R Z587 u44 44),(R Z4758 u78 78),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1848,(R Z5221 u126 126),Z1848,Z1848⟩,⟨(R u116 Z2698 116),Z6103,(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3668,(R (R (R Z7090 u44 44) u88 88) u108 108),Z3668,Z3668⟩⟩,⟨⟨(R Z887 u22 22),(R (R Z4875 u102 102) u126 126),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2039,(R Z5450 u93 93),Z2039,Z2039⟩,⟨(R u113 Z2953 113),Z6718,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3886,Z7234,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4026,(R Z7277 u104 104),(R u65 Z28 65)⟩,⟨Z971,(R Z4902 u126 126),Z971,Z971⟩,⟨Z2112,Z5490,Z2112,Z2112⟩,⟨(R (R Z3017 u90 90) u126 126),Z6746,(R (R Z3017 u90 90) u126 126),(R (R Z3017 u90 90) u126 126)⟩⟩,⟨⟨(R Z191 u76 76),(R Z4208 u93 93),(R (R Z7505 u88 88) u104 104),(R Z191 u76 76)⟩,⟨Z1277,(R (R (R Z5028 u76 76) u102 102) u126 126),Z1277,Z1277⟩,⟨Z2350,(R (R Z5678 u93 93) u102 102),Z2350,Z2350⟩,⟨(R u127 Z3260 127),(R (R Z6876 u44 44) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4620 u102 102) u126 126),Z7755,(R (R Z405 u88 88) u104 104)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5151 u78 78),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2548 49),Z5819,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3510,(R (R Z7011 u44 44) u108 108),Z3510,Z3510⟩⟩,⟨⟨(R Z694 u30 30),(R Z4783 u126 126),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1925,Z5270,Z1925,Z1925⟩,⟨Z2770,Z6287,Z2770,Z2770⟩,⟨Z3762,(R (R Z7140 u44 44) u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4072 u76 76),(R Z7319 u88 88),(R u1 Z45 1)⟩,⟨(R u116 Z1012 116),(R Z4922 u76 76),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z2146,(R Z5508 u126 126),Z2146,Z2146⟩,⟨Z3068,Z6777,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z237 65),Z4354,(R (R (R Z7552 u44 44) u88 88) u108 108),(R u65 Z237 65)⟩,⟨(R (R u26 Z1310 26) u30 30),(R Z5052 u76 76),(R (R u26 Z1310 26) u30 30),(R (R u26 Z1310 26) u30 30)⟩,⟨Z2369,(R Z5754 u102 102),Z2369,Z2369⟩,⟨Z3320,Z6907,Z3320,Z3320⟩⟩,⟨⟨Z459,Z4694,(R (R Z7789 u44 44) u108 108),Z459⟩,⟨Z1762,(R Z5170 u78 78),Z1762,Z1762⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z5851 u126 126),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3569,(R Z7039 u88 88),Z3569,Z3569⟩⟩,⟨⟨(R u79 Z743 79),Z4833,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1941,Z5294,Z1941,Z1941⟩,⟨(R u127 Z2840 127),Z6539,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3827,Z7175,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4116 u76 76),(R (R Z7365 u44 44) u108 108),(R u1 Z102 1)⟩,⟨(R u94 (R u86 Z1111 86) 94),(R Z4962 u76 76),(R u94 (R u86 Z1111 86) 94),(R u94 (R u86 Z1111 86) 94)⟩,⟨(R Z2184 u108 108),(R Z5620 u102 102),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3124,Z6809,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4480 u93 93) u102 102),(R (R Z7625 u44 44) u108 108),(R u15 Z309 15)⟩,⟨(R Z1390 u95 95),(R Z5089 u78 78),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2476 u44 44),Z5776,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3393,(R Z6946 u88 88),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z519 15),(R Z4743 u76 76),(R (R Z7833 u44 44) u108 108),(R u15 Z519 15)⟩,⟨Z1812,(R Z5188 u78 78),Z1812,Z1812⟩,⟨(R u116 Z2686 116),Z5999,(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3635,(R Z7061 u104 104),Z3635,Z3635⟩⟩,⟨⟨(R u79 Z793 79),Z4863,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2025 u104 104),(R Z5434 u102 102),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u116 Z2886 116),(R (R (R Z6636 u44 44) u104 104) u108 108),(R u116 Z2886 116),(R u116 Z2886 116)⟩,⟨Z3868,(R Z7213 u88 88),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z160,(R Z4166 u78 78),(R (R Z7448 u44 44) u108 108),Z160⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z4997 u76 76) u93 93),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2319,Z5650,Z2319,Z2319⟩,⟨(R u63 Z3234 63),(R (R Z6843 u44 44) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z364,Z4564,(R (R Z7680 u44 44) u108 108),Z364⟩,⟨(R u96 Z1438 96),(R Z5120 u78 78),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u113 Z2528 113),(R Z5799 u102 102),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3456,(R Z6975 u104 104),Z3456,Z3456⟩⟩,⟨⟨(R Z591 u44 44),(R Z4762 u78 78),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1871,Z5240,Z1871,Z1871⟩,⟨(R u49 Z2706 49),Z6135,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3683,Z7095,Z3683,Z3683⟩⟩,⟨⟨Z917,(R Z4882 u126 126),Z917,Z917⟩,⟨Z2043,(R Z5464 u102 102),Z2043,Z2043⟩,⟨Z2961,(R (R Z6726 u44 44) u108 108),Z2961,Z2961⟩,⟨(R Z3974 u76 76),(R Z7250 u104 104),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32116 ok32116)
